import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s25398 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 11068532857727317475340) (lf 954849988058808350) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 663629) (lf 1130538758749208632) (lf 663629) (lf 663629)) (lf 15772246187)) (node (node (lf 11476770955) (lf 138551552344108) (lf 11476770955) (lf 11476770955)) (node (lf 105015642742935) (lf 116553870213164) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 1130538762238869612) (lf 118211661586583) (lf 118211661586583)) (lf 140204310323415)) (node (node (lf 47832447000599) (lf 1134990677302935576) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362592287) (lf 1135024762163740736) (lf 4362592287) (lf 4362592287)) (node (lf 8389369941) (lf 7674737337554715590692) (lf 8389369941) (lf 8389369941)) (lf 3187075)) (node (node (lf 121506572181645) (lf 6715425576528734748700) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047094345) (lf 1130534357884059662) (lf 7047094345) (lf 7047094345)) (node (lf 1925351) (lf 8707908146763358076998) (lf 1925351) (lf 1925351)) (lf 3195205))) (node (node (node (lf 1335443) (lf 89620398538776) (lf 1335443) (lf 1335443)) (node (lf 12148170899) (lf 138549069316126) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 1153029267149291588) (lf 14295916691) (lf 14295916691)) (lf 138554371817676)) (node (node (lf 2080497675) (lf 1135019267223158860) (lf 2080497675) (lf 2080497675)) (node (lf 31339638497305) (lf 1135030259721961516) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287332425) (lf 9076861010750892507148) (lf 53332287332425) (lf 53332287332425)) (lf 2072701)) (node (node (lf 118209782161559) (lf 954846689523925016) (lf 118209782161559) (lf 118209782161559)) (node (lf 581699) (lf 138551887888456) (lf 581699) (lf 581699)) (node (lf 6510338135) (lf 7231952430489609371686) (lf 6510338135) (lf 6510338135)) (lf 3162383)) (node (node (lf 6509813789) (lf 10469507100) (lf 6509813789) (lf 6509813789)) (node (lf 1044953874766045382) (lf 1130494776001740822) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7315693637) (lf 9445795929609149972560) (lf 7315693637) (lf 7315693637)) (lf 3408207))) (node (node (node (lf 11074183301) (lf 10940022812) (lf 11074183301) (lf 11074183301)) (node (lf 134702322573477) (lf 112155286831144) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007239381) (lf 1044949473161969744) (lf 134705007239381) (lf 134705007239381)) (lf 1657395038999380048)) (node (node (lf 12013723795) (lf 6715317487938654404632) (lf 12013723795) (lf 12013723795)) (node (lf 1564861) (lf 123157382692916) (lf 1564861) (lf 1564861)) (node (lf 123709622395033) (lf 7674728321559367811092) (lf 123709622395033) (lf 123709622395033)) (lf 2089087)) (node (node (lf 204823) (lf 117657945423896) (lf 204823) (lf 204823)) (node (lf 117111747289221) (lf 9372081013107238862932) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 9076861034940148318264) (lf 1843297) (lf 1843297)) (lf 3195173)) (node (node (lf 1466531) (lf 117658213859356) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947140) (lf 1130517866685792292) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986815079) (lf 9076870068527682142312) (lf 7986815079) (lf 7986815079)) (lf 3539291))) (node (node (node (lf 13355835527) (lf 10939269160) (lf 13355835527) (lf 13355835527)) (node (lf 9002857884217955877012) (lf 963886874261880872) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 1153040260453589080) (lf 65426915254295) (lf 65426915254295)) (lf 1135041812513980628)) (node (node (lf 99516339658901) (lf 86871619387416) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548349) (lf 963880277192015936) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 7674593222366639472676) (lf 1827027) (lf 1827027)) (lf 70927023841345)) (node (node (lf 972878684850667668) (lf 9371657643955939688476) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1646665) (lf 1130531059214909452) (lf 1646665) (lf 1646665)) (node (lf 1153045214564942032) (lf 8707908145663846449220) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522869)) (node (node (lf 127005875298439) (lf 819741997224263710) (lf 127005875298439) (lf 127005875298439)) (node (lf 8707800064226900869260) (lf 1130533259983028262) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577781927) (lf 3375473)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 1400975) (lf 1134993975837982750) (lf 1400975) (lf 1400975)) (node (lf 53331750395977) (lf 1130512371275055172) (lf 53331750395977) (lf 53331750395977)) (lf 7315742797)) (node (node (lf 42333143932939) (lf 900819991971561526) (lf 42333143932939) (lf 42333143932939)) (node (lf 9076653869361651925142) (lf 138546787123244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 1130537662861443182) (lf 135804116066455) (lf 135804116066455)) (lf 1144050111280365750)) (node (node (lf 84022336846697872777953286) (lf 7527082313574408159256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564855) (lf 1144037459110920256) (lf 1564855) (lf 1564855)) (node (lf 8389369885) (lf 8707800041680603316260) (lf 8389369885) (lf 8389369885)) (lf 3416479)) (node (node (lf 990895282651873420) (lf 8264952078723155656732) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 128106595147973) (lf 1130504671472320532) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990891) (lf 9445795924111591833670) (lf 1990891) (lf 1990891)) (lf 3162439))) (node (node (node (lf 106501) (lf 954870333587488792) (lf 106501) (lf 106501)) (node (lf 64324987412517) (lf 123151745122344) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 1130522267014070342) (lf 1744981) (lf 1744981)) (lf 1040495)) (node (node (lf 10671480967) (lf 1008922877850550356) (lf 10671480967) (lf 10671480967)) (node (lf 101717107974297) (lf 100067638165556) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691760790363645214744) (lf 8560172033800502018062) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 114852675792889672121417788)) (node (node (lf 118208171532423) (lf 1134990677303099416) (lf 118208171532423) (lf 118208171532423)) (node (lf 1728707) (lf 9371900864724097204300) (lf 1728707) (lf 1728707)) (node (lf 778327) (lf 9002839861568947552294) (lf 778327) (lf 778327)) (lf 3277079)) (node (node (lf 4362313753) (lf 109961632350236) (lf 4362313753) (lf 4362313753)) (node (lf 15772262603) (lf 1062934734277804054) (lf 15772262603) (lf 15772262603)) (node (lf 15906709733) (lf 9445840965605423759440) (lf 15906709733) (lf 15906709733)) (lf 3359063))) (node (node (node (lf 1105927) (lf 107212987269150) (lf 1105927) (lf 1105927)) (node (lf 134702859493557) (lf 138546787123240) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704738771093) (lf 1130534362313244752) (lf 134704738771093) (lf 134704738771093)) (lf 16577896691)) (node (node (lf 46732801122323) (lf 7895909108658213191704) (lf 46732801122323) (lf 46732801122323)) (node (lf 2056381) (lf 918834384642506806) (lf 2056381) (lf 2056381)) (node (lf 1008925627905540248) (lf 9445705824631253565460) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 115457138711704186097745982)) (node (node (lf 3825410069) (lf 9371954879332323426328) (lf 3825410069) (lf 3825410069)) (node (lf 8412670170696942895236) (lf 139653010145376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8657838169) (lf 8560181070686570725444) (lf 8657838169) (lf 8657838169)) (lf 3211559)) (node (node (lf 125906229436549) (lf 9371954881531346681884) (lf 125906229436549) (lf 125906229436549)) (node (lf 100344827939109294114897932) (lf 1153059504323035172) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927719) (lf 9076870070726705397868) (lf 7449927719) (lf 7449927719)) (lf 3473761))) (node (node (node (lf 891803995751956615) (lf 112163272884264) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 65424767508519) (lf 14362001448) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 1071984265065775208) (lf 65426780905495) (lf 65426780905495)) (lf 9298262528114529304756)) (node (node (lf 117110136316053) (lf 83567179005976) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389140541) (lf 963882476215304256) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 9002758795676143108132) (lf 1728715) (lf 1728715)) (lf 8658067553)) (node (node (lf 237595) (lf 10469310492) (lf 237595) (lf 237595)) (node (lf 4899528773) (lf 1130537656284774412) (lf 4899528773) (lf 4899528773)) (node (lf 942181) (lf 9003074065242245660740) (lf 942181) (lf 942181)) (lf 3211577)) (node (node (lf 57728185999399) (lf 1008893184392396830) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436432455) (lf 1130511270958104632) (lf 5436432455) (lf 5436432455)) (lf 7047028777) (lf 3178869)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 1958055) (lf 112160789856286) (lf 1958055) (lf 1958055)) (node (lf 123709085556937) (lf 1044942876092203076) (lf 123709085556937) (lf 123709085556937)) (lf 8389500973)) (node (node (lf 13758472331) (lf 123158389325888) (lf 13758472331) (lf 13758472331)) (node (lf 1515577) (lf 13422362668) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 1153055655428358260) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9372058511608756486326)) (node (node (lf 87421443301523) (lf 9371756720948718764056) (lf 87421443301523) (lf 87421443301523)) (node (lf 2089151) (lf 112163608428616) (lf 2089151) (lf 2089151)) (node (lf 15101304989) (lf 9445669804630327558180) (lf 15101304989) (lf 15101304989)) (lf 3547567)) (node (node (lf 4228112399) (lf 7527091322972686172188) (lf 4228112399) (lf 4228112399)) (node (lf 119311039013061) (lf 1130522263658627092) (lf 119311039013061) (lf 119311039013061)) (node (lf 1990819) (lf 8560262142076933308496) (lf 1990819) (lf 1990819)) (lf 3342663))) (node (node (node (lf 1409392645) (lf 734173611149213724) (lf 1409392645) (lf 1409392645)) (node (lf 64324987297813) (lf 900818886352863272) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 1130533262130511942) (lf 48933972254741) (lf 48933972254741)) (lf 8657952877)) (node (node (lf 14026924173) (lf 15033983072) (lf 14026924173) (lf 14026924173)) (node (lf 12416630936) (lf 963869282075672628) (lf 12416630936) (lf 12416630936)) (node (lf 119311441764553) (lf 9076842997451894620174) (lf 119311441764553) (lf 119311441764553)) (lf 141304224653533)) (node (node (lf 7895918115861830975622) (lf 7822338305145354944536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 46734412128261) (lf 9371954907919625748556) (lf 46734412128261) (lf 46734412128261)) (node (lf 778271) (lf 8560262118987189125158) (lf 778271) (lf 778271)) (lf 3473693)) (node (node (lf 1297071879068287000) (lf 8265060165114212745244) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1679437) (lf 1153059503383511062) (lf 1679437) (lf 1679437)) (node (lf 16443613413) (lf 9003074076237361938520) (lf 16443613413) (lf 16443613413)) (lf 3211609))) (node (node (node (lf 581639) (lf 954870333990141982) (lf 581639) (lf 581639)) (node (lf 103915996881045) (lf 963880277192015912) (lf 103915996881045) (lf 103915996881045)) (node (lf 8117540287063797563540) (lf 1130531064315183192) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727329169461)) (node (node (lf 83418980732527781374738436) (lf 711652306692849688) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2056383) (lf 12214337590) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 8560172038198548529174) (lf 778315) (lf 778315)) (lf 141304358887615)) (node (node (lf 5973155865) (lf 711654505716105244) (lf 5973155865) (lf 5973155865)) (node (lf 98531217821732469624815622) (lf 137999849668635) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345490641) (lf 9445624786226239815748) (lf 141302345490641) (lf 141302345490641)) (lf 3457321)) (node (node (lf 1026919682161262724) (lf 86864371712030) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 121510062301381) (lf 891803996086911014) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040927463) (lf 9445840982098098176110) (lf 16040927463) (lf 16040927463)) (lf 3162467))) (node (node (node (lf 1188989885655072772) (lf 98966985670700) (lf 1188989885655072772) (lf 1188989885655072772)) (node (lf 101717107957927) (lf 16912449576) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 1130538761970434152) (lf 119311441748167) (lf 119311441748167)) (lf 69826975260727)) (node (node (lf 117110136283269) (lf 10200875032) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094009373) (lf 1144026463994478656) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 7674674287159932289060) (lf 1663131) (lf 1663131)) (lf 141304359002337)) (node (node (lf 1286299) (lf 85766202294300) (lf 1286299) (lf 1286299)) (node (lf 5973286983) (lf 828747553117241358) (lf 5973286983) (lf 5973286983)) (node (lf 843843) (lf 7969930297422576746566) (lf 843843) (lf 843843)) (lf 3391803)) (node (node (lf 7046897705) (lf 8264952079822667284510) (lf 7046897705) (lf 7046897705)) (node (lf 7449698375) (lf 1130522266074546232) (lf 7449698375) (lf 7449698375)) (lf 128108541542600) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 16040386703) (lf 117658348077086) (lf 16040386703) (lf 16040386703)) (node (lf 123159329734856) (lf 1130533261996294212) (lf 123159329734856) (lf 123159329734856)) (lf 139104127590605)) (node (node (lf 13758603405) (lf 138551552344128) (lf 13758603405) (lf 13758603405)) (node (lf 35737953558569) (lf 13690830892) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348821) (lf 7674584201973245181964) (lf 53332287348821) (lf 53332287348821)) (lf 2072827)) (node (node (lf 100615985504407) (lf 9297978751853001097240) (lf 100615985504407) (lf 100615985504407)) (node (lf 8657575997) (lf 9371900862525073948744) (lf 8657575997) (lf 8657575997)) (node (lf 16980353229) (lf 9445777891021384646692) (lf 16980353229) (lf 16980353229)) (lf 3260681)) (node (node (lf 999903581552459926) (lf 918820090991345692) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8560262142083443769540) (lf 1130534358286712852) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852597349) (lf 8781695128555888640080) (lf 7852597349) (lf 7852597349)) (lf 3457357))) (node (node (node (lf 4630814725) (lf 89620667170844) (lf 4630814725) (lf 4630814725)) (node (lf 101716973740197) (lf 900819985864507432) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 1130538759688732742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8657936489)) (node (node (lf 1204243) (lf 17046986878) (lf 1204243) (lf 1204243)) (node (lf 516139) (lf 1144013269854847028) (lf 516139) (lf 516139)) (node (lf 119311441666201) (lf 7674584206371291693076) (lf 119311441666201) (lf 119311441666201)) (lf 9445872513900345131196)) (node (node (lf 7896026205551422750854) (lf 116558433779736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 117111747322053) (lf 9298122900026426048596) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321375) (lf 9445795906519405789222) (lf 15101321375) (lf 15101321375)) (lf 3490079)) (node (node (lf 319523) (lf 7896161312436369653788) (lf 319523) (lf 319523)) (node (lf 51132727140421) (lf 891802896575283236) (lf 51132727140421) (lf 51132727140421)) (node (lf 16443547813) (lf 9445840970003470270552) (lf 16443547813) (lf 16443547813)) (lf 3391835))) (node (node (node (lf 4764917767) (lf 13087522846) (lf 4764917767) (lf 4764917767)) (node (lf 6936804533563976614036) (lf 954875276826345512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834291348) (lf 1130537661385048152) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 139104664576181)) (node (node (lf 117108257235091) (lf 711652308303462424) (lf 117108257235091) (lf 117108257235091)) (node (lf 1400987) (lf 109963377180726) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 9076843001849941131286) (lf 1810643) (lf 1810643)) (lf 9408965512754617893054)) (node (node (lf 119309428007063) (lf 7526983236581629083676) (lf 119309428007063) (lf 119309428007063)) (node (lf 963880284776317062) (lf 1130484879725854732) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 141302345441489) (lf 9445669822222513602628) (lf 141302345441489) (lf 141302345441489)) (lf 3457325)) (node (node (lf 10847144904496058220550) (lf 1008893184392364062) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306960629957) (lf 1130522264866586662) (lf 130306960629957) (lf 130306960629957)) (lf 16577847527) (lf 3260777))) (node (node (node (lf 1188989886728962052) (lf 112163272884268) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 101717107859607) (lf 1008905279020367916) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 1130534364192292972) (lf 135804250415303) (lf 135804250415303)) (lf 13798732086116386258998)) (node (node (lf 7822230218758660702340) (lf 83567179038744) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16980091061) (lf 1135023662652096576) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 9002839860469435924516) (lf 6510321741) (lf 6510321741)) (lf 141304291885280)) (node (node (lf 1286173) (lf 1008892084880769052) (lf 1286173) (lf 1286173)) (node (lf 57730333745221) (lf 1044920335231418382) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925349) (lf 9445669823322025230406) (lf 1925349) (lf 1925349)) (lf 3473729)) (node (node (lf 1925291) (lf 100066161770526) (lf 1925291) (lf 1925291)) (node (lf 12322920488879407054918) (lf 1130533261190987832) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 7449976939) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 11068532865973856059404) (lf 963857187447767070) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6510223433) (lf 1153059505665212472) (lf 6510223433) (lf 6510223433)) (lf 9224444023324234301610)) (node (node (lf 13624254603) (lf 954870335466537012) (lf 13624254603) (lf 13624254603)) (node (lf 135801968320663) (lf 117653516058668) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 1153051255569743899) (lf 135804116164759) (lf 135804116164759)) (lf 140204310192311)) (node (node (lf 30238650327059) (lf 1143997876691894296) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523358271) (lf 1144031961552699456) (lf 8523358271) (lf 8523358271)) (node (lf 6241820701) (lf 8560181053094384680996) (lf 6241820701) (lf 6241820701)) (lf 3195139)) (node (node (lf 846763051944411276) (lf 7379508363183486566428) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7047159881) (lf 1130537656418992142) (lf 7047159881) (lf 7047159881)) (node (lf 1990887) (lf 9076843028238220197958) (lf 1990887) (lf 1990887)) (lf 3260741))) (node (node (node (lf 1597587) (lf 89620398735384) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 139648580960286) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 1153059506470518852) (lf 16309215443) (lf 16309215443)) (lf 138554371768524)) (node (node (lf 1215988393071165446) (lf 1135019269370642508) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 35737953443865) (lf 1144037459110920236) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287332377) (lf 9445804899425009385484) (lf 53332287332377) (lf 53332287332377)) (lf 70926889558125)) (node (node (lf 100615985488019) (lf 963853888912883736) (lf 100615985488019) (lf 100615985488019)) (node (lf 1614019) (lf 139651399532616) (lf 1614019) (lf 1614019)) (node (lf 794719) (lf 7969822193439333613606) (lf 794719) (lf 794719)) (lf 3211535)) (node (node (lf 4362330137) (lf 1134992876326354972) (lf 4362330137) (lf 4362330137)) (node (lf 1044953874766045380) (lf 1130504671606538262) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7852564549) (lf 9076870055333542608976) (lf 7852564549) (lf 7852564549)) (lf 3457359))) (node (node (node (lf 13221666949) (lf 13087506460) (lf 13221666949) (lf 13221666949)) (node (lf 134702322573461) (lf 116553870213160) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510599237781) (lf 1130531063778312272) (lf 121510599237781) (lf 121510599237781)) (lf 1657395038999347280)) (node (node (lf 14161207443) (lf 702645109048705048) (lf 14161207443) (lf 14161207443)) (node (lf 1548467) (lf 9298167918430513791028) (lf 1548467) (lf 1548467)) (node (lf 1008925627905638600) (lf 8560172037099036901396) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 70927023792239)) (node (node (lf 3825410071) (lf 9298122867041077215256) (lf 3825410071) (lf 3825410071)) (node (lf 8412670172896167502018) (lf 123159664394326) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510338129) (lf 9445795916415010439224) (lf 6510338129) (lf 6510338129)) (lf 3260709)) (node (node (lf 29140078370853) (lf 9298122869240100470812) (lf 29140078370853) (lf 29140078370853)) (node (lf 100344237589254090412032012) (lf 1044925283906158628) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047274567) (lf 9445804950002544263272) (lf 7047274567) (lf 7047274567)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 109955994943523) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424645268) (lf 1008922871206674472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003847) (lf 1153059507812696152) (lf 65426781003847) (lf 65426781003847)) (lf 1135041812513980596)) (node (node (lf 117108525703317) (lf 9297870665461944008728) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362575925) (lf 13422362688) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 7969741127546529169444) (lf 1827019) (lf 1827019)) (lf 8658083937)) (node (node (lf 118759605084310) (lf 85766202261532) (lf 118759605084310) (lf 118759605084310)) (node (lf 44535120453701) (lf 1062934733606715404) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153045214564909264) (lf 8781695121958818873412) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3359031)) (node (node (lf 1035927981061849222) (lf 86865713922078) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132620) (lf 1130534359494672422) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15503777959) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 1958059) (lf 1144001175226941470) (lf 1958059) (lf 1958059)) (node (lf 5436448841) (lf 936856485035114564) (lf 5436448841) (lf 5436448841)) (lf 68726792478797)) (node (node (lf 42334217805837) (lf 12214362166) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076626847213796245654) (lf 139646432968748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 1130538762373087342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1144050111280234678)) (node (node (lf 84023517438318590189256710) (lf 7896017195049270280216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819292319) (lf 16912449600) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 8781587017975575740452) (lf 15101305045) (lf 15101305045)) (lf 3449251)) (node (node (lf 8117414155484147122316) (lf 98966515908636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 119311039013063) (lf 1130511268542185492) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925315) (lf 9076870049835984470086) (lf 1925315) (lf 1925315)) (lf 3211591))) (node (node (node (lf 172037) (lf 1008913529116033048) (lf 172037) (lf 172037)) (node (lf 31339638464533) (lf 360488) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369477) (lf 1044943975603830854) (lf 48933972369477) (lf 48933972369477)) (lf 17114718439)) (node (node (lf 1171591) (lf 14228676692) (lf 1171591) (lf 1171591)) (node (lf 101717040857240) (lf 9371765743541136310324) (lf 101717040857240) (lf 101717040857240)) (node (lf 12691792317210438467608) (lf 8560181040999756775438) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 114852565098911132447113276)) (node (node (lf 118209782210711) (lf 1143997876692058136) (lf 118209782210711) (lf 118209782210711)) (node (lf 1613893) (lf 117661435084876) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 9445561719338782097446) (lf 8523604055) (lf 8523604055)) (lf 3326231)) (node (node (lf 6509797401) (lf 9371846795140289593372) (lf 6509797401) (lf 6509797401)) (node (lf 13758980235) (lf 1130533258909286422) (lf 13758980235) (lf 13758980235)) (node (lf 16443580645) (lf 8707908156658962727000) (lf 16443580645) (lf 16443580645)) (lf 3424599))) (node (node (node (lf 122887) (lf 89620801388574) (lf 122887) (lf 122887)) (node (lf 101716973625493) (lf 139646432968744) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 1130537660848177232) (lf 121510330671253) (lf 121510330671253)) (lf 16443662547)) (node (node (lf 46732801155093) (lf 85772107743256) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564851) (lf 954863182198341686) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 9076861015148939018260) (lf 761931) (lf 761931)) (lf 115457101795695841518534718)) (node (node (lf 5972893717) (lf 138548666662936) (lf 5972893717) (lf 5972893717)) (node (lf 8412670172895966150788) (lf 9372081019704308629600) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106390194929471084095537232) (lf 8707755023276515573828) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3260711)) (node (node (lf 98967120789636) (lf 138548935098396) (lf 98967120789636) (lf 98967120789636)) (node (lf 114912724082885) (lf 828753601303609382) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798663) (lf 9445804952201567518828) (lf 7986798663) (lf 7986798663)) (lf 3490145))) (node (node (node (lf 2751668229) (lf 123156241842216) (lf 2751668229) (lf 2751668229)) (node (lf 65424767508503) (lf 15033172008) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 1130534363923857512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1135041811574325428)) (node (node (lf 99516339626117) (lf 900803493189976088) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074925) (lf 1008918473160097856) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 9445480653445977653284) (lf 2056403) (lf 2056403)) (lf 8658067521)) (node (node (lf 253979) (lf 1134992876326158364) (lf 253979) (lf 253979)) (node (lf 57729796874311) (lf 1153059502712422412) (lf 57729796874311) (lf 57729796874311)) (node (lf 827459) (lf 9076861041537218084932) (lf 827459) (lf 827459)) (lf 3277113)) (node (node (lf 7046766631) (lf 10603560990) (lf 7046766631) (lf 7046766631)) (node (lf 7449747527) (lf 891813891691561016) (lf 7449747527) (lf 7449747527)) (lf 13282128667113555558440) (lf 3277173)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 1564815) (lf 9298077834343338311710) (lf 1564815) (lf 1564815)) (node (lf 14027432137) (lf 1130531062973005892) (lf 14027432137) (lf 14027432137)) (lf 7315497005)) (node (node (lf 112710479093899) (lf 1335360) (lf 112710479093899) (lf 112710479093899)) (node (lf 35737953558581) (lf 1135017065582231596) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 1153059509691744372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056315)) (node (node (lf 100615582834835) (lf 819738699360550936) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114325151) (lf 9298077857433082495048) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 8560262117887677497380) (lf 14832804045) (lf 14832804045)) (lf 3178761)) (node (node (lf 86441664369572064459407374) (lf 7822239228152575868956) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128107132035269) (lf 1130531059751780372) (lf 128107132035269) (lf 128107132035269)) (node (lf 8929278100447367282850) (lf 8707836094666878156880) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375437))) (node (node (node (lf 4630618117) (lf 878288799225069596) (lf 4630618117) (lf 4630618117)) (node (lf 93089501971846011145191444) (lf 954862082686615592) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610133) (lf 1071965573368102982) (lf 64327403610133) (lf 64327403610133)) (lf 7449976913)) (node (node (lf 1712271) (lf 1135030262339436640) (lf 1712271) (lf 1712271)) (node (lf 12416614552) (lf 1008905279020466228) (lf 12416614552) (lf 12416614552)) (node (lf 119311441764505) (lf 9076861011850404134926) (lf 119311441764505) (lf 119311441764505)) (lf 141304224653501)) (node (node (lf 7896026205551489900690) (lf 7896125281440327368728) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 97926090784102505085681668) (lf 138552156323916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523603999) (lf 8707908129171172032550) (lf 8523603999) (lf 8523603999)) (lf 3490077)) (node (node (lf 1297089471254331416) (lf 112160655638556) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 44535388921925) (lf 747687708499165220) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676933) (lf 9076861052532334362712) (lf 15906676933) (lf 15906676933)) (lf 3277145))) (node (node (node (lf 1543626759) (lf 1008895937332641822) (lf 1543626759) (lf 1543626759)) (node (lf 134702859460773) (lf 13422362664) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002018649834406036) (lf 1062968269717995608) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13724936101522781667380)) (node (node (lf 83418980840614172431630340) (lf 711652306961285144) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466539) (lf 1135007169977516086) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 9076680872263355498518) (lf 680011) (lf 680011)) (lf 9445881521099734106334)) (node (node (lf 5973155865) (lf 711654505984540700) (lf 5973155865) (lf 5973155865)) (node (lf 127008023060679) (lf 138003205521435) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709890961617) (lf 7969930296323065118788) (lf 123709890961617) (lf 123709890961617)) (lf 3375405)) (node (node (lf 1026919682161262724) (lf 86865713889310) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306155323589) (lf 1130512369261789222) (lf 130306155323589) (lf 130306155323589)) (lf 16577798375) (lf 3195235))) (node (node (node (lf 1188989886728814596) (lf 10939269164) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 101717107957911) (lf 17046683688) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415315) (lf 1153049058358591592) (lf 135804250415315) (lf 135804250415315)) (lf 65428660084791)) (node (node (lf 6641530511650192507012) (lf 1143997876691861528) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8389107757) (lf 963886874261880896) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 7969822192339821985828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304291885280)) (node (node (lf 1302683) (lf 900805692213264412) (lf 1302683) (lf 1302683)) (node (lf 7047028807) (lf 1130511268139532302) (lf 7047028807) (lf 7047028807)) (node (lf 843811) (lf 8560226107782356140102) (lf 843811) (lf 843811)) (lf 3350935)) (node (node (lf 10920940896786378440740) (lf 98966650126366) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5033746447) (lf 1044936279022436408) (lf 5033746447) (lf 5033746447)) (lf 128108541542600) (lf 3277175)))) (node (node (node (node (lf 1204363) (lf 734172511369134104) (lf 1204363) (lf 1204363)) (node (lf 1071961176328683662) (lf 9298122870339612098590) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1728595) (lf 1130534361507938372) (lf 1728595) (lf 1728595)) (lf 1135037413930598604)) (node (node (lf 112710479093893) (lf 13423370312) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737953558553) (lf 1008922871206674476) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106603545) (lf 8560117989505461846028) (lf 48934106603545) (lf 48934106603545)) (lf 2089211)) (node (node (lf 118208171548823) (lf 9371765728147973521432) (lf 118208171548823) (lf 118208171548823)) (node (lf 8657575993) (lf 117661166649416) (lf 8657575993) (lf 8657575993)) (node (lf 14832738461) (lf 9076861023945032040484) (lf 14832738461) (lf 14832738461)) (lf 3293449)) (node (node (lf 999903581552459918) (lf 954848888547180572) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 972891882211819716) (lf 1153006726691160084) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7047258181) (lf 9076843033735778336848) (lf 7047258181) (lf 7047258181)) (lf 3490125))) (node (node (node (lf 10000375941) (lf 107212853215260) (lf 10000375941) (lf 10000375941)) (node (lf 101716973740181) (lf 963870381587218472) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771155) (lf 1153030366660919366) (lf 134704738771155) (lf 134704738771155)) (lf 7315726417)) (node (node (lf 1543675923) (lf 17047249022) (lf 1543675923) (lf 1543675923)) (node (lf 516123) (lf 109963242962996) (lf 516123) (lf 516123)) (node (lf 123709622493385) (lf 7969822183543728963604) (lf 123709622493385) (lf 123709622493385)) (lf 9445872513900345000124)) (node (node (lf 1253401) (lf 9298113859841822457880) (lf 1253401) (lf 1253401)) (node (lf 125907840344261) (lf 123159530176596) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587351) (lf 8560172056890246201400) (lf 17114587351) (lf 17114587351)) (lf 3178785)) (node (node (lf 1351843) (lf 116558702215196) (lf 1351843) (lf 1351843)) (node (lf 59928820162629) (lf 936838887815544859) (lf 59928820162629) (lf 59928820162629)) (node (lf 15369543845) (lf 9003074085033454960744) (lf 15369543845) (lf 15369543845)) (lf 3440987))) (node (node (node (lf 4765048839) (lf 1134996726899245086) (lf 4765048839) (lf 4765048839)) (node (lf 9002857885867424759972) (lf 13690830888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1130538760896692312) (lf 1761367) (lf 1761367)) (lf 139104664461493)) (node (node (lf 99516339626131) (lf 7526983234382605828120) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056363) (lf 123157516910646) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 9076861016248450646038) (lf 1810635) (lf 1810635)) (lf 2105473)) (node (node (lf 119309428007061) (lf 8264852999531353325596) (lf 119309428007061) (lf 119309428007061)) (node (lf 1035937878814244998) (lf 738675560435449868) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9445746397716005191888) (lf 8560262135479863541828) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522861)) (node (node (lf 88859811120682653817520134) (lf 10603528222) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886822541) (lf 1044926383417786406) (lf 130305886822541) (lf 130305886822541)) (lf 16040911047) (lf 3309929))) (node (node (node (lf 1006739467) (lf 123156241842220) (lf 1006739467) (lf 1006739467)) (node (lf 135802102669479) (lf 1135006070465789996) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 1099008061853302892) (lf 119311441649815) (lf 119311441649815)) (lf 13798700558169410289718)) (node (node (lf 7822230220957683957892) (lf 954846689523761176) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16980091037) (lf 1144030862041055296) (lf 16980091037) (lf 16980091037)) (node (lf 8389402717) (lf 9445561718239270469668) (lf 8389402717) (lf 8389402717)) (lf 17249059040)) (node (node (lf 1946329101) (lf 10469343260) (lf 1946329101) (lf 1946329101)) (node (lf 5973286981) (lf 1130531059349127182) (lf 5973286981) (lf 5973286981)) (node (lf 1990885) (lf 8560262136579375169606) (lf 1990885) (lf 1990885)) (lf 3522881)) (node (node (lf 15771984011) (lf 9297978755151535980574) (lf 15771984011) (lf 15771984011)) (node (lf 1712209) (lf 1071957876786708536) (lf 1712209) (lf 1712209)) (lf 16040960235) (lf 3187075))))) (node (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 11068532865973856010252) (lf 1008893184392560670) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 663625) (lf 891820488761327684) (lf 663625) (lf 663625)) (lf 1941613)) (node (node (lf 7453250302387237781643) (lf 12080930868) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010591510958326464662) (lf 123151745286188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 1153051255569866860) (lf 135804653068487) (lf 135804653068487)) (lf 135805189939383)) (node (node (lf 47832446984211) (lf 810731500105793560) (lf 47832446984211) (lf 47832446984211)) (node (lf 8523341879) (lf 15033172032) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 7969930278730879074340) (lf 8389369933) (lf 8389369933)) (lf 3219847)) (node (node (lf 990878240020267148) (lf 7527082315773431414812) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 114912455614661) (lf 698140415546802196) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892547) (lf 9445777909713082318918) (lf 1892547) (lf 1892547)) (lf 3293509))) (node (node (node (lf 7158066364012550996100) (lf 107212584779800) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1482805) (lf 109955994976296) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 936857584546742342) (lf 14430134419) (lf 14430134419)) (lf 1957999)) (node (node (lf 10671480971) (lf 1144026468625399884) (lf 10671480971) (lf 10671480971)) (node (lf 11511025036863824265240) (lf 819754092523339828) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48933972287513) (lf 7674584203072756809742) (lf 48933972287513) (lf 48933972287513)) (lf 114852675792889672658419772)) (node (node (lf 118208171532435) (lf 1008889885857677336) (lf 118208171532435) (lf 118208171532435)) (node (lf 1630403) (lf 8265096220299510841420) (lf 1630403) (lf 1630403)) (node (lf 8523620447) (lf 8560118003799113007142) (lf 8523620447) (lf 8523620447)) (lf 3195157)) (node (node (lf 6509813785) (lf 1144000075715313692) (lf 6509813785) (lf 6509813785)) (node (lf 1663051) (lf 1044920335768289302) (lf 1663051) (lf 1663051)) (node (lf 7852564517) (lf 9445804936808404729936) (lf 7852564517) (lf 7852564517)) (lf 3391829))) (node (node (node (lf 13221798021) (lf 89620801191966) (lf 13221798021) (lf 13221798021)) (node (lf 103916265447589) (lf 123151745286184) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771141) (lf 1062963871671484496) (lf 134704738771141) (lf 134704738771141)) (lf 1657395038865129552)) (node (node (lf 7748434236364146507923) (lf 7526974227183351070744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548459) (lf 9371954894725486215220) (lf 1548459) (lf 1548459)) (node (lf 1008925627905638552) (lf 7674737328758622568468) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 115457138711704186634747998)) (node (node (lf 5972893719) (lf 9371909843336049639448) (lf 5972893719) (lf 5972893719)) (node (lf 7822338331541218279556) (lf 9371954913417183887446) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510321745) (lf 7674737355146901635140) (lf 6510321745) (lf 6510321745)) (lf 3309861)) (node (node (lf 88255274378863047984037892) (lf 9371909845535072895004) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827885064449117683724) (lf 1062939682415673380) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7047274535) (lf 9445831971600308535400) (lf 7047274535) (lf 7047274535)) (lf 3375457))) (node (node (node (lf 13355901063) (lf 109964249595944) (lf 13355901063) (lf 13355901063)) (node (lf 1499191) (lf 14227767336) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 1062977065811017832) (lf 47834326425623) (lf 47834326425623)) (lf 1135041812513849524)) (node (node (lf 99516071190661) (lf 9371657641756916432920) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362575917) (lf 1144024264971190336) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 8560036937906308562980) (lf 2056415) (lf 2056415)) (lf 8658083905)) (node (node (lf 118759605084308) (lf 918820090991149084) (lf 118759605084308) (lf 118759605084308)) (node (lf 48933166964805) (lf 1130533258238197772) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153045214430691536) (lf 9076843027138708570180) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3424567)) (node (node (lf 2751782949) (lf 918821190502809630) (lf 2751782949) (lf 2751782949)) (node (lf 8707854107422429315212) (lf 1130537658029604902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1908841) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 1564839) (lf 109961766567966) (lf 1564839) (lf 1564839)) (node (lf 6510223437) (lf 1130517868833275972) (lf 6510223437) (lf 6510223437)) (lf 68726792478765)) (node (node (lf 9887797112474035109892) (lf 13087719478) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9076653869361651826838) (lf 918844280247222316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 1153059509289091182) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1112522164304265398)) (node (node (lf 84023517546404981246148614) (lf 8264952076524132401176) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 17114325175) (lf 17046683712) (lf 17114325175) (lf 17114325175)) (node (lf 15101305037) (lf 9002947946860493013028) (lf 15101305037) (lf 15101305037)) (lf 3482023)) (node (node (lf 1302559) (lf 9371756723147742019612) (lf 1302559) (lf 1302559)) (node (lf 128107132035271) (lf 1130512368053829652) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925283) (lf 9445804931310846591046) (lf 1925283) (lf 1925283)) (lf 3260743))) (node (node (node (lf 303109) (lf 10939990040) (lf 303109) (lf 303109)) (node (lf 64325255864357) (lf 138546786959400) (lf 64325255864357) (lf 64325255864357)) (node (lf 46734814781461) (lf 1130531063107223622) (lf 46734814781461) (lf 46734814781461)) (lf 139654017663206)) (node (node (lf 1302671) (lf 14362894422) (lf 1302671) (lf 1302671)) (node (lf 12416630964) (lf 918833285130879028) (lf 12416630964) (lf 12416630964)) (node (lf 12691792317210304249880) (lf 9076734911060837531662) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 141304224719085)) (node (node (lf 118209782145159) (lf 7822320290746845429784) (lf 118209782145159) (lf 118209782145159)) (node (lf 46734412161093) (lf 123158993305676) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 8560172046994641551398) (lf 6376054815) (lf 6376054815)) (lf 3375389)) (node (node (lf 6510092317) (lf 7822338307344378200092) (lf 6510092317) (lf 6510092317)) (node (lf 15772246155) (lf 1130534358420930582) (lf 15772246155) (lf 15772246155)) (node (lf 15638241477) (lf 9076843038133824847960) (lf 15638241477) (lf 15638241477)) (lf 3490135))) (node (node (node (lf 188423) (lf 107212987432990) (lf 188423) (lf 188423)) (node (lf 134702591025317) (lf 918844280247222312) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 1130538760359821392) (lf 134704470204565) (lf 134704470204565)) (lf 16577880275)) (node (node (lf 46732801187861) (lf 9297861658262689251352) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564843) (lf 963870381587300406) (lf 1564843) (lf 1564843)) (node (lf 761883) (lf 7674584207470803320854) (lf 761883) (lf 761883)) (lf 141304358953199)) (node (node (lf 466969) (lf 139648178307096) (lf 466969) (lf 466969)) (node (lf 1630279) (lf 139654889193596) (lf 1630279) (lf 1630279)) (node (lf 123710025179345) (lf 8781541999571487998020) (lf 123710025179345) (lf 123710025179345)) (lf 3309863)) (node (node (lf 125356406513826) (lf 139648446742556) (lf 125356406513826) (lf 125356406513826)) (node (lf 130305886871749) (lf 1130504672680280102) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798631) (lf 9076897092324469669996) (lf 7986798631) (lf 7986798631)) (lf 3514795))) (node (node (node (lf 4899282969) (lf 1335336) (lf 4899282969) (lf 4899282969)) (node (lf 65424633159703) (lf 1135030259721961512) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 1130537662458789992) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2023543)) (node (node (lf 117108525670533) (lf 963853888912687128) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074909) (lf 13690830912) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 7231952429390097743908) (lf 1728667) (lf 1728667)) (lf 70926889394241)) (node (node (lf 221203) (lf 1144000075715117084) (lf 221203) (lf 221203)) (node (lf 5436416071) (lf 698139315632504846) (lf 5436416071) (lf 5436416071)) (node (lf 827427) (lf 9445795923012080205892) (lf 827427) (lf 827427)) (lf 3309881)) (node (node (lf 3825541157) (lf 1134993975837818910) (lf 3825541157) (lf 3825541157)) (node (lf 5436399631) (lf 1130512370469748792) (lf 5436399631) (lf 5436399631)) (lf 128108541542600) (lf 3309941)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 1958079) (lf 116558836432926) (lf 1958079) (lf 1958079)) (node (lf 15101206733) (lf 1062957274601717828) (lf 15101206733) (lf 15101206733)) (lf 68726792233005)) (node (node (lf 10537246853) (lf 1597504) (lf 10537246853) (lf 10537246853)) (node (lf 31339772813353) (lf 1144024264971190316) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798001593970114710) (lf 1153059509825962102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1024123)) (node (node (lf 118207768879251) (lf 8264961083723387158552) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362592313) (lf 116561655005256) (lf 4362592313) (lf 4362592313)) (node (lf 16980353237) (lf 8707908128071660404772) (lf 16980353237) (lf 16980353237)) (lf 3211529)) (node (node (lf 855771350710796430) (lf 100066027552796) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 128107668906181) (lf 1062934734143586324) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876069) (lf 9445705857616602398800) (lf 1876069) (lf 1876069)) (lf 3391821))) (node (node (node (lf 2483200005) (lf 89620666974236) (lf 2483200005) (lf 2483200005)) (node (lf 93091568025198314593337364) (lf 1008905279020367912) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 1130534361642156102) (lf 64327135043605) (lf 64327135043605)) (lf 8657952873)) (node (node (lf 1712269) (lf 16912769148) (lf 1712269) (lf 1712269)) (node (lf 499755) (lf 12080119860) (lf 499755) (lf 499755)) (node (lf 123709622509769) (lf 9076870019049658892302) (lf 123709622509769) (lf 123709622509769)) (lf 139104664527037)) (node (node (lf 7896026202252887867526) (lf 112160387203096) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 97926681079912863791333380) (lf 139651667968076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321431) (lf 9445777892120896274470) (lf 15101321431) (lf 15101321431)) (lf 3522845)) (node (node (lf 1297089473536049176) (lf 9298077833243826683932) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 59928551710789) (lf 828752501791981604) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676901) (lf 9445795934007196483672) (lf 15906676901) (lf 15906676901)) (lf 3342681))) (node (node (node (lf 4764852231) (lf 1008913529518686238) (lf 4764852231) (lf 4764852231)) (node (lf 134702859460757) (lf 1135017065582231592) (lf 134702859460757) (lf 134702859460757)) (node (lf 9002984002601856041108) (lf 1130533263338471512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13724904574675183108148)) (node (node (lf 86321931657363) (lf 6641539518842936737816) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466523) (lf 1144014369366474806) (lf 1466523) (lf 1466523)) (node (lf 104576584825608356753915930) (lf 8560181045397803286550) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445881521099733975230)) (node (node (lf 101715094462613) (lf 6715326497336932417564) (lf 101715094462613) (lf 101715094462613)) (node (lf 118210990497927) (lf 129752774959212) (lf 118210990497927) (lf 118210990497927)) (node (lf 141302345474265) (lf 8560226106682844512324) (lf 141302345474265) (lf 141302345474265)) (lf 3391789)) (node (node (lf 1368103) (lf 918821190502776862) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 936839992360697894) (lf 114912724033677) (lf 114912724033677)) (lf 15638257863) (lf 3178857))) (node (node (node (lf 9740205152083657146372) (lf 13086752812) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 135802102669491) (lf 98960341893164) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748119) (lf 1153059508886437992) (lf 119311441748119) (lf 119311441748119)) (lf 69826975031351)) (node (node (lf 7822122132367603810436) (lf 810731499300421656) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8389107741) (lf 1008922871206674496) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 8560118002699601379364) (lf 1810525) (lf 1810525)) (lf 17249059068)) (node (node (lf 1269907) (lf 918820090991181852) (lf 1269907) (lf 1269907)) (node (lf 57729796874309) (lf 891797947900542990) (lf 57729796874309) (lf 57729796874309)) (node (lf 106994141370981130044981282) (lf 8707800060372300988486) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375425)) (node (node (lf 1400875) (lf 9297969747952281223198) (lf 1400875) (lf 1400875)) (node (lf 6375923727) (lf 1130531062167699512) (lf 6375923727) (lf 6375923727)) (lf 15638249672) (lf 3309943)))) (node (node (node (node (lf 1335435) (lf 878287699444989976) (lf 1335435) (lf 1335435)) (node (lf 3691421747) (lf 123155906297886) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1130537660042870852) (lf 5839167571) (lf 5839167571)) (lf 138554371817700)) (node (node (lf 918820095354028164) (lf 954875284275494988) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 35737953542185) (lf 1008923970718318636) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287348809) (lf 8560172032700990390284) (lf 53332287348809) (lf 53332287348809)) (lf 2056435)) (node (node (lf 100615582834823) (lf 900803493190172696) (lf 100615582834823) (lf 100615582834823)) (node (lf 11806492703664705601592) (lf 123158724870216) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16980353181) (lf 9445795905419894161444) (lf 16980353181) (lf 16980353181)) (lf 3326217)) (node (node (lf 2080612377) (lf 963856087936139292) (lf 2080612377) (lf 2080612377)) (node (lf 1044949476249747652) (lf 1153059503249293332) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047258149) (lf 9445777915210640457808) (lf 7047258149) (lf 7047258149)) (lf 3539277))) (node (node (node (lf 11074117765) (lf 954870333855924252) (lf 11074117765) (lf 11074117765)) (node (lf 134702591025331) (lf 1008906378532012072) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307530389) (lf 1153059506604736582) (lf 119311307530389) (lf 119311307530389)) (lf 8657903697)) (node (node (lf 10134659219) (lf 5829873772398985314328) (lf 10134659219) (lf 10134659219)) (node (lf 417835) (lf 9298077846437966217268) (lf 417835) (lf 417835)) (node (lf 123709622493337) (lf 8560117993903508357140) (lf 123709622493337) (lf 123709622493337)) (lf 9445872513899808129212)) (node (node (lf 1677910037) (lf 9371900836136794882072) (lf 1677910037) (lf 1677910037)) (node (lf 112713432342661) (lf 9371954912317672259668) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967038111) (lf 8707908139066776682552) (lf 14967038111) (lf 14967038111)) (lf 3244321)) (node (node (lf 1368227) (lf 9298113862040845713436) (lf 1368227) (lf 1368227)) (node (lf 44535388872717) (lf 936838892849070116) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892455) (lf 9076861061328427384936) (lf 1892455) (lf 1892455)) (lf 3473755))) (node (node (node (lf 10134610055) (lf 1135014319085289502) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759956) (lf 1135019264605519912) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 1153040260453302299) (lf 65426915254343) (lf 65426915254343)) (lf 139104664330421)) (node (node (lf 117108525670547) (lf 7822131139562495524888) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056347) (lf 9371954895824997842998) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 6789149506826970382372) (lf 2056413) (lf 2056413)) (lf 8658083965)) (node (node (lf 101165338640532) (lf 86871887822876) (lf 101165338640532) (lf 101165338640532)) (node (lf 8486466154191170060422) (lf 882790748511567884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013431976714764496) (lf 8707836088069808390212) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391797)) (node (node (lf 10847144912192639614982) (lf 1134993975837786142) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854109071898132676) (lf 1130531060959739942) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040911015) (lf 3342697))) (node (node (node (lf 2885804043) (lf 1335340) (lf 2885804043) (lf 2885804043)) (node (lf 135802102669463) (lf 100059853537324) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 1130537662727225452) (lf 135804250415255) (lf 135804250415255)) (lf 13798732086115580952630)) (node (node (lf 7822230220957885309060) (lf 963853888912719896) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 138551150149788) (lf 1008923970718318656) (lf 138551150149788) (lf 138551150149788)) (node (lf 6510321693) (lf 7674728330355460833316) (lf 6510321693) (lf 6510321693)) (lf 17249042656)) (node (node (lf 85837127663780156267462668) (lf 1134992876326191132) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7047028805) (lf 1062934733740933134) (lf 7047028805) (lf 7047028805)) (node (lf 1876163) (lf 8707836089169320017990) (lf 1876163) (lf 1876163)) (lf 3547567)) (node (node (lf 59926403915789) (lf 9371765731446508404766) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448841) (lf 1130534360702631992) (lf 5436448841) (lf 5436448841)) (lf 15906726091) (lf 3219847))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400999) (lf 10603724830) (lf 1400999) (lf 1400999)) (node (lf 794705) (lf 891820486613844036) (lf 794705) (lf 794705)) (lf 8389501035)) (node (node (lf 1155085) (lf 13087703092) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 524332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 1153059509154873452) (lf 122609976533143) (lf 122609976533143)) (lf 1144050111280365782)) (node (node (lf 47832447049751) (lf 7379508360984463310872) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 1135030259721961536) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 8560226089090658467876) (lf 6241755165) (lf 6241755165)) (lf 3293443)) (node (node (lf 990895282651873428) (lf 7896017197248293535772) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 119310502125765) (lf 1130494775867523092) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892515) (lf 9076861042636729712710) (lf 1892515) (lf 1892515)) (lf 3342661))) (node (node (node (lf 1089541) (lf 900827138058944536) (lf 1089541) (lf 1089541)) (node (lf 29140480991253) (lf 112155286667304) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929188018558074372242) (lf 1130517868967493702) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 8523735147)) (node (node (lf 1171595) (lf 963886874261880867) (lf 1171595) (lf 1171595)) (node (lf 11511056563710617518104) (lf 8264961099116549947444) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 53332287234073) (lf 9445561706144642564110) (lf 53332287234073) (lf 53332287234073)) (lf 114852675792889672658288700)) (node (node (lf 100615985488007) (lf 10201071640) (lf 100615985488007) (lf 100615985488007)) (node (lf 1663171) (lf 116561923440716) (lf 1663171) (lf 1663171)) (node (lf 6510338079) (lf 8707691956389057855526) (lf 6510338079) (lf 6510338079)) (lf 3162391)) (node (node (lf 6510092319) (lf 7896107269240841109532) (lf 6510092319) (lf 6510092319)) (node (lf 630859) (lf 1130531059885998102) (lf 630859) (lf 630859)) (node (lf 6778560549) (lf 9445831958406169002064) (lf 6778560549) (lf 6778560549)) (lf 3424597))) (node (node (node (lf 882795696851353733) (lf 89620801224734) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 103916265447573) (lf 524328) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307415701) (lf 1130533262801600592) (lf 119311307415701) (lf 119311307415701)) (lf 7986913395)) (node (node (lf 1220629) (lf 7822122132363240767512) (lf 1220629) (lf 1220629)) (node (lf 1548443) (lf 900819985864589366) (lf 1548443) (lf 1548443)) (node (lf 977398781112287384) (lf 8560226080294565445652) (lf 977398781112287384) (lf 977398781112287384)) (lf 115457138711704186634616894)) (node (node (lf 204821) (lf 123155503644696) (lf 204821) (lf 204821)) (node (lf 8412634141899923931268) (lf 138553498501216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510288977) (lf 7969885260326791331908) (lf 6510288977) (lf 6510288977)) (lf 3162407)) (node (node (lf 88255274414891845003001860) (lf 123155772080156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827939109294114947084) (lf 1071946881670430756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927751) (lf 9445840978799563292776) (lf 7449927751) (lf 7449927751)) (lf 3408225))) (node (node (node (lf 13356032135) (lf 112155286634531) (lf 13356032135) (lf 13356032135)) (node (lf 31339772698647) (lf 1135023662652096552) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 1130533264412213352) (lf 52232641372183) (lf 52232641372183)) (lf 1103514964915290292)) (node (node (lf 117108257235077) (lf 819738698689347608) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362575901) (lf 954875276826345536) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 8707610890496253411364) (lf 1826971) (lf 1826971)) (lf 70927023611969)) (node (node (lf 1269787) (lf 1008892084880736284) (lf 1269787) (lf 1269787)) (node (lf 57729259987013) (lf 1130534357749841932) (lf 57729259987013) (lf 57729259987013)) (node (lf 843877) (lf 9445777908613570691140) (lf 843877) (lf 843877)) (lf 3178809)) (node (node (lf 3825541159) (lf 963857187447603230) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898083468) (lf 1153059504457252902) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 57731139051561) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 1368207) (lf 7822338308443889827870) (lf 1368207) (lf 1368207)) (node (lf 6510223433) (lf 1130522266879852612) (lf 6510223433) (lf 6510223433)) (lf 8389501005)) (node (node (lf 10537246859) (lf 112163272884288) (lf 10537246859) (lf 10537246859)) (node (lf 9076653868811560468630) (lf 954873077803057196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 1130538762775740532) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1144050110474928310)) (node (node (lf 84023517546408279848181766) (lf 98966247473176) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564831) (lf 1144052852273938496) (lf 1564831) (lf 1564831)) (node (lf 16980386013) (lf 9076734923155465437220) (lf 16980386013) (lf 16980386013)) (lf 3514795)) (node (node (lf 2080563215) (lf 819740898383806492) (lf 2080563215) (lf 2080563215)) (node (lf 128107668906183) (lf 1130517865612050452) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990851) (lf 9445840960107865620550) (lf 1990851) (lf 1990851)) (lf 3293511))) (node (node (node (lf 565253) (lf 13087473688) (lf 565253) (lf 565253)) (node (lf 64325255864341) (lf 98960341893160) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 1062958374113345606) (lf 64327403610181) (lf 64327403610181)) (lf 7449976937)) (node (node (lf 1171597) (lf 15033720928) (lf 1171597) (lf 1171597)) (node (lf 101717040857240) (lf 954862082686713908) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709622509781) (lf 9445705821332718682126) (lf 123709622509781) (lf 123709622509781)) (lf 141304224719037)) (node (node (lf 6715326495144419672198) (lf 109961363914776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 55531042086981) (lf 9298167931624653324364) (lf 55531042086981) (lf 55531042086981)) (node (lf 1040479) (lf 8560226090190170095654) (lf 1040479) (lf 1040479)) (lf 3391773)) (node (node (lf 6510092313) (lf 7896125283639350624284) (lf 6510092313) (lf 6510092313)) (node (lf 1053954476615417994) (lf 1130538756467507222) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638241445) (lf 9445777919608686968920) (lf 15638241445) (lf 15638241445)) (lf 3178841))) (node (node (node (lf 319495) (lf 918841536971112478) (lf 319495) (lf 319495)) (node (lf 134702591025301) (lf 954873077803057192) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 1153059507275825232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2007157)) (node (node (lf 83417800140907063963435012) (lf 9371648634557661675544) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564827) (lf 1008906378532094006) (lf 1564827) (lf 1564827)) (node (lf 778323) (lf 9445561710542689075222) (lf 778323) (lf 778323)) (lf 141304358887647)) (node (node (lf 729113) (lf 9372080980121890029592) (lf 729113) (lf 729113)) (node (lf 5839069255) (lf 137998775836694) (lf 5839069255) (lf 5839069255)) (node (lf 141302345490649) (lf 9076689904751377694788) (lf 141302345490649) (lf 141302345490649)) (lf 3326247)) (node (node (lf 125355399856260) (lf 9372080982320913285148) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713566560397) (lf 1130511269750145062) (lf 112713566560397) (lf 112713566560397)) (node (lf 6912794663) (lf 9445831973799331790956) (lf 6912794663) (lf 6912794663)) (lf 3539297))) (node (node (node (lf 1188972293469028356) (lf 1597480) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 93696104730989123407855638) (lf 1144037459110920232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 1108013062084804712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 69826975260759)) (node (node (lf 117110136348821) (lf 1008889885857480728) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107765) (lf 1135019264605519936) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 7305739405685070168100) (lf 2056395) (lf 2056395)) (lf 8657838145)) (node (node (lf 221195) (lf 819740897712635932) (lf 221195) (lf 221195)) (node (lf 57730333745223) (lf 738675560569667598) (lf 57730333745223) (lf 57730333745223)) (node (lf 942183) (lf 9445831951809099235396) (lf 942183) (lf 942183)) (lf 3359035)) (node (node (lf 7046766629) (lf 810734798640676894) (lf 7046766629) (lf 7046766629)) (node (lf 7449747471) (lf 1130517868027969592) (lf 7449747471) (lf 7449747471)) (lf 15638249700) (lf 3162487)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 1958031) (lf 9298113863140357341214) (lf 1958031) (lf 1958031)) (node (lf 15101206729) (lf 1062957272454234180) (lf 15101206729) (lf 15101206729)) (lf 139104127639757)) (node (node (lf 13758472325) (lf 138549404860480) (lf 13758472325) (lf 13758472325)) (node (lf 31339772813337) (lf 1008918473160097836) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 7305649320498383061004) (lf 1777753) (lf 1777753)) (lf 1040507)) (node (node (lf 87421443301511) (lf 100065759117336) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362575929) (lf 9298113886230101524552) (lf 4362575929) (lf 4362575929)) (node (lf 14832803997) (lf 9003056033251550101540) (lf 14832803997) (lf 14832803997)) (lf 3227913)) (node (node (lf 999886538786652302) (lf 9371765730346996776988) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128107668971721) (lf 1130533258775068692) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315726437) (lf 8707908152260916215888) (lf 7315726437) (lf 7315726437)) (lf 3440973))) (node (node (node (lf 4630683653) (lf 89620667007004) (lf 4630683653) (lf 4630683653)) (node (lf 93091568025198314593222676) (lf 12080021544) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762089264516544363790356) (lf 1130537660177088582) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7449944145)) (node (node (lf 13959807116) (lf 16913031292) (lf 13959807116) (lf 13959807116)) (node (lf 516147) (lf 1135006070465888308) (lf 516147) (lf 516147)) (node (lf 123709622509721) (lf 7305649324896429572116) (lf 123709622509721) (lf 123709622509721)) (lf 9445872513900345131228)) (node (node (lf 7896026205551489900678) (lf 9298077831044803428376) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 97926681115941660810297348) (lf 117661971955796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114603743) (lf 9076861025044543668262) (lf 17114603743) (lf 17114603743)) (lf 3359007)) (node (node (lf 303139) (lf 9371864809538799108124) (lf 303139) (lf 303139)) (node (lf 42336231399437) (lf 882795697320525860) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443547845) (lf 9445804941206451241048) (lf 16443547845) (lf 16443547845)) (lf 3359067))) (node (node (node (lf 2617434119) (lf 10940039198) (lf 2617434119) (lf 2617434119)) (node (lf 134702322458773) (lf 1144024264971190312) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 1130534362850115672) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13724936101521842143284)) (node (node (lf 99516071190675) (lf 6715326495137909162008) (lf 99516071190675) (lf 99516071190675)) (node (lf 2056371) (lf 7896107283534492270646) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 8707908120375079010326) (lf 1827037) (lf 1827037)) (lf 9445881521099197104318)) (node (node (lf 119307280507029) (lf 711654507326717980) (lf 119307280507029) (lf 119307280507029)) (node (lf 1035945575462789314) (lf 138005084799003) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 141302345474257) (lf 8707800059272789360708) (lf 141302345474257) (lf 141302345474257)) (lf 3440941)) (node (node (lf 10846928731713944436742) (lf 954849988058611742) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 130306155323533) (lf 1130517866820010022) (lf 130306155323533) (lf 130306155323533)) (lf 15638257831) (lf 3211625))) (node (node (node (lf 1188989886728962054) (lf 112161125400620) (lf 1188989886728962054) (lf 1188989886728962054)) (node (lf 105015777091735) (lf 918833285130780716) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881991) (lf 1071986464089030764) (lf 122610110881991) (lf 122610110881991)) (lf 13798732086116386390102)) (node (node (lf 7822230220957885309074) (lf 819738698689380376) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12685058205) (lf 14227767360) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 8707691955289546227748) (lf 6510321749) (lf 6510321749)) (lf 141304291885280)) (node (node (lf 1269899) (lf 963856087935975452) (lf 1269899) (lf 1269899)) (node (lf 5436416069) (lf 936833944174329870) (lf 5436416069) (lf 5436416069)) (node (lf 1892581) (lf 9076734941847163109446) (lf 1892581) (lf 1892581)) (lf 3408193)) (node (node (lf 1400971) (lf 8264961087021922041886) (lf 1400971) (lf 1400971)) (node (lf 7449665551) (lf 1062950677531951160) (lf 7449665551) (lf 7449665551)) (lf 15638233288) (lf 3342711)))) (node (node (node (node (lf 1597579) (lf 878288798956634136) (lf 1597579) (lf 1597579)) (node (lf 12282405043) (lf 9371954882630858309662) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 1130538759554515012) (lf 14430150867) (lf 14430150867)) (lf 130307833233612)) (node (node (lf 1171471) (lf 13691805772) (lf 1171471) (lf 1171471)) (node (lf 35737953542169) (lf 15033172012) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348761) (lf 9445705820233207054348) (lf 53332287348761) (lf 53332287348761)) (lf 2056427)) (node (node (lf 118207768879239) (lf 918817891968090136) (lf 118207768879239) (lf 118207768879239)) (node (lf 565315) (lf 9371954905720602493000) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 9445804912619148918820) (lf 1826911) (lf 1826911)) (lf 3195149)) (node (node (lf 4362330141) (lf 1008892084880932892) (lf 4362330141) (lf 4362330141)) (node (lf 1044953874296258756) (lf 738675561106538518) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7852630117) (lf 9076861048134287851600) (lf 7852630117) (lf 7852630117)) (lf 3359055))) (node (node (node (lf 13221601413) (lf 1008913529384468508) (lf 13221601413) (lf 13221601413)) (node (lf 99517816152213) (lf 12214255656) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237829) (lf 1130522267685158992) (lf 121510599237829) (lf 121510599237829)) (lf 1657395038999380072)) (node (node (lf 12013707411) (lf 702645107706527768) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558540946620442) (lf 8265096207105371308084) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311307448473) (lf 7305793440084505690132) (lf 119311307448473) (lf 119311307448473)) (lf 9335178535360133824700)) (node (node (lf 48929945346069) (lf 8265105198911463276568) (lf 48929945346069) (lf 48929945346069)) (node (lf 117111478853765) (lf 139652204838996) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587295) (lf 9445777902016500924472) (lf 17114587295) (lf 17114587295)) (lf 3178789)) (node (node (lf 1400995) (lf 9371900838335818137628) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 936838890701586468) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449944167) (lf 9445795942803289505896) (lf 7449944167) (lf 7449944167)) (lf 3490139))) (node (node (node (lf 11208351879) (lf 2953117731) (lf 11208351879) (lf 11208351879)) (node (lf 9002839869819446395028) (lf 1144026463994478632) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1153040262265569368) (lf 48934106488855) (lf 48934106488855)) (lf 134705544077493)) (node (node (lf 86321931657349) (lf 7895918115857467949080) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227824150015983770) (lf 954873077803057216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 7231871364596804927524) (lf 1810587) (lf 1810587)) (lf 70927023841377)) (node (node (lf 118757524684948) (lf 9297870667660967264284) (lf 118757524684948) (lf 118757524684948)) (node (lf 1035945575395639430) (lf 1130517865075179532) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1153045214564942040) (lf 9076770969544670511172) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3424565)) (node (node (lf 12282290311) (lf 1144001175226744862) (lf 12282290311) (lf 12282290311)) (node (lf 8117504253868195217548) (lf 1062940781927301158) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577781959) (lf 3285391))) (node (node (node (lf 9597722763) (lf 138549404860460) (lf 9597722763) (lf 9597722763)) (node (lf 100617327796375) (lf 112155286831148) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 1108015261108060268) (lf 135804116164807) (lf 135804116164807)) (lf 113039213249465437307715638)) (node (node (lf 1237015) (lf 10200907800) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 14362001472) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 8560172045895129923620) (lf 6241820749) (lf 6241820749)) (lf 3162371)) (node (node (lf 103914386137229) (lf 1144000075715149852) (lf 103914386137229) (lf 103914386137229)) (node (lf 5973352521) (lf 1071941932995690510) (lf 5973352521) (lf 5973352521)) (node (lf 1876131) (lf 9445705852119044259910) (lf 1876131) (lf 1876131)) (lf 3178821)) (node (node (lf 11068532865973856059428) (lf 918821190502973470) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 6510223437) (lf 1130537659237564472) (lf 6510223437) (lf 6510223437)) (lf 16040943819) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p25398 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c4c66687911e5609ec678814304ca0a9c38a87fd0f02125c1908bbf17760d44233846514a623c41ca84bf098233f45328a6b066a13dc1da84d50f72200c3e3831b0a953cae2eb8f29837a078a789c5d7037a3c4a78fc0511e3e3c9e013802f005632e467e8447064616b4792c39506913a2e0dc814304ce3a2c03b4f1f9e3e01ca791c3210372173c0ed835104ca3c8622d868c9e373bbc2e98f1a9e3f173c78ec1b91de53c6e529839b1e3316b42f74eef9a0234140288d0f1e221e243fd87131ddd3c5e2d68f158ba617ba789c28303c53c4619085cb08ba0d42787c22505493c36189853f03313c2e323867a9e131f6c2f54f07801200642db8f05888a0d22781c44701e93c06707878a9dff1dcc3c84efd8f861d3277dc4e307b93be62cb85ea9def06e42e78371029e3bd603b8ef38e361f0c3a681d89de30fdc6854eef829e01da776c5890cc1124e18f85a3085e0cda248c49109c2124a775c0671c3d3ba6259841f091d3b9e32485b70b253b9621883369bcf0c8c6f34ee3809a043400180749dc309b402b4edf86c20e1c2f5859b19f93b76016802919313b6e2e5846906a13b6675880511daf1f6c03a828d8f861c6a145c28b05960a3276ac053031e042a02bc1b900ad3b4e23d835c9da30034004812e9d9f06e40f381d91d1201d202bc5c500ae076a131c32506ad097e13182c304bd3b362858ecb8a6a15723d4c0670f513b26071851708a53b1e23c83569d8b0e4c761c5ad0bd93b0617482e305ca29ea09bc4dd09ae0c3436a4133826e00540994ebf853a3ae275ec1bb007a072a75dc2a1052a0a744894eb9921e0a8c55a4eb7817a03ca335c6511375199628584bb0ab9188e335857b0cc9188631185790c413ad640387598fce1d62759c55d0a6e1bd42b1475b8efa1d6a758c5c30bd5074e2dd81d29d5f19242db86629bb71a5c3148dda9d5b0c241424eab8b660f6c3114ea98ee61f72753c0bd01f11bde34d86990ded1a3e32486668d171a2c2c1868e8acb0c8c285850d0695158e2b284d70ac53a9613788130ecb1fe43b24ea38bb21b343444ea18d121a1c141848c9d3f09f4246418982e2062274ec5390ab93a6e36686fa9d33020c1d74e9784d2076a74ac0170b253a4e191834700160eba748c32100b60d423a1c7430fd71f7c3f54e8f843e0b7a746c1bd0bba164a745c1db1d1337943894475818611d4213474180e61d04743c7fd0e293a166f287d49d071e243fd87129d0320143d3c7f90f4d19362c9869d0c9a13ca73fc3950bd939f62e885ee9cf712ec37e4e79880e23ba352c2e90d4939de18f83349ceb1fec3c44e7384d228e20e2c1b703891a9634a86a4970b051c0a08b849ce31a5417786a48c971a743254e6f863e166c1ba83348c97192c2794e6d8b360de42f54767854a1d1c3fd87669cd7197435d4e69874e13e41e14e678a7e0c4c36b4deb861637aa732c51306720f7a265c69b0a761a0c36a43c985e61854354419982e606621e2c3c509960f22731c4f70942152a730c5050c1e376a72fce5f16121b745834e5f8dca1bac5a546bd8a321af207ec6990d761af432485b10b2503de07b800d01f9397602183448e0b001c38287028bff17fc1d74e5b80ca0c9424485df06bd396618886d89caf16b41a14e558b3a0712729c1bd1ca538ae1928e2a9ca709e40f14e5188f20d72727c2831c65393633d85690bd5392e13e868c9c93087c1434e478086113407c47699c6a1da2722c7fb0fa9390e05e81348db31a6c36c476b8fbe1daa718c3251c61390619181bb008a009271fc3891c590f662d983d9069538f63fe872496ff2e045bf84f29c7738d43eb4e398b7601141a34e378f861e1271ac7fd0e8138ce324868c9c6311ec1c583589c5f0e34716c5d51c4938ae23d838b06b924b6218892c817f02fc16f408582ee0212714c20d040e0b7a3d9c7df0f65389e19283589c4b0c941ad4e1f864a387a711c01b027138862fd862c9c3f178c1ad4e1d8bc2078a208c4110ab9386e07680dd0049039e06c80e70049061e28b81869c33144c2284e17864a0d7a70ac3250bc60d7a3cfc80f0f3d1d8628683de8e231c443b04e138a1e0be4708c6990d79383e3fe87808f53178c0f147a3901e1ea2386c70d0f451d5640187549c1b375c3e347ad8f9a1eb2385c70b0f5538260b88e088f631e043fe87b09c1314747044e0b8f021ff43eb4e0985f60622320c7e10c81381e3af87f9100938162e985ec8bef15dc34445f58bea15dc2fb480d8b06162431648018aee15e431647099002184438487e30c891f86406880f0fc137de1788611100e19043f2c70d0fc90bc61788df69c071ccc3ff4e018d2e14bc31486c49bff0a3c0e0c2d3043506fe0df81c105bd37be17f8dee8e5f200c3974dfd9bea0c72549c2e905ca2a4a3aec8030eb937ee193832909e537e620e846e9bb337643224df78a1218443544df59bae1dda6f9c2f701c2374a6f8c189030a0bdc07c4def843a09ba6f6c0e902c937ae0b98119033137a62d585ec9bcf16dc1a44de58ff61d1a3e8c819063a1dee388877a8e031c043e885749bc72b641498aba9bc30c4437a4ddf817a00920cdc1730335377620f84529bb719043548dd98fc6375e40188008e6f203c39b4dd5902e1ce63e687388e67203c406470f8e1e1cca0c3c17101c6061a6e9c171030d) (q (ReplayFast.packedGroup 6 0x1e161368f4a8c133d3c30443358bea0e5467e8f270372343c2e58051064216a413281dd0e921ff43c083350762187a2bac7fd0fa615d233fc5cb06423b6c234878f0cfe1f0c3fa46099e4e06e468785cb00a201c47a8871a8b9b1ab473d8660854f16a478a40b98ff61fba035c06b0baa1824682817f19fa00bc1538d0f0172338402781e719e217342f785ab1a1a191c21784930f0a1e043e187fd0fda1c5432a8071044a04ec15745cd9a1e17340dc8d0504ca17bc2d58d0d1eaa124a05cc06b0c120a9c687817f19fa34142ea83251a1206f40f18f4304ca0c246788e5304e2333423080b8854f05fc67e802f1a0a3b0c670804f03ce33c415387810ffa1c540a780709d8717540de8f4d03c505fe2ea83891d8502e60a2804d17822ef418f802f00e21c5438987fd0ff61e043938493066a0cdc0868d0d077e10a421880b9193232e401d824f004a03ec040817f05bd3d0e0a9820f194a012c7a185ee9e9b341413d828319e233340a9804d0ce63d0e2d685ab19fa3434797c02f09263a1c03846738baa17ba304cf2f00d734040288d091e8233c47a18ce10c12160c2bb85d10ba6342c2fc8673027601ac7a78f4d029e34127a7c13b05613d3668485cf037209947a68f510f1d3d362e885d30b0216142c185cf06420d4422d8f2119fa342c6878edb199a09947a686311a213d362fa85cf03720c847aa8e9997822ef45df83350976153c2aa83b1077e11d42798e9919313c861ca85f48ce7343c2e781b900a20c843398d051e221e2c3c487fd0ff61f4c389857500e2191c017802b1a1a33f465c8f19889a093c33346739a1e173c0dc805106423c9c03887150e3a1c6c3fe87730f861f4c3c8874d0aea0d4433981dc8c131824682814f00a23d347a18ce10b9e3d3c0288f1906421c743b987911e8e3c841a84f4f829e09940288003199a09f47a6cd0f1e221e243fd87131e3301c40178f1919f9000e028832108be0d443c4878d0ff61f7c3898729000518267a6813b05623d347938f4319c2173c0dc805104ca3d3c2f785ad0b5633f43048f558f0a3d463e1874d03b918266878d0d0c8e099467085cf03720c8419a86090aea1f4c3fe8f508c1318246844f53828e32e27a8c74903b93d3e13e814119993d367938f4319c2173c028832100e21c7438d87730f861e443a6835108b63d147a3868d1a1e3b6c7a5cccd1e9305641584f478af617ba7a2c1b904ca07727a1c051064206f42eb8e5303c63334132827b1a1e3b6c23487890f1a1fec3ef87130e523d0c6828145000701c4001810c9e870144793814100e13d0668081e71ddb3cb4670427f9a0e09fc79d8eec9e7f15246884f3d8bf6342a74bc1b9009e01e62e68e9680ef17ec30f400180ee000403c4f3b8baa19e279cc27b03c53cc618f802f066d3bb66838eed1e623382799c1551c853cc668080511e623c9c77b8d049e63173c0dc80511e4b3bcc0394eed9a0e09fc445c5d70cf316a42f7444b86463c921e7ceed0c350ed632486ad0cc10a063468283199909fe6838d09076a3cbc682827f19c2013c1408cf1079e1c543fe87810cf238b41c48cfd063e00bc19b8335092610c41538429077e343465c8d0f1932093c136803b199a055475342a7863e0a9a1e7c5d5064a2f045de807700e605140a58027005e3b746668cb919fa0e242d68349068e0d7420f844b079e121c2794679809e06e438a871b0ffa1f0c3c0874d03b615c42e68d0f1c5a0e2467e82a7805e0cdc24984311e6634341278cb8850319e47978d05009e054c03b87150ffa1e0438d87c30e9a1db41538ccd111609a468784890501222e0a9804f0372076c44582a515b2173411283891a1e3ccc67e42a79e5e3414027815300ee1c543fe87810e361f0c38987fb0e4e1db438e87730f6a099c15346799e5e3414027815300ee1c543fe87810e361f0c3a6876d03721754132867903b60a9466685710b9a08946878f391e663cc213fcf2f1a0a17540de827f19e2394c66681e3009a0514132827b00ee343c38e871308c21dcc3fd87b50e4e043c25581a7148d09fe68481bd04fe1ea233ec1f905bd0a062ea832506ba1a341c4864919fa3cdc686427f9e5e34140de85d5064a099433c8ccd04fe0a0433e8cfd06b70e241ad467d82a600bc33e80791d0f3a1c3c04f39864a0d7479ac121125d19f60a98bc1177a0c7c0178337066a10c403c8429077e32e438d8c99017a1f0c01d876d004a0a94040822505be05fc07d467984ca3cbc6828153009a01dc38a871d0e361c4c3fe87730f861fec3c087b50eda1c9c153c2a7054a089479a456f8cfa15bc33c4f37805e124a79ac04d1a0a054c1488f3519fa0c7c7998d0f08c212ac0d3810e9e6b03fc1c48163125d3cce0178337092610a468685ab0d1d3cc61c48cfc9e5f1754192838f06b53c6e0c78ca4876b34246838d01076a3c6a5dfc4c5099210a41ca8bbe9e5b0844795c20f1a160fdc6524f2580863c9278fc5d70bdd2eee0dc85cf03b5119e2eb8e52876b014479380730e3a1dcc3c883211e3e33841da8d0f1db6333423385d71ca633c40288f2700e61c6c3e1876d029a2eea789c429088e2efe19b8cfc977709941538a5311e2130408c8a6b034e276a233cf1f1e5633821dacf1f19c20ed42e384658422342a1dac0511e4e01cc38d87c30eda1c743b98f1f19c2) (ReplayFast.packedGroup 6 0x1eea754c04f009a33846668e9b84f21ea274cc08309e53a2e0308e169d1316647584e7b8c9216dc78c4e4b8bc23ce2683ccb90056051c03a4c999c163ac25dfc5c11dbd241e754871c890b3a1c03a413f817604fc086447f890a11fa001cd070ce6000a3e9c3611c4918260328608887b10f4279476f864a0194244835c8ecf11341a4472183ce09a43b380788e071fec390467386c217d22b9c445098d112e2d6844a8a931d1c3fd871300dd001600281088897111c22542a7901e1dbc15f406b8e521f7c38c40039a0e01ac0018065199a17540d88d050fa617ba0d8c38f0be903460f38e8a8143052c21984a88007341c03581b11a020a9c00180a100ba051c65c80d1056109de2c085ee81a309dc1398ca517822ef4159824705be0fdc1058d0a8143000c02e8ca5054e028467081b1009200640688d051a0239ec15840d19a023c9c0388f270b9e0c845e087150e3a1ff43b987810f220fdc1a88d0b08b617442f785f50b2a15ec2bc85ad0b5220045df8cfd1a1214dc10a8e991c961b52001cccd028202846668ce101a234042e78d05000609b42b98d0e81a33c9c0508069199a0a9c6808ce10b9e0c840248009002a2ef403887150e3a1ff43b987810e4a1e4476d83511a1e116c0688cb90e0603d42628511015e37c219ac6490d0d0a9e09d8d01014233842e781b106420124153805d02b2047c08e8155194a341465c802b00e21c743b987910f6a3c441fb83511a1e342c761868b1a1a1b342198d110a9212b2153cd01014233840d88049199a01a415383348ae7174c33943359a02173c1908d0508be0d443c487fb0e2604ec03880af1db90a9e09d8f2700e2056c65c8ccd02760c8438a871d0ffa1dcc39287911db6343c068c5d301763c9c0578c9902f603442f785ad0b560a9c67e40a183620124031805f0142018c66685731a0a06c468082b104ca09ec19a8d0e8ae7018c666814103623c9c0318ccd1a02012419080710e3a1dcc3c88edb1a1e09ec15840a1994a33342eb8d010ce604ec2eb8f2702b632e405d80710142116c2348d0f04f63d1c34641b199e2340477a81b10ae633840f38d011a0a012477b45739a023bd40d885d70ce506c667880490362018c6708f27029a173c76741b19e4e33c40248ccd0ae606c4670457382863a220d8ccf1199a050c79383210092002400a805f194a063c03887150e3a1c5c2b987fd0ee61fc43c087910e7a1c0c76d83f701ea343c6858179036206cc18d85411d363442381c6b51e2515ce65c80bb00be32942eb8cf10642012400b80190e2a1c743fe87730f021c943c88edb1a1e241c1ca8cfd0142116c7908429066e034c11785950b423434684864907ee3cf42c940a18e261fec393871d0ee61e4438a87fd0e060c841a8810b0ae6028400349078bae37a44834ef59a02012477f806319c233c40f385cf037204ec77a4eff9a0201246788ccd1dfe3384778c05f194a08447784f2199723c8468685a3086a0cda790c5ab0c92199c330868d043e0be412c4e8983ce01d47448efc8fa716b42d58cfd0fa6343277fc1e70b9e3a2a77ec26717751ebe3c487fb0f5e12a222cc1bd0f51115622a84d908b1241e65c8cf11a1a097c11789069ddf16ac73e4ec388b6117468785d31c6539ee2e781b904ca09f40ee8d0f0e9e3bfc7884e5186460d223fac51703091fbe3fd87268fdb099c0ed478587b60d2a2b5c323007e15aa35ac44708921ad467e467f849e1124333423b848e08ec16f4079837201e2339c5ef0bea16b41cd46098baa0c941c78ed28b9b16142c380248adb3bf43c7456b87b60d1a23fc47f09e50a9e21a8d0c84ff0c942e9838f1ca101ae683806b0b2a19cc3f68d0f04fe0a9c67081e719e2013c2ca85671a021fbc33c85830b0a17442fa86091a16079c67887ef0bea343c02785950ad23c9c1ca8cfd0b4634342e68d110d8615ac3c28d0b1a1e3444361867f1e9515ae2d18d0d0ada15a42b38bc1177a099433f8ccd04e609dc0ee87490ffa1e042b582df07ee082465247ef9a1e013c2b485671a12167c2d08d0d19fa3c846828f1108ba1e3c3c487c30ff61fd4389867b1a1e013c132826d1e9e3334038802b1972093c0aa82ae8fdb165478a42a784fe16540de85d703c617cc13282a71a1e1fb46788e53199a1fbc67e85a10cf234223f7c3950712341419a8d008fdb175c7a18d05071e3d02153c5d7037a09fc0f182a704f6342467885a11e8205fc67e46b58b4634321e6c3cd09e50d6e0288f1084ff09fc79d835a8ad716542b586b50cc210a431083b106650d6e2b685671a0201441ad85d70ba633847778f271e490d6e2ca85ee84ff34242d08cfd064609fc2ea835a84ff34242d08cfd0646167c6868595177a340413f85830ba63bbc1ca844508960d2472b86610cce32e401f851905f232640c5817b135109fe0288d090b4233f42cf8d0d0b2a39fc68282810e3a1dcc3c88f111a1e192413f4281829e000213fc56b0ace1c7438d87730f861e443a683511e46116c22f828119c101ae683806b04fd1f4e0a2804d1e5d0cd60a285cb000501ae03585a90ce601ac1538d0f0b52340402885cb0cf216142c085d719c2079c67885f5066a1826682839b1e221e3c3c487c30ff61d343898f45055a0ac409d8071004e00ac76e8cb907b603a41a5433583ce33c468783350c12))) (q (ReplayFast.packedGroup 6 0x12ac7708d0f01a63cfa09fc35f021609f422d81d91e323412069c1450c92000c0158eff027e02ec38a82650ffa3a8c3c087251a160f6467e80d30c5e3422069c5b7076a1ab42148eaf044a034a1ecc31f0b363b921afc27d08b6076468280030bca34041d083210b8601441a8878f0f121f0c3fd87db0e263a2477f8d0d19723ac4736859519fa0c8c021876682173c8c678835f064a07646828153000609f40858617090212242438d0f0b82208467e8ed7079b010c0018bc1177a17ac77c85950b323424686844d06960f641e64617800607646828cf106be33343f68d0f10da177c085832502a61ad477980031042185c67e46b583b234140a98ed6821733c41af81d91a0a054c001827d08b632e477f871d0e361dcc3e187b50fba1fdc3a680a1095634342a0810b0912121c68785c100f217ac77c8ce10ad2342433b82111cb21b8c68886ad0df1042e13e845b03b234146788153000632e477f87130ff61c9c38d87c30e9a33343dd80bb19c2042c1078f1a86bf07646828153000609f422d85e51a020e8419085c300a20d44410878f0f1233f43e187fb0fb61c4c2f58ef900ea1654684856b1db909f60ec8d0500061ad470a827d1a1e17041af8155017a1db40328e9b1e66338413281b9009e076c3a787730fba391a3b6c00304fa343c0ec8d050bca34041d0845d16350d7e13e8d0f1c2a1ad40ec8d0519721db46808e9b19c2013c70a81d91a0a09f46878cb90eda340403283250296000c2e08eff10421c7467e87730fba17ac77c85950b323424686835f06b2160c2c085db1a1618d468886ad0c360ce4330490780060f6c755861f0d5a17ec68886351a151db60288f111d063bfa13ece150d6a0764682827d0eda32e4799804900ca018c6808ef719c11db635a8e1504fa076468280030eda34042ef80651c66394c6868ce10b32171402785eb120e3bfa3b6c14b0056000c0288ed91dfe166479c8d0d0eda338270acccd03b234140a286b5009a3b7c67080010006171438e871b0ee61f0c3ee874d0bd63b842cc8d0f1c2a343276fc1d91a0a1ad400185e51e2634041d0845f14a13856001876d19c2171438e871b0ee61f0c3c8874d00ae099471985df1a02341e1908ef48edb178413d8e328d6b0764682800319e2054c35a83251a0e33842e2804f0eda3b7c68785df1c293b7e02781d91a0a054c03c8ef10e8d38560018d05104233f470a8ed78fb61f0c38d80009c2b21b430b4821805e3b5c736476d9a0e338402780030b8a1ad419281d91a0a33c40a98cb91dfe1c7438d87730f861f743a68e6d00f233f468785df0eda0594410464b8c9613cc06184268fdb11843f64d078d6a1e160338e148edb1c6c3e1876d0e3a1dcc3ee80030bd63be42ca85991a1234343248ee70bf6342c31a8d110d5a1a3478786628c2f010c00185eb1df216542cc8d091a1a19242268ee70696185c33046b583b2341467881531a02014435a8ce11e72000235acf2d1a01076600181d90d6a116c23c847b1a1e333472687850ee61c743958d069c9b0994136845919c1341e0a08ee28fdb09ac0a187850ee63c823c2c5c11c991ad60ec87851d521e140ec80031e5633343f68f051a1e1704683806502b2000c799826504f233840dc81db0e9e1dcc3ee85eb1dbe1ad42634f058fda07647958ccd00ca1e1413e8f4300011fb60ec8f2b199a01943c28159064a000c38e871b0fda1dcc3e18ce10fba1d340dc85c503b6099409a800d0bd63b7c2ca85990b3634347828cfc9e7710d419bc31f066d3cae7a081d900061c7438d87730f861f743a687ed19c2171477080571a1e09942ef8e331a1a3c962cc85ea8fdb1c743b987dd0f0a07641928003037a019c2f1835d0f5209ec3f6478599e23c943c28f23809e012c670820f19491e160ec832500061c7438d87730f861f743a6878500ca3c8c68785c100f23b7c67085e306b93c8e00185df0ede3b7c779c5bf0b8a342c1088ce0977f06e40ed47858e361f0c3a6871d0ee61f740ec8325000633343dd8ce100ce178c3c2835d0fdb2efc68747bb837217143f647858f7607660018d010642170c02881d908b60d443c787890f861fec3ed87131d6216642cd8d0d19fa11143c28f229de31fec389800083b334047788ce11de606e402880030b863c8c79587d50ff61d1c0ec4f2b80063a247588d0d0b3633f42228785807e1e12779cef119c206e47798d009de3340479d8ef1199a018c72985dd1e553bc67788d0f1a023cec02883211db611a43c487fb0e26050403a88ed0056056c65c4ef19a023cf47784f47837207627a1cf331ea53cf679d827d1e913bc66808f3b199a3bc46708f3d1e8305040004f3d83723bce0288ef29de334040de827b0bc23bc40f14f3b9e5a33840288f391e4a33c279cc1b91de7000c2e18ef29e5f1dcc38e80009e4f1b343434f25829a0002791cedd00e51e1619180030b863ac477c85950f0a3422787c2651e1d39363ee87f71c993c660018383037a1ea474d82651e3233343b981451e431c743958ee29e331fdc3ee800304ca09ec68785c11c9904fe0268eff00d604fa723ce6d0bd633f42cc8d0d049e391a74dc1bd1d353c4e0de87a904f6343c2308a689dff00ac0a580748f77177c19287ba9deb117c1a84ec380ca0d62754c04f1d5206f467047bb80ce0d7a3d5c7ab0ff2) (q (ReplayFast.packedGroup 6 0x392e6408c7f1c8e3af411c8e289c8f09140e54df79bee1f5a722c4d7091d37760748ddc9c73045406240538b5e073a002c0530e061fbc00280a29c6713842ae4e319c5e367a715c431066d38761ea8d9e80d716ec0e74031817601ec018832100d6341a6ffcdff1b0d38562258d6a9bff0fb46cf4df79c6a071a6f8c3ed1b0d37be07082f70a36374a1e6c039066e071c21483cc993317140f58f4687cf013c0f58efe87c30f8426d83e686931b341a44333806e0cca221c59b19321fda21ec4430879341e02c8d068f531784727467b8c8e124c33d87a90f05344610f82589a1f07e42c94d0d889a0d2a685c8011cf919e62e886789a130eec737433388620cca3c6cf1108ba1e32682c50f0d6d34062d9861a99fb0b140c44cf18bb6385a670c3130a7e066a666c59b0bd532e628683dc8fef00cc3fb4cb78b460cda652c4471ca12f06160828e977b138c2b048d7831e235a3c6c78d0f6612aa5ddc5d30669241e78083509043138c2ae480f8f66151c255480d82f632da401c44d1bcd1ff61d580848ff70c246ff47f9877a39da2b6c56d0e9d1fde1de8e6e8feb16cc1a347f3811e00921a4c80d06911fc629c819a8fdb144417b81888fcf099434847df8a2206123eec5e306b91f4e2ea835c8c9737ec32547cd8bc23a823e5c04f1d9d1f0e1b98ed88f831a5473047bf82e237c23dec6951bed091e2e282468e43013c3904677864619da3ddc36f1d111ee61908eda8f6f016c77e47b5836e39521e4c69507911ec634c8e6a8f570ffc73446ab8d2a1aaa0e3c1b7038d05f60b4817c86670c7c199477d852637ba0c9c16b032507760dc81dc83af06e40eb435186420d42365c6970d951b1e34b86c68d8b1a5c36242f18d2a0bc2353c6950d4d1aa634a86a88d931a5c364456b86f215aa39ac77d0e691dc63e687708f371f343e547738f9a1e6a38ec7730e391c1e3e187068f1f1f0c3c747998fce1e623a8c7e70ea11d7e3fc875e8dff200c37f42bf90060afa3cac8030f291e2640787888ec7203c3b147a98fbe1fca39ec7f10e791c7e3fe871e800f1fec00344d58f8213523d2c7bd09a91e263db84d48ee31efc26a46ff8f72135215fc771057d001e37f80068e0f1c1c003478182e21fd23b7c5db04c51db62888e9c8ecf12bc766474f80b62eea1adc37106b5074e0dd81d288eb0ca423a45ff864e17fa35ec6990d791d2e1918e5c8e8f0194718472b8646395a394c0631ca51c9e0328e2a818b05d406246d38d361b4a36ac69b0da91b5e34d86d6875f0c9c1d7418382e2060a0c2c1710309062e0b8818a83a306ec0e841cd837607320e7c1bb039d0d16191834486970c8c1a546038d3e180a35dc6990d751ae634c86b88d6f1a6435b435d864a0d72213c329084d072e0dd81ca832f05cc0cb419582e6065235fc6990d7d0d1e191834686870c8c1a140a180c60282392c5df0edd119e031846689970c34265471b8d36399a35ac3231c7119de1ea83468c2f0444012427d844a3ada0edc37904f904262e281b90212076a121c24305bd12b624987b109590f661bc83d88adf177c7124359864a116c1ac456b806e0f622a4c5db1c490d7e2e1835f1c8a3ac2232c5b30ad50f3611280f8876b1dcc3a741e983d21eea1afc1b906421d1c3c481db06a2099422d813486af17a447843498bb23c9a141c6ef124d09f601b8e6d1c160f62138c4d50f5611ba123c1e900f2042674285ea814306f41418e1c80d71c143c54003800602840f88cf100d601447548d0080d7028400181f119e207ac670827d00ce04fc687806b1a0a3a6c666814508c206f41088d0b041e32943d48265031e043c39587730c521fdc2b7406b800602840f88cf103d6338413e8e9b199a050400180a103d6338413e80670bc607c46788bbd1782078c035824702b60aca035c003014207ac670827d00ce178c65c87d3000602840f88cf103d6338413e8e9b199a06f41078ca50f52099405d802b031e0424035807083c706f40f182711c5109f66808003014207ac77641d98f121fec3898070827f06f472540a1800602841b0837d06e60e0c67e8d011a0a0c8c09f8049009e01346708ccd0bc63b4a09fc00301420df467e8323070634141b98d0106c204fc2238043069215dc2d985b71a1234341ab845b08f211ec6878ccd0b823934323867b0fe61f7c3a5805719c218bc232413f800602841be8cfd070634141b98d0106c204fc23d83231d8504fe65c802b000602841c18d0506e634041b08ccd017604f409f845b08f2343c726810d0e521f7c3a580571dd6338209fc00301420e0c68283731a020df467e8361027e343c0ec806719c2152477041d9800602841b98d0106c20df467e832306b104fe191810b8bbe3b1a069c8030f49028609f8ce1009e000c09f8ce10b8a0d7c192827d03b234140508cb901a633342408487021633f41e687db0f861c6c140410b8006053c41040d3814232e40ec8d05021604fc67080030b8a05144108cfd01a617ac77c85950b32342468689071dba01d438d87c30e9a3b8473d8d0e81a7076468281451dad02860ec8d0504fa0d7c09f8ce10006171422d814b1dfe1c743b987b50fba1fdc25585eb0a8215a40508ccd0912343c33b86c10dc61bec68840a183b2341413e813f19c2000c0a58eff0e3a1dcc22d87b50142343438d87c30e9a) (ReplayFast.packedGroup 6 0x3b6e0258ed58e26379464c4e53836236f41e58d370b8a07ac0158cb30096394c039828d0fb633346b585eb0b2a16742cc8d1b1b9a01147504e698b7639a2729c02b009600041b0838106e6367c6c385db0e4e098c66d845b017604f403787130fde3b520d8cedb1ca6361c1e58d371db2346c0f280010ba200ac659804b1cba06c40394edb879634dc76c8d1b03ca00ac659804b036219cc03a41b18ce61c4c6f287151c1e0f2c69b8ed91a360794659804b03623a4e6c383d18b9e3d1a0d8c3d1036236ca1e8c02b07a216542d68e929db30004769c5af1cf93a4e7158d6a9cf7010475743cd8b4e0f32718c02f0852112471883369be30e246f84005831e001272bce0f00520734727c5950b7616e472b8d6a9c9b01042dc8e4b84ae07426f4c03f068932961c38ca4890f121c70b4dc98b7601141a54083810617fa1e8ce7d00010f2e108800086b300bc03a41e38b1215e4333400186b20f4466d83cb1b92393c6de81e30fb60a3400081e31bd232841e58e9286b337240f183cb1c9e36f41ac8d1b0b3a16fc2f54e479da611de014804b00e50d667278dbd06b235ac2cd83cb08ee078c6e485bf1da50d666e48e4f1b7a18dc6cf83591b6611dc14687db079616fc0f185bb008a0e4472884451e4a37321acc3591a6e013c23b87131bca393c70fcc991b790d6623b83d119b6393c6de8dc9190231fc03186371b3e3b6c6b580451c8e35040a98e1f06b2393270fce4f1b7a372431b8e7a88ef0f4466d83cb1b92393c6de81e31c3e000602780511a6e00046c384770bc61c9c7254e1f879637a4650802903c601ca1e8c3cb1bd2328401481e3009a3b646e48e4f1b7a0f4423bc6371b3d0f463898e751bca0f4468d804d079637247278dbd0b7e387c6d98d07028a361c23b83599db635ac1c283589db70a343ed8dc91c9e36f42df81e31cd90d6638c87b30b7601141ac8e509d4309340e8435988520f2c1ac84a89cd301147284e1f8e26379402683cb1bd232840f18dc9016632cc1fb8ea11b0e34dc23b838b1c3d0f466e48e4f1b7a18dc6cf83d11cd13b660a080749daf0134749c029087f1f6c146807287a3393c6de859d009a0f2c6f48ca1005237242df81e307a236cc0a28ed687a30e2c02683cb1bd2328401481e300e61c4c6f28477079637a465081e31b9238942f18ea11a6d0f2e7278dbd1d26336c1e58d1b0b3a10fa1e5ce9319b601346f48ca106c2393c6de83811b3e0dcc6c383831b660df46b5802903c6320463f85bb0d6a01141e583d11ca211c42238ccb027a01bc71387131bca11da749ce4f1b7a0e046cf83731b0e0e0c3a38db2887f37a4650802903c6013421f814100dd10fe7278dbd06fa35ac1c18db306e6361c1c08d9f06c237a4650802903c6320463f87150e2638d46f281c708ee3b6421f8471079638942bb85811d2510fe1e8843f06861d2c2db8ccb0462373223bce4f1b7a019c23b4ed99c9e36f41b98d8706c2389a23bcc991a6d11c623b847109e53b5e03a8ed3851a3c22767c15300013b360a68d409d8b16b41c98ec49d8f010c4014ec5807e19da761c3371cee13fc20e83c70f4b1e643d24e3f9c7e35aa70ac37f06ee38546d94eb78ff235aa757c5af1d57092c0e84e85845a3a12754c0651c593a8e2d38e769d43172401483329d0b16940e34e4f9c9e17d2735c14f00e9393e7278d1b1d420d846f48ca1005239ac0f18dc900e61c5470787f91d0a35aa3fcc5a70ff1393e6e48e9d0baa361c1f58e4f1b3d3a866cf838d1b0e393e7278dc89d3b16bc2f74e8587120fac6c34e7b8166367a737c5d50be11da63b482a49cd7013c0258d37041e32ca6f4c0b51bd1392e0a78db29bd3367c6e483ef015e32ca199cf1d00e5078e6e48e4b004e078c6de86730666328401f803d007635ac68d8ccb03ca07b42d38d371a82175c10784671966336c025814100e20fdc38a8d871c1e0cdc71584351b6637341c78de88be716bc2f94e3186f636ca199c1e31b7a009c0048e311a6e079468d8045008235ac66583331b0e39ac1f58d9e9cd738c469b83331cd3393c6c34e61872e17d2199ce53009e0ccc0384e558baa0e3c2f94e53827a052c66d86091b650cce38a8e0f1c5e38b46cf838f077a0ccc6d94e31841e32cc1fb8e311b0d078e013800903de346c02280411ad6332c0f18e531b0d078e2cd837d03de346c0f88d4103d634dc6408c7f1caa3a6c2f18cb319b6078c025813d048a01c40e687150b72383c72bcf3b1b99392e6e48c8118fe392c6508e571cd2346c3398dbd03d607c41b98d371a8239846c34e6986c207bc0f28dbd1a6e175c72e8d8700ce38b272ec36d06d2367c7628d6a9caf395c72e8dbd00a6346c0f281ed1a6e3504233814119b5399e0a1813d1a82092c6654e5d990231fc0f581f103de34dc6a08d1b1c8e019c02f8e4c9c8f391c0f18577039d395e6408c7f1ca6361c72b8cb31cba36f40f581f103de34dc6a08d1b1cc3019c2f18e4703c539760298d1b03ca34dc0338e3187de38c272bc0291caa36f41078d3703ca013c0f38d1b00e235042d7871503a2383c1268dcd0baa17cc0bf838f1ad6124c6d94e5583d6083c69b4e5387d6367c727c3f7016632ca725ce4b1a36079469b820f1966372405a83ef1b3d39366c383f71965392e7278d411c9634dc0f58e4c9c9f07c4726c0531b79)))) (q (q (ReplayFast.packedGroup 6 0x34602e8dde8107053403a4057851a1f6c79240018362043c00082191a6e013c02b8d1b005a020c03987131bca387c000810f02f202bc6508083043234dc02781b100ae346c01680730e2a383c068838d07123adc6cf41799b0e000408782191a6e173c04180571a3600b402781b1066503de29b86d48107043c000836101a2361c1b980831b7903460308548810700042e88e5c80af00041ea805706c215246c383731b7a17442f9405787aa000408782191a6e013c0d881791b0e176c2a48e170502332c7268dcd07b236f42cc844b070e0e2c23d84b9096235ac6cf8cdb005e020c3bf87871bca1c7402b81e900ea09946a08e67055d020e017847b19b61714000804f190231fc3fb8e7719420ec404180d108e235040c0824b01ed112e1408ccb1c9a3734000810f043234dc02781791b0e0f542a483d91b7a16642e28041036236cc2f587d70fb6383c1468f371ad616ec0e8824b1d9e35021ecc04103620e241c78eaf1ad636cc6a0802f02a61214249428187aa05e46c380010bb6385c2a482811ad60f6474e8dbc87b3000408782191a6e013c0d883cb1b660e2c23d84b9096a367c66d813d1cf10f2e0158eff1d0e0f62140c3d502f2361c00085db021e385c22d8549043234dc02781b1070a0e1c6cf8db302963bfc407871882f30004140817886bf10d465b428183620d7c140844b19960104726824b1b9a07442cc83ca88970a041af8001021e086469b804f036200ac03a8715089609346e685990f85112e0158e0f1c9e074401e8e5719410a061af8001021e086469b85cf1a820a042258ccb00561f2a225c3d50362043c72680bd1b9a16643e1802f005235ac650807f1c810d7e766835f0496112a1afc13b0282336c1af844b828e332a1afc3d50002043c10c8d37009e06c402080bd03a216541af43d5821e017466d8141021e01740308d871db236f41b982810002086469b85cf009e06c41ea824b199600ac78e807487ab043c0308d871db236f400481b103a216541e5c5bb1ad600bc3e142818002043c10c8d370b9e336c02780d11a8106c60878001043234dc0f28d1b000207ac0bcced31b79043e1e58d370362043c0f284a90082346a087c2811ad600bc0d883cb1a6e32cc025800107aa01cc38a8e0f021e05e40ad8db30926373423b844b1dde36f2225c28d0fb617142f5417987aa32cc02582811ad600bc039828d0fb605e42258ccd1b79112e1e58d371966012c1ea82811ad600bc03987131bca05e45df8265021e1c5471a81b11cf6346c15785a7044a071a0bcc10f07aa32cc02582811ad600bc03987151c6a06c41e58d370ace17146de8e7b1a36071c11282af050235ac01783d51966012c03983cb1a6e1c4c6f28178821f0f54659804b050235ac01780730e2637941e58d37021e05e613281d6821f372408781791006066c40181b1017a0f54659804b050235ac01780730e2637941e58d370a7a04d40328e9282f306c40878d410276055c6d98df107aa32cc02582811ad600bc03987170e7a1c5470784931b9a11dc0d880bd1c62112c0bc83cb1a6e0a343ed88d71b7a1c643d987131bca173c6c38e5300ca367c2a381b30956063422d81389be30f2c69b82811ad60f54659804b005e0cca46bc5c51cd9043e6a083d51966012c1408d6b005e01cc38987ef1bca0f2c69b8cdb0f6e099c06881e91b0e16f46de810f1a820f2c69b8cdb04ce050c6e48cb3032a235a087c13b031e058c087838f08b6098a6e4c215000118262c4866682f306c40bc860901f5200e0d880bd07aa32cc02582811ad600bc03987131cea0f2c69b812f0266019422d8d870b9e0d42225c47707aa32cc02582811ad600bc03987151c6a06c4112844a8c130a046b5802f07aa32cc02580730e2a383c73b8e350362010401d8d1b1942022c0e24477850235ac0d885a71c9a346a225c1c704ae346a1eac2811ad60df46de83771b3e0dec7308db2850306c41e58d371966012c0218477194212a41408db30896111c6de83d51a3600b476d807306c20e0470e874a854f0a9c3a9820287ab06c402184a9050236cc2238477194232cc2dd8dc9194a0f546ff44a983620f2c69b81e503ce07ac68d8d411d5e36f2140c477194206c42548dbd1d8a367c70a828089530e0c140c281051a1f6c2548dbd070637c2254c7190f6611dc65081b1008632cc00085d10b5a3b146cf8e1507da361c1c48e51085238b4131806508b6336c0a284a888ef06c402183cb1a6e32cc3048dbd03d6171423b88031b9a166471f8db30706391a71fc6091b7a06c40218477100637342cc83cb1a6e17140f58cb300f6012c2238e51068a16ec1d88d1b1c7e1d247a34e3f80521c7c71a808d1d0a071c0bc8d41044a056c07b4477879634dc3048dbd196607ac1b08477051a1f6c6f8c3cb1a6e17140f581b1008617ac2ca859d0b32346c7258dcc8c1332cc30483931be118262d680010be317442f841b1879634dc659804b199600ac0d88d4103ce052403787151dba383c66d8ee30ace173c2e28d871b7a01943048db31c7e00ac1bd8e2a9dc732cc02583cb1a6e332c01581b11a82079c0a48f1d00dd3b7e01e81ce9be337c46cf4edd8e26379413381d69ca70f2c69b81e71966012c7a381d70b9e099c6c38cdb071a3aa20d8cccb036236f41e58d371ca636cc1c183e71966) (q (ReplayFast.packedGroup 6 0x175c27384ed00ce04fc7128e17071e123a2b8c36d07020ddc6178c6502fe30520ebc09f010e0fec05b41039cfa31da003c1b90e0637947a381d7014615c408180069e3317347124c3397be07ac6324bc7833e25925bfcc4103d62f525bac50905ea1aa2425cb7507de0fb46194823904606744254b77978e07bc6344b7589e2139c26f84ed16ee2dfc1f58b749e270a3c1584f0382ea05c47814f119c163c92787c57d0afe0092784c42f115530162c5857d0826187a5aec36b06ea3012448c1a1112110e6065843886c70d8c608482b905620fc0ce885496b705d40bb8b5b1c822d7277cc3911df12d76014802f16b93c1654289710342278a5adc02d00522d6a780c36106d215246154eff8022164a77ec5d10c593bd62d98ef49df311141a14ef587a601da779c05106a13b4e12b80fa9da305d40b9847b02613b3e2e085ea80af015c0394ecd8b660e441e983469d8b01440f6815300e917360ba81770b99060622e81809d8305cc18b4e8784f23b42740c47905111ec628a82f90f611ebe22e87af1e21399e12681cc8253382401d8a92824b049409480249c630c8c19383dc9c0f13e42f94df18cb2196c2c9412b861614f409581989bc714842928b029bab0e8c1cd85d51c2d346e1858119032932ce29e811b032d0ad629e811b0331081618581270329080610282b50401329e2598736990314942938a0a8d5735541b48d72862f283457181a3062e24ba21cc5010ca21aac740843896470bec35d4439883a126c21c4b15860e375218bca0d062e3202588c51d1c612a4e28e8df0952334540f58ce6846f381c11b49738a3a3b02242c0e30f010f2617b8e66863713e43fb83c8862f0c5c5714319883a1e2218bca0d196612145918a0d090a0c6418b8511060214dc772855d097a2c845498ecc862f144475a8ee306360c5c59185371dca157424b84bd15762a4458d8b21162a1844280841d0ca21aa440288070f4e1d6421c80c704563b3c0c24319890a2c8c20a8a0d060225cc18c86f116222a4c7694b119dc60c64378855902ca038c20a8a930db614c40b58b11074e02d40f482c30582378c6538a91162a2c6c590861309fe107434a8d1b0d51333e012858d075d329e3418e868f8310bc58a43198a6e10541fd83010a22157c25e8319194e0c5c58880b50a6e38240f482c10dae18943e08b20994f0c0425e8319016a02cc3ef8ca702ae063c667431986360c645488ec516423b9e05a8e088e6f038c22846e18c22380a242c6c10a222a442428b1b0a6a12dc7798ee6890b28344b98485162a038c25e8164890b2a447718abb0a660c0420e84850cda19d456c8ef51622105404c8e0903d22c8416182c10dc2140435382890ffe03fc39b8193013e02da77aca911dc62aec299816b1de93bde1d387889deb13fc34b8ef316420e9c3708d1b0d4d12167718abb090a3bcc59044858dc2140424286a69de7382404c8eef16213bc63098e029ddf184c776c4011c053b9e37a855e92e728344b98cb31dc714446f94ec181c237c24b9ca0d12e63b02589c0991c1125ce5898ee50a1e2b8c14889731be2056c2b186db16460c041488a9113570b9476e4973833e25cc4c189ab05d63b8a772c50f0a6e1bc42b04ee386021b9476ec31d0eea3b663998db29be30bec6e94b1395c62c4c1fd86db082a1bc45488b111646184c6f84b1387f6143c6598a9105f638246e98b1302b6380c6658b228d7b0bec70483d70d793b3e0438099040a18545884ec1941a32cc5718ec1060214441488ecf1d661054769cb2115221bac308831d0eee375c354850516213b3e7608291097a2c841808ecd95223b163758611063a1ddc6eb86a90a022c5275bc09903093ad629a84b70ab93abe29a855e9d3b070c1194e938e4a1f741434dcd9b9a2012743c12105113a0e18385330d9139e629b855e9ccf03840c14e5d8b6a073a304c5b10c12187a72bc6a91ca71ffc3998d6a9c9f14143544dd59baa064a589c6050c22184c708809916253876175821d052a070c1198e1d0409392e2da81cc88e3142c23843c7878e13442a54e3f8b7216d435f4e3185f63842716c5050791387e17d81869c3b1d7c3ab4e158ca21da2701c6e51be137fe2d880769be30c0c314852f0c81377e22484c69b9b1e9c21c4dc983be3ab26dec3030d8d36ce2978ca09b3f10541c346a785de1944353446f889611ba6c3c4150a1a15726b5c531060e32826a6c29d0639350610f825c9a6f16cc7284d1b8ee2202266dc31d1bea1aa2666c3a70781332e29b86f10abd1da617787690d4d32de2db83468aeb15d43c54cb399662b8a210c421018932ce0cf89a8994318a43644c81963a069c57148d7883e1232407c535096e157a401c82107c51fde404879b0a95190632086c88fe314e46f547b39d6a07fa255c30f09551eb62ef82628ed3381c11a4719900e1e642f9c3a7078d17c60778dd28acf0d3c6a643c581160f1221dc43b09e512a633a86c688e314d425443c5865a151c23883c48a8f0bac27f808b019a05f2255c0ad0fe112a6257855e890b380c3634477900217c2238c7990e61112e3d6881687b31dcc40443d58b7207321c3c3af09e50cce2248622855f01040e54281882e17d20f4c511031106c60328e268303013c1b885cf00ea3a0c1a841799d0a08b43b4410f807603ec0b8818109e5) (ReplayFast.packedGroup 6 0x12c73580c9172a00c45e2807d188a001c1c68c6503de00a460a85a700720d8416e84f102ea139c2768715051a383c71a87db066e39dc0e387b51d9e10a41128c7f021e2d8c04580b316fa05c40b98e5b1752063c4ae404b80fa31140258088819300c45e2807d188a001c1c68c6503de0e2c6298029182a169c01c8361029638ac7978786806300a460a800706c201f46228031004e01045ca80c9185e0e2c1c68c5318ca052c2b587870e3a0f9c0388bdf00963c72064c03100822e5401e8b63004e00a460a800706c201f46228b5502ce0b1c26f80510192314c1cb8c650b36170c081835f066e39dc63d842909fe10b41db85b9020a1c543898e3d1cea3bcc294845b0f121f14079813101761ee463f86490cce1984112824d1c22033c5fb86db0ab2022c0f8854b145104c60188029182a001c03e8c450192314c1cb8c650b360d842e181050e2639d4779845b051a1f6c004817502e62ea4098815917ee04ce0f885ea81e700c40208b95001205d40b980f2820b001c03e8c450192314c1cb8c65006201440208b95004e0d840b9807300e230cc0f8813b027a2fdc7438ba88207001c03e8c450192314c1cb8c650b8600c40288041172a009c004836102ea05cc3bf87871cea1c74779845b00e203ce09d813d02622ea2064c03100a201045ca8027000e0d840a58071000e0d340148497073e16bc07987128063040c726800706c200c4632807d188a0e5c629838d185e01445ca814b0052305421885af0f5e0322081c07d188a001c0188c65071a30bc0148c15072e314c2d7836118f63cdc3bf80f39cea0d6c064cf1518fd00c60148c150b3617940dd800706c201f4622817502e205dc0178031185e0c941c580c9004a314c619804900ca0f2c5d48b95028a01d438a8e0f066e3cdc2148ed318f500c62f280311866084463b83f71e3902c62dc8ea08063170c0148c150b36001c1b080311c8e01f4622808981662df2018c07d188a2d8c01880b116f900c60148c15000e0d8403e8b5502ce014401780730e2a1c4c1fa83f31c1e39d47618ef2805301f46228029016a2d8a014c07d188a001c1c28c2f00a20e4c63285c30722314c1b0817509ce137c276817701122f1472080450b7603cc5ca8029186607c402f806317ee2df45d4848d1d42117c0188c7b08a610cc453402980fa3114003839118a603cc5ca814b01122f142dd804502ee05d47208029070a30bc028839318ca170c1b0817300ea1c4c1468de51cea1f6c7798d070f76116c5d48c7b00c62f7c3a782651d42059409940f381122f14022807d188a001c0148385185e01441c88c53072631941b0817502e203cc0818075051a1f6c3dd8c7b089a3b4a081c5bb008a01f46228007072631940f8810303a103ce022807d188a001c1c88c5302ea05c409d815301e6040e1258bf6811300a40448b95008601f46228007005202245ca839318ca07bc2ce8385185e0e44629836102e2040c63d87bb0fae3b5c3e18e35175204ec13e81c6820702245ca807d188a001c1c98c6503de16741c28c2f02ea05c422680f502761f0a044c07d188a001c1c98c6503de16741c28c2f0722314c0a587c2800f01f462281031d82001c5be80610111001e760810300fa31140038ba900ca0226617837306e20222003c105182a040c004807d188a001c0168029178a2d8c2dd8676800f06cc07f8103013e01a40828c15000e05fc619400783662f7c081804900fa311405a8b63028201ec03780070e2506ce7608105182a040c0338c2f06e60dc46328c530b5a175c73f410582e60c5c03e8c4506fa0dec044c08918c9040e0828b630206319403e8c4502ea05dc0b980b316fa2d6c18b807b00960dcc1be8383185e30546298e41178a16740f78f1900862e540a3817b00de1c5438f8e35011a071c1d8823118f606462db8ef8820b01f405a8c44820701f46228e2f185e05cc18b837101133984629407d81122d8c03e803f06460f8c5be8103178a00b40258105071e03245ef857100e63b6c0bf8c64820b0f8c0eb40c982ea05dc0de8067004901f61f18b7d020a040c5e28c150b4e00e418f83fb09be13c41ee83e316fa06dc0448b6316aa059c0b8817706ee012c1c78073038a1c5438b8e0f1c6a1cf404e8ea3066e071c01d83b907660bac5ca842d044e032c06680c90e0a01f4153820303221d4c0d985430f110e3e0818bc503ca07bc0f68bdf18ca0e3c5fb41c58b4e00e43a081c487c702240578b62820702245b183fb0205075e5be810587da30ba081c03d09e205c426f8177013a01ac1ee408983ae2df42b88f1b009e07543fc81d716fa02240f38c3317ee16bc0828061185e0fac08141058ff239ec5ca85af005205d40bb8e41182a051c03887151c1e0d7c7338c7a81131fe40dd81d716fa0fec27884df010e0f8c0ba817102ee02247208c15077a21a44b2802500821c0a044c029009e01cc3898e751bca1c540dc84f109be021c1f1817102e6018402e8c2f17520c842e7874f06a2041c08289d512a2022438247f980522f143fc8c65070207bc7908bdf009e3b540394f2183ae3c761078b7c8ff3075c5be87f91e37083c5ef47f9978a1fe460a857103ca013c014817300e61c4c6f2831707120f4461747f98052075c5be83770ff21e1c107871d17be013c0f280728e0705ec5ca438f88ce))) (q (q (ReplayFast.packedGroup 6 0x1a7c33e4bcb883e12c42898339089d2f162c0861c824f049c091802496ff2d6c582471b8a3a05c45888b7f0bf61c6a5e1c6490bee19825dccbb71dbe09625dbc2590b7209723eec25b0b6a1f725dacb9f16092ece2ef8688975317843444ba589d613742284b9f8dca2d225cac53f1bf52e1608e8dc896ff1a641db871b0a7e17644d84b7d8b0a162c3164b798ffe1ccc1e74b779cfa17bc2e986d896e3300c0f88c7496df174c3444b6d847e0b7a5b1cd2b03da33aa5aec49b1bf12d6e3758b4696ab1a0c36c4b2385ce0b944bc4a978c5639624d8cdfb01f924b601f8450914f047c1aa84908c2f045c30b489182221082445c4b3083e3b2242ac47d0989212e535829915b51fe6330825c81b7036c07580248e7b2b6c14d89468d4f144c35342d385a60b1416c873c8fdf035c01247dd84b6097402081ce8f771f943bc47b98c222a5a3dac5050a1226c23d4c22100491d060fb821a8e7b06fc68782de8e6f0c0417f89f68e2f00f402947058af615dc3464703807e0d2a353c33907b908e611c82de87c7145c1f1467f897e1cda254c2f7095119de3078e4e871b0d9c1c6413f86f604fa2f8c327199d110e1b88ec486d70dac22143b98a420ee2113c5991d9d07162d2822681130714044443985de10e22e6c41f194d15c61ff8e068ad700dc71543cf860a0f3a2a1c0391d450f4602d83d089e3140435344d586f63cda1afc03706bd121e2ed84868953145c2f844658a1e332a22fc47d0f5111360218ca482170c94085442d80b21ee2153cdfd1ce101ae2db82a6808b011403543f58a3a2c8a1f3c0670fb9074e02281d287c7374c0c4807f1c350f3e29584a8879b026424243cb85ee061a1dcc4991bf10ede29f83130da90ece1d384ff09a90e4e0cd8316871f146c0c4438d805e166c3e185c30b363ac401787d70faa383c73a833709363bca1c2c02d0b3a1f0a1b1c04f19310b567078e3507990a9e0218d0c84fb17ec13bc5db0c59099e2d883ce844f08c40e341d78ab21bf2084c267021107165ae8c2506ce302a0dbc0191d2906ce0d681a71179059e0d088c28283139c16786f10dad04fe0a5892c8263166c73b410d870a0f4c35a4105807a3972081c0411cb901f60228e5c80631fac32a402989e2137c0988029006216d472e803d008a0f7c03e8105041e04c40188e5d007a02da018c02902ce00c44458140806300a40b3888b020500a601480091cba00c409e806700be0712018c0310052002472e813109e2137c2d48e550cf217d42f783950bae0f7c057884b000607945ea40318052002472e813102e205dc04e8031027a02ee2d4807c8063017c05b4029826205d416782d502ee00a40188e5d007a39040eb807d0c3e160405b820f0176389470b84b908f611e478940bb82e60e745bf80bb06da0c5a05dcc2b03d62f4203ec27700f900c60148131006217d42f783950b0217340eb861e806304c409e820f005200c42c085cd0c3e025c05b4031827a084409884e7041e0b3c09f86d9058e0b5401880b70df61bd435680bb098212d41598e1704c20e740218f02817711941134031827a04c410781bd02ea05dc0188323004a00fc05b4031827a06f4098817502ee00c40128325073a089a018c13d1e5209943948131041e00a416384df004e075c30f86210b121aec33f822706c20e7470b845b036e2e1402680710e261fbc002810d01762db2014c1310aee15e42d985a90b6a16c401881d7036600a20ebc4f109be025c1ef41b3844e0e740d986fb03ae12e470b41d7858e0b3c16a8ed105620acc130803b01e202dc262820f0d060a3a0d9c4b51c2d04c627382cf03ae04c41cb8413082e06cc081813d0282084409f86d904fa15e437d802884fb0b3c27381d702620e5c0d9813d0422040c0a0813f0db206f420b8413072202d40ba82c709be05dc602861f0c4200942c480470cfe1bec35d41b38262105c209838b072e075c05982d9058e139c16784df0b6a01dc31081b31cce1aec37d821b027e1b620d9c1b303e22de461583f718d106ce5f58bfb07ee2dc2098c1d7016604c47308173062e17a40b9831702ee05d472082d9059e3044780836918563bac10d41318166398409e821116ee04c45bc8eeb07ee06ca113c173062e089c0f7837d176d089e0b98317027a304477583690365075e0048e5d1d9a075c7308173027a019c18b81b306d20dcc60841d7801239740598397071604f40e2c1b304222ddc1fb8b7903de2dba0dbcba503de2e7a0d9cc2b03de2ee2098c1730bd20c5a082c1050261059e0b381ed03ce2eca0b3cbcb03ca2ed20a0cbf303de2ed2081c1f1020504f609e8bdb03ca2f0a09ec1eb03de2eca098cbf303d62f2a082c1f103ce2f6a081c1ed178502260448c4081e703cc0cf81a7107d03ce448883a819f213441981ad10a9032645788410342215a044c363185501f62d4861e809716a4737403182ea05dc7874029858e137c310861f0b621aea003c029182a00c45e285a7000e0d8403e8c45009630bc044828d0fb603241cb8c6503de3ac2064c029182a001c1b080890e2a383c3898e75009630bc629839f1e6e0d6c63d8c7f0b563c52044c04b185e01440148c1500622f1401c800706c201f4622807300e207bc6328e61029e314a025c029182a00c45e28039000e0d8403e8c4507160e346298c6503de) (ReplayFast.packedGroup 6 0x1f6192834d0d3e13bc16e84e509ba06ec2f385bb03a63b547348703057e08942ed8429175e01f46248c571916111464486470caa1fa46f28ee10e8e2eb203ec6990c5e18d403e8c4718aa075c6434baf975e18bc5f145e78d22165660d862f1e3104367978325069a0d8434f84ef05ba139426e81bb0b2a179c2cb8703057e2ebc78c82d105ae074c734810d049a11141438bf11c32316a797c37d1e5d0ed61da81dc9e5f3cbc799c1bb0b5e1c1a797c37b06ee0d846218c510e8e3cbc22c869101660b6c168821a9e5f390c16882d71dd60a3a740c4591d020f9a1acc04d02860d62796ce0b06bd3cae1d18e249a1300bc68447038d3e1a7419287029e4f11f478e4f239d863c867058b509e3b1a7434d85e10d0d390e34e869b1c852ece34e869b17653c6e1b3835e9c87177c622c4790d0d2d462cd837d1e6104362cb859918fa312c0868c36947b1a7434c8a3c962b01747214a3d849a28f22b6c69d0d361a1c344845b04ca15b23e1c533162915b62b685ce8e0f1a7c34e8325188905be0a687c282db05b40b78b5103721c1a78cc71518313c4e38a8c789e1f1a7434c86609e070fac6444f018e2a30c277fc69b16f92f461df8e76975f2f5c5e78bd3021a2f82123c04f048d1c5634f869917a11a4634f869b04ed0d661be83588213013c192869f0d3a1a6c0dd8ed50b2616542dc8eff0e2a042434884791e0104260848bae9e031a74272869b09d61a2424747159dfe1a7434d8ba718e2304c63681430d2200bc03a84790e2a314470784d49dff1a7434d8eff18e2304c348837b08f2314277fc69d0d360e0c1be8c1f181e11e43484ef986d2308a5b7c69d0d362dba224c4490cc1332e0b38ccb14393b6e2dc86609daf15dc3434ed58d3e1a740dd83230b76164a769c5c30b8a2f4a768cc2d06d2304a766c59b0b323072764c57b084d17fe2ff84f29d8b00241a24dbd8dce36f2761c59b06ce3ac2760c42f0b461952748c199062d36567488d7f06da3652748c37106fe35e25b1c1e716c533e604c83e08b9f173c74847438e86071a679c29515a533b667c8ced085e33ca752c4e909b6113a46bc53511ad339e75281ed03ce339a752ccf703ca349a256c42f09593a8e3098a2c854f0b8c30882a698cb08746324dcd89e219446e64193860e064a448c1cb039a00242bb8f288cff145c33f438583de0e12221c02d08851ed606c8890838b13ec3da4035806a0712243c065090d3a4e0328e929d433a8441981ab103d3a860d081a510393a5623d835c9a5f15046974e878026002404e422181ae0882697c0f3109a06b44194ae189322b821aec06506b91c0e2f1859287b70f6c3814a618142122a301c1ef03ca34ba0fdc1fb0c0529465308a4f09322942530c4a1093a298273fc2f90d7d39c628e86be9aa70df46a940db81b6374a35ac3290b1e16143448494884b10946ad83691af510961b9837d1a8d0886212822084bf1ad41a1874b0b6e097a737c5ab0b5e096a733c4fb09ee2be2727c67515fd391e17382e512f539067208921093e2bca720c4a30932248a59cce411276127c59c4e41894612644a14e3d879e2b2a71cc4fd09f213dc4d64e2f942a126450c489d89f213dc44e4e2b85f237c435f4e1984d228fa703c51907b937fe28d83dc9ae3025c0124221844238e2698c92f137b06840d389a0925f281c0d6895c888324bc24f84a7163510ee220843a92af13ec27e84f713791fbe01d87ee836735c41b98d9082cf06cc0b381b311b206ac4ab41b3835e06ca0b3c1a502cd34962d983428e0716cc3814a8d81ca011a122c3bf151908e6122823899cb057c125816299bb339467a81ef19b933d60f88ce499bb07ac66e4ce599ca07b40f28d2499cb33d40f38ce49a27344c0f781eb19c5344e68981e51a61343e6878941093224e25dbcbb715fd37e617282e910fd1ea60df87a905bd0e3e04c838e9b932bdc2508ae29093213c4248e2d10b92ede24c8af6925f250424e892e8ff309743248bb70ff1343e24f84a3166d343624f8afe9a0f163c2c2868c999f005400480fa997b163c2be86669937326c0bd8cbc9997271c0ce8946994f0fd46ff8b10994b01147258ebd07c13266309808b040108d632782348c5718ac3464a3d8b72198a2e6c5170b99195e32b8a3d146a0a4c522471b862605c434d82fb037e1c6a058c0b10b723bfa63fc3d51c961ada63dc1c3148931de2d886688137146c06f809a8fa31f441e74b2f853a2c12550c0871c11026e04d81848c9b0ba435442bf8bbe193211ac0c7046908a63aa82bf045207fa3dcc7b9165e184c55047b98c1e1ee22dac5b50c3509be14b826e8d071a0c7744c698b0e163431647698ca21404065876898cb04046194bbf8b8a2efa629c2ff06062b725aac30d16a931162ea859298830a4c56e4c33860a19d475283ce985f15dc3314c25860a36ca5a1c1ef1a7d2a9e2d586628caf195c553829d159d195e14a82991565194e56d8b490cea2d0a2b4c6570ad2194a60ac3031b65302e17281fe980b17743164bfb8b3a071a101c2e504051f7617c87dd0d7d2fde021825897e70bdc0708bb907911cf639e8b048ffb16142ec874100490d4e1a983a0812707dc04987fc83eb07d410d4beb8b1216043464bdf8962107c19c8e1897b716c430e41c98392097a5eac7e50c7d2f462da861c8cfb)) (q (ReplayFast.packedGroup 6 0xac24b81d7069a01f434e84dd0d321a6c27581bb089e3b3409f8c1d0bd61f543ec8e750ed604c42198b8b073e16ec1ad8ef3044a092c60f845b09362fa433982a50aee1f9a098c49709d61374227807d026104fe0418059071a00aa041c0590056125c0eb834d00fa13742758c130106113c636842f02630e7c52740838056125c1b140598056125c0eb834d00fa1a7434c839f00b2304c02880830b7239345d28b930cd204fc0a58431049a05843d78bf518e2079c0508bdc8107075c02c8c130056125c1a6839f00fa1374275844f0f8231b202cc05903d62f3c2cf859480b307c401584970d3a1a6402c80830b7239341268ba50cd1020e38a802b092e13ac26e844f03ae0d341cf807d0d36020c63e842f03d62c645f0859f0c5231e2041c02b092e13ac26e844f03ae0d341cf808308ba01f434c842f162e184454740838056125c0eb834d073e167c24b84eb09ba113c041862f1911020e03e87c080b31c540f585e7179a18bc2cf8bfc805701f409883b5005601640418c0f17e207c45f88b530b32170c3498f250fae1f543ed8e0f1cea0a34138408380b200ac1da813100fa1a6434d844502da020c0ec8c02810716642e186990d363c945398a710fae1f543ed8e0f1cea1b7464a80831845076653986dd14e105b62228059076a075c5b887150c72179a0a4c3f10f11020e028828d06421a4c1ac8271005e2d3c793816c80b304c40eb8c7118a2304c1da869d05a21a6c16b80830aee1a1c344845b08fa2e9c14280590b3e31aa02ccbf5028600bc02c807d0b8e07641a840838262075c63883b518a2304c015814901061c541088c670ad631aa041cbf500fa2f7402d802f03ce15b42ec8c6b07ee2dec1178713010508be6f28e750f6e1d3c2e78ba704ca116c0ab8b1482932fd4609864f0d3e1a7416484dd05ae13ac0dd825d08ae2e4c0e8822f086a004451985930bc2117a015c3b50262075c0158c5117ea31b46388e4d17260e5c0a4845f83ce2f720a4c6990b721a74330807d0d3e06ec2f08f1d0b2612cc2588149104d0e5e01581d718da16e438a8c67182613bc26e8edf16c20f94099c3bf14b500ae3f483b5026201f434981330fae1f543ed8e0f1cea0a341cb802b17fe2d5c60e81f104e3170c0178f3106b23bcc73b841d0a520e9c27f827080570ed403e8e4d08be18d45f48b8b00a200ac361c14900e919ce6f2869f0d3a21942c985e107a22f3a31ac5b90d3a1a64330842916a104ce1cb85c3076a01f409985eb08bf39342dc85c3076a04c403e869d0d3207c46008be9171200dc3308429066e1dfc73a863508be3c745d1845b00b20d4231ac1eb179904ce03e813317fd0ed609881d700fa19cc51e83b518da323c2ee8be503d615b42ec8c89088a18d464943b58ce604c40eb83b518e2111464a86390e2a00022eec69d0d36178413d8688876b19cc0eb807d0d3a1a6c37b85dd0b861b0c343868908b611f4132827b0f16016c2e783b50f211e2e5e78b8717420d7c02c89068d8701f40eb8673088a1bdc2ee85e10bb21b0c5f3863517c51b0e2ec8673147a01f40eb84450dee177434d878b04ca1a2c22d86c30b9d1e2e3398a3d088a2a543e646c38d861e2a54ac7490d87383c36186390c6a3c4a3e6c1eb0e9d177634d8c1317260d7c3bf8de51cea1f342de85e117ba016c2ee47cd8d3a1a6c343868908b609ec2e78bdc8def092c15746738262075c1a6807d0d3a139434d84eb18a2303c62d85c3147a316437b8b910ce615dc3438e9f0d111bde1a6869d09d61a6c27287cd17b2016c1af877f1bca39d42eec5cf08b63d1434545bb94aa293c3288a30872f31641b1c5b90b7504c609884e505a201f41c980ad062d04c6098844503ae0d341cf4131872e075c0988363182631ac38a8c670b3e2f742ee802f0b4201f454a860f0d4639dc636877f147a379437b8bf4952b1a6434d8b4d0dca1b8c20b8b068bbb319c03e8699164201f434d86dd0c222a521b1c131072e0d8c31c8f128b3f1a7c34d8c0486c71a7c34d862d0bba0d8c3ea859f00fa1fa40f58eb08fd3166c2cb8f1886c737941b1859f8e2a18e45f04131872e075c63a8c8d18461c54643869b1002166c03e859f1dbe2dac1df81311c1e1f5c75881eb04222f9a2cfc027039d0e5e2cf83970c5e18d438a8c868d87324c6118f1b173919ce0208eaa872f1c5422283970b3d179e0f88bf88b3f075c628844518ea18c42bac71518cd15ae318844518e905be0f8802f02dd11760f58be4872f18bc62a41d78bce0e5c2d787150bde174c2dd81d709d6137422784e5069a122c63e8c1918aa117400041d78bce0e5c27584dd0b5e16ec22787151cfa17bc2e9856b0b7a3c7c0eb83210bf219cc60e8c0f179e307c2cf81b906b6191c2ba46738c621a6434d86730dea318a339c6310d8619ca37bc1e71d2d1b0e34c869b085e18a4594860f168119ce34c869b0dea324a2ddc69d0d3239342dd456b80fa306c62b8c79191600bc2d0835b0f16383c249856b191239345cc46558d8600022f3c0b300fa1394168839288bb10bc22e8b368b772e94330407d8ce601f2222c5590ded075e27784dd0e2a1c5c1f2410d89de13741ef810507b901f6086807d008a3b42086c37300fa0df40228c0880fb01f47998f2f008a304a03ecf2f06c20e041c1810d0bd201f2018c6470061) (ReplayFast.packedGroup 6 0x1c460c8c67005e02c463c85db0b2616e463e810d17c217140f5804f00ad043603880b1042231e2058c071006600ac799863718cd00ae01983fb021a00ac05881d7186102c60158c09016230b401983fb073a043403e869f0d360eec52681eb17a630143178c34816300ac01983fb021a1a7c34d81d7186218cc058407180660fec038410387de2dca02cc63b0067040c0198059005601f40988c09185a0c7c2d085af026639ec51e8b8d186e0d7c3bf85ef0b7a17442e985d7186a30e45e985f90c8e06e4380413380560b4416b8bed0266174c2eb8c3917a60a1c0f38e18826706ec34e869f0b5e164c0088052826300cc02c8f3302061a4463581090c6231d2084c6990d361bd2081c02b0206042460486911835042608180330056042461a802f00b200ac03e8639187a167c5e98ed303d604c45f687cb02a611146144131805601f451e8445186e020c6144109805e040c019805900fa1a6434d8109147a1a446448639191a111462b86f9029e15042564109820600cc02c859702661a441c585e500fa0b4416b8bfd03e204c43938e81050a2eb45f18a3904d60422099c10300660164348807d18ae2ff40a9802f03761a7434f83250b2e04c42c985b9191212b42a086990d3618e437c8c8c8263178c2ef8be3048e322a081c0330c5e016601580591e0102c677e8c3480b33ccc2ba869f0d3609dc03e869b0e2a1fa460c8c79063e16fc017805901620e2c52b810318fa04c4721800082631a6c52b88630b7e089c32387d50c4e1c02081c715064a1a7c27782dd09ca13740dd85b9088a0afc32a8c868163306403e8c5501060d8c63e40838926382c73640598e2a00bc03e869f0d3a06ec2f381eb17c2178c22c87290162099413d8bab18fa000402c838b18aa118433d40598bc61ca427282d11d2100ce086803316be075c6238c0d0d320efc5998c0d077e00da019cc0d021a01f4082803d1d7a311c0e782250b72312c019824b171e10d41af87830fd615a430780378c222a62019c02b184e3ccc621803d039e16e46258577020a311c606859b063e043403e8699006600dc538869d0d3601646228c4c80b3089c32385c10faa0164513885f0c161c0202cc60d0c2a219c38040379896303426e869909d630fc227842f027d00ce0f88bee805700ac08681d7005600cc02c8c43188e00dc3178c48806f00cc0158059188600dc34f869b180a07ac5eb4059805604340eb85af00660164015810d00fa1a7c34e81bb188e020c62485c70bf2040c2c985d30bae31345eb81310e2e2d7a098c1b90b420c8434d83bf02621dfc73a87010b9e19bc59a4103806600ac6238083189201642d7810d0d363b7c5af83bf0c522292041c69f0ba21a6c31640338d3e1a6c0198efd0066040c10b8082820700ac08681d70d321a6c31d863d0dea321a041c3ed16f501c608681d680670fac0158059006e04340418c6b0b5e075c63c85a100fa3b7c5b3803302621e1c38e805100e20fb45c0820f17c6079c5fe8e7b028e2e62041c3eb005604340eb863b18f10166015810d0d3e1a640418c130b5e01640418c130056303434f869b0c663bf460d40838056303401b83eb07da306c5b9821903d62f3a02cc61b183100de0158037021a1a7c34c80590b6a306202cc059005600dc609863b181901662d7802b006e303434f869d037618cc60d85d11dfe164a01bc02b021a040c0a580830b5e040c2d08059006e00ac086807d02663c3c2148337147a1e1c5f7871d00a21b0a099c0c709ba1a64275845702c1020e0818059018e00ac08684dd0d3213ac04185b908ae04cc31d8161989610d409fca670c1e2962099cc4318da0eec21a8a588107040c2d08059006e00ac086832100fa1a7c34e86990d3606ec0418c4307762974434886714be39dc30385930efe18cc2de8de518d61c0474685d917ba31c4338874e8107040c31d81030b4200ac03e8edf16be020c09841038056043434f8699020616d4623410382060d8c02c80c702062e94015834d00fa04cc2f28399149e10c421a8c58826701640638103174a00ac086834d00fa05bc0b68435149e0e640eb816082070164015810d020604cc09f816f03ae058463341d78d3e1a642da416f877a296421a8c7d1e0619e4636413f80b2040c099807d06d63b0c796816c82671a7434c8eda820700ac0868a5b00fa0ffc52984bb14d5020e70787d71d850166015810d020601641de8a5a80b3040c02c8083005604340a58e4d02da04fc21481331e46319a099c07d020a04cc5b0416d98fa04145b4413f808204fc0a5c3bb14b5040e02c8e4d09d61374041844f008200ac086807d1896040c62185af1cba311c0a583bf1dbe2d7a0a5c6990d36293452e84bb0d461bcc627410380b239340158c4b00fa170c0818c4702da052c5af416d8b463c4409841339e423a22041c05900560434041816d16be010472e8133188d05b60158105188e052e015810d069a01f434c8edf0b5e0e7452a8a4d0c2a2892098c03317a1020e02c808307760ef40a5813082c316bc76f8b648297010409fc5af1dbe39745b24131877a0eec03e86f70262293c1978331027e2d84028843f1d8504fe0828bf902de319a098c02b069a0e72041c02b010501660158b8f00b2020e0868a5a80b30eec1de8b97020a2d62015c02b092e0d8c04185c300b2))))) (q (q (q (ReplayFast.packedGroup 6 0x4c42c2805b0afa17b428582ef01e61bd40a5854d02c3101421d414b85de142c18f8dfa827f04c428781d70ac205bc29a8a931bbe0fd202dc05b026204fc0eb814b0a9e09840b7414b882e052a09fc417027e052e0a5816086271b5c369830d1a0d052e29c8895029620ba09fc1310aaa04fc177c17302e205ba0b0c5610a22058215fc1e503de34d2152c8ab093222b2138c8b7110e1944455425980220c946d48dd107d6363a118c231116d08be44688bb0cea22b20a5c1a310b1032e280841d0196373200cc019057d04ce421819f10b10226224825880e30c8c19480e3066d008e056814a803f0224079401180222df4222801f0956092c0b783fb1dca008c09984c1062e102c44f40238b1615f430d850d0549007e0088b7d088a162c2be801f004608bc1b08070845f1a6c0b9853f07160c4c0cc82ef0d620eda011c8b107f60c9c1918e070205007e5be88b100221a6c00f86cf00460ecc0814023916209c4697401f9162162c2be80230c3a007a011cb7d088a008c038401f80220fec19383231bfe040a008cb7d0d36111424b832706460f5c22e8271002222c4038843302e22c4400f8dfb0a3e0cc41f884fb0a961f1c6eb8425085a212200fcb1107e210cc28d842508622162008c69b0b0a15f41928323049614dc22f816f098217b418b80110a1a154c1178d751aae0d9c6cb40118022007c2498561082a027222fc50f08f20b1c708433181320f92011c3130a7e06641c583b70a2e0cc4011445d87ae2df422286cf08ba155422f839700e1117634d838b1bf605c4003845d045e1bc4038445d82e20e2c193832307ba156403843d796fa162c2be861d08ba0e2c30f8327064612b445883d707be026469743d78b1615f430e861f07ae382403844ad96fa1054772445d8b1615f422e861e8927162c2be861d064e0c8c6fd83e5000e08be11788810c26228a1dbc3b70a7e0cc442a4271872e2df2123c247116d05be138816f106511e628780f288770c941918d591af20d9c6ce42ef864e0c8c194843d08760bba22fc6cf04c21bf2222c58b0b0a1114316445d8a321872222c397026222c421ac859034e2252219c6ef112910c6293842d834e0c6c43a4425911e069c42743f190ba069c44c4363813238241b143bf869e0fe21dec7950ae10ed60d6884286630edc6f58330871705cc1c543b382e2146c6fd439988021c621acc38f06b10e5e0568ce0871b0c9429e811b02561ad21c5c69b17290dae20085f286c7162c2be83270646146c04c861d07c90d86589861e86bf0bec33143598c3e2c421a8c2fb03150cde28b8456866316142c7868d0d120cbe18982b48643146c75b42ef8a2a115a16ec2ef1bfa13c2130c69902e214746fd41dd8a4603d61ff831a804703d440e8023107d0586421816102df09c442681a9103d058625580f5905e06ac4584023835e20ea00cc0191bf607740b0832318420c9461d817102e616142be816f004612ec18b83670bda31ca011c323184205c40b98023002203d45cd843510a220f40ce882883bb0c8c610817102e60ca4098844f18be10bc428883d034222a20b0c323003237ec6108325187605c40b9836900e2130418b401985ae0b2401582dd00320774130802b17920c8c6118329173a115c0b0426180562f240ad8c03045a221a0eec26102b6096a00cc323184600ac16482d70046004400c8429086a2e7407c825b03ba1a6c2c785850d0e32540158bc9064a30f445d88ad0cea11a44468bb104f221bc0f28be683bb0b7418f84b500b722c4018c82f035e225200cc2dd11560c8c611802b1792168c34d85850b1e0064112831f06c212c402b86870f0600c464a4019910e00ac5e483231846168c1928c3d0d36161401180190b1e08b4601831f06c212c402b86870efe32546f28e750b9610b45d8813504f209945f3805b03b90c7e44d8325187a0c8c77c42dd8646308c194844f1e12318a15fc3270652324464984f2854b162c2be8327064618741ee427b8e6a0eca138c271104a067441d42718346067c40e42478dd62252098c1310b0a15f41928323048e17b20ebc50f0d320c9c19481d684bb105c2f6424b82e214440794247882e0e6a0ebc17303ad04c619283230262105c1cc4131826212ac18b42318dba22ea117c60f0c2221e210cc53509190766288855e83af14e427941b9861e0ad20b7cea1105504c61918325026205b6212837107060dec6a44161886a08c4441414b861e066a09fc0f30de904ce2868e3082630d842c2857d0bd904362aa854f1bf5040e1ff889e81e71a6c29b8dfa819f15dc2c0861e8173169401c87431d8102c6179861109f61aa203ec5e913b501ce285855c80e303cc067405994d617a458e405780720cda019c62f190d00be33a8a72805701140dd803307f600ac7998057005e178c22c80670e0609942dc8211041e3bac70b83a308b611e405880590206306a02ccd090efe02e402c8c8907de2e0a02cc05907de322c2e08f0a80b318bc5c0402f80ae00ac799803300fa06ec02c8c1317ba00bc2d083bb0372013c73b877f0f0e1c7403981e717ea28f4636810d18d602c42e48070821b0c9434f869d0d36176c400859281632dec1f78c6a80e3304c2d0831f07f6018410b8c6b0bf21c043238c710bbe390c795405980b2015e0158f33064a01f434f869d0376) (q (ReplayFast.packedGroup 6 0x18bc6808c8680670f4c019403589ca0b44748803918c60124025804d192a00ac5e48e9508f615dc2b9844d19262e741138e3b0069012602484e505a20564748404b8072318c027804b00ae1d1c5d8405789ca0b4407f8e908097313c0278c230d32012c52683bb0c42321a025c04f00562f24611804d192a1a7c27784dd0d320ec41ee85430096383c63a87d7044e2f6c649404f9846013c1be8c74809f308c01c8c6306ee39846274039809a325427282d105ae13ac24b804f184600e45d8848f08c20f9c5f3828f04da0dec56b4039809e013464a80391d5231d201cc02b1792308c2d3803900921a7434c85c106f2020c0ed8e6d19262e743eb824f017a055470782d500ae00ec2148c7702dd013e02f85d518ea0e0c026805f0bc617540278be680bf125c0268c9500562f2427284eb00be31d42ce806f1d9e1f546f280751762123c77083e717cd01d6026805f00de0124027872917cd013e0158bc9192a31d42ce8ecf005a1f6c146804f1cd501be02f838318e9017e34f869d0b5a06dc712404d89ca0b443928e91009a31d47218c630bbe15bc34f869d036e16b41bd8c22809b1c945d880491c86318c0158bc9005a07bc0268145070601d43898de50bba2ecc5f38265177d0126601804900be31d405c8079005601bc5e440b9992a017c63a8049180600ac5e480b9025a30f40a181bd0e0616c41088c870c5e32320a1cc0300562f240f68e1917cd04b62ce81ed005a0dcc1c28eb115b20a5c6fb40b9980600ac5e481ed05920b5c649825b011308b451b405f980600ac5e481ed05920b5c02f8c6302a6022464a812d1926096c11686471576221439080b906e22f9c6118c3d0b5a1c0a096c01101123254601805f18c6054c0158bc903da00b434f869d0b5604b42c987070bae30f40c08be6825b022464a8c0300be318c0a9804900562f240de8be704d21c84444822b06f62e747638c22811301245b7405f8092017c5b78c9480bf00446018245009200ac34f869d05920b5c044825b15762aa4442826904d62f9c5d885d71d2a164c61e85ad1df101260248c7500be06f40968c3d0e0600ac5e48c03005a07b4132814302f2324c2db8c2306fa0f9c27282d11e6a3a420a1c05f025a30f42f18c030286054c5d88e9518c5012602f81bd025a30f438185e30092300c0158bc903da00b416882d70b5616b46498c231d0a1d1471b84d518c609fc74a8288825b004402f81bd0d3e1a740968c750bae08bc2c9412d80562f24601806f829a0e1202fc265180600ac5e481ed005a0b4434d82d717ce0a1c1428725187a1d3c3a4874d1c6a0a3474284431926318c118847d038e2eec2ce8c748093300c0158bc903da00b4168869b05ae0124132806f00be2f9c142812d00ca30f43a787490e9a38d41468e850886324c6318bbb04622fec63a405f80921a7c34e84e505a2017c03381e1187a06dc1178c7506e60e4a117cc0300562f240f682c905ae16ac2d68e6f19263be41168a3080df0b4416b828700c60a22024cc0300562f240f684e509d601240338063187a2ec40378c95092a09ac2348a3a80df1a7434d8ba88093012464a806f00f32ecc61e406f97ce300c0158bc903da01bc3a683d080df2f9c0248c95180600ac5e481ed005a0a3471b844318c601bc6498e850e7e37941e8406f8d321a6c5e18f0716de10a46118b5118e901265f38049180600ac5e481ed005a01e43a4874d1c6a1e3c7428c9300de019461e8247045d01be601802b179207b40168be7009201e43a6828d1762050c037424786b63be47838c62811300ac34e82c90d320b5c044424580562f2434e8699044a08b45538c92811316ac0448aa6846300ac5e48699044a08b41158c9306662e72117c2d105ae19b41438e72840300ac5e481ef03af17d463a416f9846321c0158bc909de13745b583e503fa09120a4c41f095e113a00fc01f1e0a25e40cf89e8827f070c1004133802202446b84131802202543f9410391e228dc14f8a4680e3390403840f382ca09cc0af407195ea2bf424d89248063184c4bc401f803e06840d38970803f254c0d689e280330b8c6a64011806216142c7801902e201c400f8131096e092c2888ee3197a1a1c00887f10a72075c1178dfb04e2323a008c011003e006412588ba8023006403888ab003e052418b8131006212dc00c8011064a0c8c4568363113e0cb43148566803f22c421a8433003e00c41cb838d0a46225445d8dbd02c208ba00fc031072e0e34291801900e20d8c44e88170f360a94081854a80332254123816f003e006411882611085007e2c2857d0bda0e5c079813f003e0c5a00cc16f112a04cc0988031096e16142c78687097a15f43f8853903ae08bc33086f50032154c12c416f82de2252130c19f03ae216209fc131006212dc008813e848f22540a4816f876a22c20a4c149006105860568d1a82971e9c3cb4149898204c2038c4a9006215f42c7818706be01c20a0c52b0d2e107427b854b0f8a1ccc3d186c70d8a11ac15d8148827f14dc189410d8df61ec2079c011028211e202dc53d004500c602d889b006222c4098805b01e61a640eb816f02e20984086854d027d03ce123858500b615f42f680311162007c098858f01e6131c33085350295007e0988325064615642aa801f0de9052e09880190aa60582079c0311162) (ReplayFast.packedGroup 6 0xb9a1dbc33908263a941ef4187830e121416182c1012a023c0ca41e18642026428d809b01aa0782168c0e104420f24098819b823e057a02bc53d083e145c0b881970336051402b82d11d310ed6203854a8767044c08e8130832b1ed41c98075032907860c482c1072606540a2811703c201d21c9c0a9014a0092185c2050616145c0ca819b0246138c098822f071508160548204871701343c041e189c608ba07ec0a9071501ae17d851d01fa091c021806b069616cc173400f9e1a3824549800f19c1052e1e1814b086d06460f081910d6d0e3677286f10d790e2e052804d06410e1e0288025068211421b1c2631c4e15dc004834686c3075c3dd864486b70b3c163804a86b30c440254313896a0c4c2b183518a1e1bd2197c0d3086d0b4e17d804a85631e941e142a58a221572146c50d08210a26063816484e7183c5ba42719cbe09c437686e7169909c672f8b0b0dbe2c32136cd3f03ce34d2134c2691ace0da46c2426986fa0dcc6a8425d9d7e040a125c6430fc23a0a118c50f0d7d08be0988cfd0109089e06a813083fb143c0f08e110d6e0b0417c85b70d1e03da0f0c3d31a49075e172831c838307dc04241bf843a38520dec2cb0381004658980cf1621003e0078010824b003c092404b801e012a098c00f026104ce007813281b7003c06d40e7801e039a041c00f010501e6007807880eb003c03a41bb801e0ac20a6c00f05a5017e007805e80af003c02b4051801e0142027c00f009d0136007804c804b003c01240c98a223ad2010ca9103de0794699401d85f2199a00bc2f7071d003e449814d0d3616342bf800f002e00842c8801d0376032429b81bd04e205c477185110c3a075c0f085f1037e13cc197842683c315fc0078415013209bc1908cf906c239420dfc00f002e008400e85f1037e13ca0ebc511090a12f405a8eb2837f15fc2c88587001e005c010834b084e3ad425b841704ba09ca0dec1e10de20e5c1138359051903260a681bd072e032418881d6837b05341cb836306a215fc2c6861d03c21bf41ad41bb829a20b40d181af03760e5c42941bb905a068c0a6869b0b1a15fc0078021003a14dc0dd827102e2144430e885719c202cc057876d0fbe1efc223843d19f20eba0ddc6f1044e0e5c136414d917218a44498c6903c216342bf81bb037a1bd430e8d1f1b9608bc0a6809903fa328a0a6c271108206b40a641bd90da161c2bf85ef0d32224c0f081bd03760a940df82e1063d06fe0de81bb04620a940df831f061209a414441e183c2092a1c2c2cf09ce1b5a113c2fb044d0d8e4308845034e21aa1b0c00f0042199426080f88513161c2bf81bd037617bc1444231837a06ec118813c86bf2d8c69581e519f50d662c3857f037606f42f782be86a30d641a8887286b318441ac889686b706f40dd8d3903ca34721acc8b3034e216a1a8c847034e21ea19bc2f31c5a18543d942bf857e33ac0f58d18866713ec3fb84f0866311d4279428586220a12194c2b706390c9e26f82de864b116453043238a321afa18fc3031db90c4e25a8eca84cf1ab413342ef8012389a173c2fb1ce104d6006800902690b6e5238969033e276a16bc9dd13aa274c28286eb0c1e0e6435442d58a760b52096c499025906062598180852f0a5c63242d582421a0a0a4c50b02910b363728c14832714cc0c9406f859a01ba058c6e9016108a6175822885a71a644d842b18bc21ff206dc2f701b508e60158238854b0a4467a406f85b601ba025c6f1009509a66fc82a512e609a212ec5870afe0972125c24b11250a9617282e7106d0a364308835033e2112136c28d04da20c40d1881a851b208c41c41e191261bbc0f088ae844f16342bf835883c31b9436d86990b0e164428788b90a6e3b9423282270956215c14682cf061a0784239868c851b075c0cf884085130ac466e42858a6e1b5a13fc427070d09ce712816d062d09c6420819f0956215a137c415040109b60cf885683fb07f443e426b896a158a134c2e305ca21c2130c5250d91096637883f484971bac45a42478a3a0d42117c22f10fe183c43b4245882e1992118c5870afe17ba117c6110c2622820a6c8b30c2221ea0a3c14f029a051c65d422d900e202c3ac877b04060ae418e422786221b52100c50d100506de33a81b683c3163400e854d1b3d076e0ed8cc506ee32fa0edc36906da33020ebc1710d320bec0df41c78df638420dbc21d04dd060632e8ddc82f30f0c269843682df0c3c056819482a71a5c1f483eb0dfe2044362407f85f21aea025c5370a1e1b5402586d68077144473c401180fe00ec008414583360b040c4404b8bb238442fd804a80c30184713414387c2074c001412d883a148423641278a1a10542b041258226047409940fd807e0f6c1a580d18b6e1afa008c01101a1036e00880da81cf004471540b980221ea2041c0110fdd01e6008812680eb004430b406f80220b4a02fc01107c5015e008812480a30044073404f802237c2026c0111c35012e00880fc804b00440124049883a14046e64039807218443078a7680732af43098a7a806b16a430e403380a20dc43c6402d8212075c0198c3d06e600ac5e480350b3a3ac41b9805100562f24016843e806b00ac0f78bc88067080401c8c63009600cc63a85ad1ca900ce01a80330702313a019c04b0d223234019869f0d32))) (q (ReplayFast.packedGroup 6 0x58450e40318996067c01844cb8d820fd670f89730df60fd2018c0311dd903860708b048837067c4e3410193b20a644fb40e1820206243dc80e1169609c417485050cee202c3bd8a6f0836287c0b08add18a60a6466d441b94de0ba4180819f19b600644e4829105322b141958adc81c304040708188879702d4001434d88023332195c21f17e503861cb87b916b62d1c282864d10161dec50e830101c22a7c42581d681c31bf42658b5b0f7218845a385050c9a202c3bd88070f3220243ff8c8519060c040cf80e1003e14c454e83a7080233343b883191b420cac20d8a9b0cfe1062070c1d7052204dc56080e1138d04de5978a6a81c30f2c10f8df301c20bdc3fc813682030624080819f1692080e1cb8a1c82032a7c5a489c706220e5c28e8e09152637cc70f80c7044e28740808ac1010e184c56d8e1d14d5040629880ab010e184c20083a70766077c034834d02020dac27f8b3a82031e4c3ce879f0eb60fe4080820281af035c07280248b1b14746f98e1f07eb2c4430483f48b17310456245878cea245a28bcd3b03da33fa266c5070a2d0ff65bc8e2c863314a418c4189928e12ac0c443c58c260f120c4c935124e0ff435084cd0a0a10cc0c488070f3213bc46988bd0a2f022c1b544ef833e232a0c4c3fd128e238435084cd11fe0c04282843310161dec37581d70a22141421988070f320dac043818905ee09721fec3fd126911be49484cd1dd90ff64a3892711fe3bbc4a583fd11a623943098ee50de20d6414283fb082e0be417d8625062e235445e850701160f141b588dd0f2611c43cf83bf11bd0ff61fe88f91256184c77286f106b20a141fd841705f20bec3128317120a230c283808b078a0dac490879308e21e7c1df892287fb067c46582fb06b22532025c2f900950efe29483a707fa0efa13dc1690a8e107413d4463918219d446441fb9aaa0dec6c841f5875e192a0c1c3a30baa0e6a094c5050865048e0c181af15d903ae786820519c2048c09880eb0725040631281f481df118c0c182470a4a04040fd8129035e06ac5748ac91332127c14b846f15262ab420e80ef15cd04a60c18101035e06ac0d2899913fe3824094808f00f205ba0fdc6e703f504062928183048e1b8c0d781ab034a2ba44ff899915de13bc56483cf052e040433a8813155a1c2c2548b5d15cd13be02f8ae70196036c55644af8c22101c6ed446f879e04042374463966a060e23186ef08c61b6c0c18517095e1c6c23644af88ea118a185c34f158d017e102830b014a017c1c5804d0586025409880790841118e0d78463072e059c2578e09010e091c0d28a03093e14844f183bd89f2101c30983bd0a9512be12381a51406127c29084af09dd15c604385708b0b07dc29e40db815a008c102816f09ae138c091822f01b5118e0d784628afb0b8c0e18c0b057a08ca237c67508dd118e123857d08c6378c581849f09f210342a587c70f2a2a2c309831b0ae22a845874463848e149427c840d15fe127c231457d8afa15fe0d589a48afb15f424f852109f21034231c54b0f8a1f1c399879f05771a5c1d386291c0236cc1fc846305761bfa2bec247035626722bace4f15a115ce1ff8675028115be0948ea7152515b623187888ad70f3c4fc45699c1a02c22b3c1c303fd14e66128a7c848f016c29c824711c1150e0d38926848f069c12343bd877a1f1a29fc31b144114f61848e8e8a7306bc0c140dd81da0374299c0a701560092297c32d199911b6377846c8a2f06ac4d044ef94120c6c4f1410382060a8475c44eb93b6070c4f543858c2a0e121e3c4f90f361dcc1e344d589420cca24dc49b075d072632f80f1039113363078613120112b6307861313d9126e30082de87771bac1dd43b78a260eda18fc6e5063d10ce37584ac84a3094421940cb8936032a0dbc305036d131e23a8b7e88c30c0423041538a5e054a116c2e50459050624c8140854f1bac15341b7820206da257c4af034a131a027c2f9009e1aea263c40d13fd12be1ff891e895b183c32644a395a638b453e449589f213dc4984145835a232a02bc5170a7a015c04a81448923128c1994247924e060e0d28a0681d70bdc075818283f71b8c57841d1875a07ea01ec1d1008200f4123442388461242249c155008e0fc223ec4d71df511ee29d8b54886b0e841cd85ad1cf910be2bd85f68847108c344426d84da07b40f38ce919c610bc66f426d99da07946948d23085e34820bac26d086a07ac69540bf82ea02fa23cc2330e221f3a23ac6ef0dd22c2a236c6e31619060628a818088d3177c2e983a088c30c0c17f89fc88bf1464073445d89ee26ea226c4fd09ee266a224c48f0916047c2a444458086057a221c04301f510fe2d6834a887b2ad4585865115ed10de21b85cc887713647224437996e222a21ac1f104d910ce0158b6c88631aac1be83731a8910b6216891b05262442216c29b053e2aaa1f8c11f07e1109e27b84f9141d109625c88a6882319444f9440b8812398a1f8c11500490fae1aa839a87d3194449c43e383be1fea0fcc21b03f2187a1eccb031c9e2b32146c4c1051901ce25e807287af140432643d19bd21d2c3ef42299bae1a5432686a5099a08a21e1c09300490eee1788df503ad0e161ec8570867b0cf46ea414d8d361b5c1c282c1029a13cc2fe8e1085cf174c2f785ab0b52) (q (ReplayFast.packedGroup 6 0x1bc042813300ea035c2c980b703620fec37d817301e2050c0a981ad04b5050e2a084c30a46152c64f8cc90f8a05ec0ca40f1822e035c03a811109c6135c27081430682056422b83e5151a094c07841958d16148c2a084c31b72318462e8caf1afe27041f9856c82e71bec17c810d038e1aec26183d302ca0934546406f85a2008c27284d709c202b40b78083061e0ad40b9854100de125c0a981ad04b603a46f6845108a608f412482df03ee01d4210833f083202da0a9c4970046139426b84e1061e0ad40b98bb702a603a46f6845108a608f419f824905be07dc0ca41dd8f8a1ccc0ee81ad03ff08dc4bb41dd95160e4c541406f85a20e5c0b0830f056a05bc08b802309ae148c05680830a8201bc2c881ff03ba2bb40d689b70b47101c37041ff950e06b40ff89748b2318843458591161606b44e189cf070e000430989b48b2325f40d68a8880df1bec17c81c70d76033c71086590cb601bc794821a85a306842d184a90b22125c1688e2e8b2316442d18def12e6068451081dd1421168e0d0892e8b4300347438e2301391676324862a840b253c48185690409166e1e789928b2327ac0d0c1a1034a069c2cd859111f2230c49480170952091c2ce891e8b3f03d45744591834e26f4254859f0b22005c2d081dd15d9164624b85908b43069c543459f8b36069c585459d9c8207722cdc1a7034a26f44b989268b3318a412545978162268a2cac2ff13f516461688bb686570aa4195458f81622c3a12dc3b7138100ae12d802b04a9161622c8f290bae0e82165c2cb03da07c468c4255843e2e1406b81770b09090e12a82428b0f07dc06b428389f613dc49d409182460a0a042c1f7014e0eac04880848a3b104c732445f8aee15e422f43c3841e077c1e1451b9c42086a262c36d1af50d7e4908e0312790c7e18f892a8393116c34581c9048315042628d0f1b7107262c3894c80a705d4029835e81e3135c270830f02e603c40e48457008e1874120867c891b187c76484f28847108c24641ff8dda10340ff451989f613f446645138e1202c2251ce63062d117650381a11341112e09189228867128420740f58dd203d2207c4fb0162103c3fb441b802e332a0a0c8130cea1c2c0a043c98b0630ba1dcc49f124d054e57f849d15c5050627e8169083a12640a0815308d50ede24c89ba87271f143e387331bae0f3c2518ac8870f19d44ca436185e625ea102c521040a152a18fc3cf12250c5605888f8840b127c24c893c8233261c24e898281c3346c1548119040a03820a2c12302890bee4d78991135a19d42038140810737cc1e48095011e020a16ec4fd08b90af633a83cf08960ee211bc97f079e25ba0ffc7f70865024e04d8321071e03541618b850125050e2898386826f13c432880cd046d03f60018e4b0285007e00f8b0480630ce40ff8e64803f04dc007801f15860ba407e803114f228d415e82f113120784486839707260c7c56242bd8ffe1ccc1cb82cd158904de09b801f14f2007c4f8830101fa003c56182e9006218441dd8cdb1312140455f83cd0a32243200fc01f083507fe1d483e117b60eda00fc01f01fa00c40ff829f05f6195a0ffc39705c607fc3088315057a0c840638361063a0adc1818c5305ba1da42c743618eea1ddc39987550eba15f41668a6e862b0e5c0d483bb05bb0c0c629816112910af618f89c884530a7418f41ff863e2a8a00fc0fd006207fc09b801f04522a7a00fc591003d07fe17182b9056e0c5418089e906c218440ff87570eb21d7c403823305e2031c190895a812700940538092845300c428d80fd05c60c743bb875d0eaa0b74308851d057a08a22c8c3bb138d14761718099030a031c119857d14c60f3428e88ee81fb003c263405781fa015a2c7c05f1679106e0078b4683cf0b0c5e0400d801a002409c4199833207c40f38d3283df106c0f681ef1a79106e67b81f11a2907ae1bf838303f5066669e81eb1a4d00c6018813b0332003c3dc841b0dfa131c1598d4288370e4c20d8a448a3b14641b081a318f62a121b0c36113d10e4e15082a315650b2e5a18cfa8333003c310419782c6093c0af40c580c6058a041c07509b2135c0cc8197059602a41c9808301891086743809d00a224b206cc22301b2108228ccab3034627c220dc29f14690a26342828e84070a240be400f960a2a7c101800f0b1d0d860e189d88407003c59180310a32080c20d80ad00b6008c0b784e305f6314c28e8117022204cc2c98591173e071c3028361059a20643bd884b06390d866298add14de2c7c14c84050bd20d820e3c2f9038d164662986570b2a164437289aa8b2327245628a6f038616422cac1d31c960f922c9c413016d16465a28b1f03620d3c6778c9702aa203228ec949122a24fc372873d07e90bee0568d1b128d080e17d82028837287417dc00f083504de09b8ac0801f0bec1c7800f1659117e30c845e801f2a7c00786131dda2d22007c51d076200c450e800f0b1f06a44e3451d8762068c018403d85f6147471f803c81c3029406b815c80632cb40c480e10d8200c4138858f160e164433b87ff0e66164c50281b902c22bf41e78ace8b270384360803104e2163c58385910c1e141472b459185e62a122c7c0e100621ee477644cb81be0612018cb0501c200c40c443f586061f42018c6c100620fd4591831f1096) (ReplayFast.packedGroup 6 0x25618b8141012a37220a0ce2d100e1e64404879b0c2a059c204831b078e149c0438485140103d600c811901a605840a08e2d100e1e6430a812d01ea2edc07185710f01034e08c80d3161502560718781012a10da069c16102a60464054812d0032387c5498e090296031c04380d3062d058608c80a915d9054e054811915da2c2c00c8119025a387c7048087176e05041de40d381a62bda0a0c5210a4e280a08cc1a702820462078c0e30b9a03c43c0833f011e0fc20a0c1a7025a050400c81a101e228540a98027025a05040d080f10c4600640b981610c2a02a40ca41a1804e0064096814102e6054c0b086150152045408f8131090a188c50a8195804e150420881878c421bf46e7416182a60582078c0e301e105e666d82b9066d059e20484f9065a102c26883c082a7069c0968a931c12050404380c71c3e05cc0548019029628540698a0c82972a4c70482271c3e01ac25c842506aa0b9c1cf40d389f2102419684a101a61f1c2a584d1099e052a069c79501a605e20a0c1a7003205cc0b3812d02a6038c3c08087028228820b9c0190152069c5084167825a387c0a9c1a7003202a45088e2f1432054c1ff80190a4214fa0a9c0a90032109c096802707fe382404389f30a42152c3e387550c2604fc4ed4145853a15f20a0c3851c5902a60a28a87028a00640968523071e0b14160832101aa026c5898099079a14cc2c980b7062e0fec054815309aa0504521415387f614cc57c8a4902a6070c2f487c90ea21f943218625043607541e18cf303e5058600c8a20828b069c00c89eb025a0f34589838f05c20c8406a80c701360264299814482a70fec20984a2828b00640d38593016e0c5c1fd802702a602c4404879b028a148c731415393ea285c4ee85231cc6070c14e87c70f9e1d743bd8329046505160a089d6828702f407d41418bd2144a06cc11301b104b600c8d30823300644f5410d8a460ed207ec1c301f901f603e8a0c8153009c5578ab7086629d2023c33f08aa0f5402340a5843a0a4c619408d893a103a00cc397011a00640b08ad0803302340d68019030e05844ca408d803202940c3808d023206b457f40a5996602a405280510219046602d89c0821b046c078c4b302bd0236078808d004e05bc07f8ab5043a30cc14a8a4681e32c34046c019030e009c04683cf10261d940d6867502de03fc3be898a811b06b400c8187139901be17180f080330064011816f015a135c2718117022204c411784cb004900661cb806f011a06b400c81b915e5006604681ad00de006471c8b3f164e009c5578a810116043424b82ed02de058407f8acb043a0f3c619881105221cbc101410d8a420ffc2a587c502c21ccc71e408d80de006471c89ad137e06e404689b881e30a4c1fa408d87fe0edc292854b0f8a0584399859a80df006471c808d035a01bc58686970a4a009c078816903722ba4541808b0a8e0ffc1d3872d0e621cbc3c487990f8e1eac215854a81e306e4558406f961a009c03786970a4205bc0b080ff057a2b2413d8a7c80df14840b0806f1549028e1c389cc811b009c00c808d0372058405189c5133a26bc4bb83ff1de1028e24c85231c72101c2a587c50f8e1f3c399879f0ef607fc05182bb05f5028e4cb89a505260bfc0eb408d930a26340dc8161130e15cc4c0401985ba006203dcb0f1606012624c804880eb1264199406f82820f3a00cc02703720e5c0b780ad02c2021407f8117022201d409981dd016e0fec00c81ad00de2abc5218afb15e62b2c10e8295186501be291806f00f61f142a58e6315c101ee39987a300f604b4566407b860a18a4130406f804e2ae45258ad515ca2a2c10e80cd05d6070c14a84791cc5006629180270032152c037811914a2266c4df82e3045100663e280190e66263c61289a480df152c7318499134d00663e287cf0e661dec166896d132e263417f8018804f009c27e84f709f201bc0468017004e13f427b84f900de023403d8166811b048c46284a9126101ee03d84a900de009c27e84fb011a14640d789a2811b0e5c03d8541021901ee0378027002e13dc27e88c7035e1132037c02709ea37cc27c84fd1366009c27a8df309fa2684013854500de13d46f981a7125d01be04284f51be615041cb802302de045c088813300f601bc226407b821a03c2037c4f709fa13d42a08957137e071c3028e0280ab0514493402780de009c09181a111c201bc01382470a820e5c29184070df6015406d807b0a96343c3d881950772112a03dc123080e091c29187c50f8e1ccc3cf807b0896247c15d892a80f706b416688ce80ab150437d806f048e048c02a84a90392250202ac5410df601bc12381730f62065422583b90285009e0378541083602b40b7805b072e02141d881a102a601e4013809703ba132422081b10df617d46578c9f1afe36bc03d805501461c8c38f808d035606b41ab891c83bb025c2c9415380de150420d839700b6148c00b86fb02e604340ca840702a6152c68683b9124506560d681af117e233c2d188cc82e71a2c120817307b215d42bf81c882e706b40d78463119d054e3e287c70e66375c0a9859702e606ac18f417381622c02096c30b0259054e29c8a8a8287148c203854b0f8e07746eb858f0726167c580406f85a205bc08881170046135c0b080ad072e020c18782b50a82)))) (q (q (ReplayFast.packedGroup 6 0x197422941a18db6131c14280ca832b29c43758a4682c300640c481a9033a10044ff41538dd6272a0a8cb0b034606a44af40a58a521b2c40988150e161c34052846a82571a0454b40f7862203da085c019138d034e0248075803e01ce0b081a10a6e01cc2878ee508ca1bc41fd8415082e125c25e8141025601d40a880d316562c6c1e28b3681a70a14312819f1422283450a850702a501d64e089b3135226ec4ae8613065a0d3c27f816b00ea0c44603810b0da901ce0d08161095614dc172819502a2067c51085090dd6184417881a51422105403980d2834b202438788070eb20b940458c9902fa08ac11641959316272c255895d0602184429b82e5032a1054146807312d232942fa89a90c4619ac0e185e91a2d065637589b30a0a065466d41a1895605840d0819f13e6288c18186e513b60a744d541a1939a262c37283031356065614e896881a7276c14e80d2803f006400f417986ea0c5a0b0c16112f505ce0cf8a2082c300640b084ab003d05860cf89ea82a703340bc4151833e27ca0a5ca19033e270209ac3390d4e1ab4227412b803212ac00741238c2627fa086c161021a07ec1bb8d5a821b0e046a940f980322c72077c53b0329032e06586eb0dba2c32065cb4d0dca2c2a058c1e30c59024600c8a9e811b006450e407b80322b02038c6e507e9017e00c865280af18443078a7e80ab006459d404980322c1201cc019168d009e5a48019803206b40d381af037e009c01c88bd00b6232201cc027012200e40df8019035e069c00b804903fe2352024c0550092009c0df8019035e015c02d85a311f9015e00c81a7035e06fc01380910072015402488df0246015c46e81c7062e100c37040578122006402a8049060613c476c87fe80ab052c01381bf003206bc09a805b128501260138091007206fc00c81af034e06b40d088cf11ca25140a580170642015c095894f1222031c49e891b085a05ca013c091037e00640d781a70092238200cc0190356015200cc9a1034201540778071003213ec048838f00b60b840138b03095e2a0a013c091004e01c400c84fb03fa017c0e58a7480bf00640d0805501de0264038805b0046138c19080c700f605bc05e80ad0122032c14b808d00be14740f5408d8122009c0df8019150203e404681dd15bd01ee04880270d42068403d8a8b011a14745724071812206fc01c81f3034a278c00b89ef071e0b840a981a11902006427d80b10ffe201440487330ebe1e6c1018a03080e04340ea8db3094e05440eb82b700e1080e00c80b110121e6c04884fb093e04320f9c091037e23640a980191ca60c520ebc921034a28020a9c1a114160694495407183e60c5a00cc2031342052c04880190072005c0a98929156e101c314807115a60a5c02d8b0080e3024401c801902a60c840638a89002e2adc1c782e1125214942a0812b00be01c4733854b0f8a1f1c399875d04c2292415b81d68407068458781a1029627320ffc05b121507f6048849f009107ce5ef8235179507ae563808d14f9075e1508e9c81531ccc054407b8342024457d807b1571071e04c8413038d0756048849082a7054c49441cb8ad204320e3c51d0756071a0a5c091029506860d081af034a0e5c50341c9860216520e3cbdf09620ce41f5804c837f024400c41a18122006402a81a7037d015604880548063104c01840a3814627020c2cebd055e06120a6cb130b1902462a0814d01220e5c377845c82f310741df832d065e1e820b3c167161903b60068444812311d4589809108ea2c4c36d858c814b134c1fc4075874e0c643c9852e809300640248027121d01261cb81790072006403a8321018e012407680a5124103b60bc807500720c8406380490032029449e85a311f5029600c845b00ea00e40bc832102de03fc01184e3010a150435086f90132089402f838b0a3a03b40528063011a0aac02988ea82f30e5c22d8039003201d45898929129e0b3440b806f0f36246402f8283167204320a9c1a5035e28220a5cb13007104d649481a711c5048e46981a711f101d600c81a1119500e600c81230a8600e202ac019124d00e6091801900aa009c01c839711b6236446988d111aa13e4171840d0c26070c14e81c902f2238a01cc02700aa006412381230a82072c011816f026a147c2b78075007224144888eed121101d60918153048e01d4091814b02a6091c0ea81c71246251477788fc838f081424c81c708dd075647d861306bd072e01380550246006446d88d911ca234c46888d509f2184c1718303081a0a740e18cdb11c60726704803d079504d602f816f055604d40a980ff03960724482891111ea3bbc48441c9814a072475d81c319f6000c05a8e090df1072647688f311d201bc47340759266048c4988075126d071e199831b11f506fe1cb88e0814b240c47e88f9014a23da02ac019024601520d0c1ad124d0656366848e83231b342244187855209520b9c501037d059e22d857482c3125c0f54153880e06220a6c46d1769052e24a818881df04ec07741238276048a0a0c391032104de0a686d2825b1bc40fe408d8a42023208cc1830bde0e8a07ac2af02c903c6006815c81a713ac09b8a148153288c2b58a188033046400c8a86812b2bdc1968ae280330464054812d0032009c2a080d30d42058430a80f5012a03c4311843d030d) (q (ReplayFast.packedGroup 6 0x1912093c017003d015602a801f09520064129409585ea0d82045c1dd15ed013e28786f10a6e157c093803b0956013c503895d062206a402581330311013e29b803b0de2049c287855f025a2a1c4d08aed012a141c04586130aee15e40ce836b009e06243ce8ab5097a1cd42a38af6825b14dc01d86f1024e143c096855e826712dc039412d8346062425b807305f20d6201dc6f100760e340994095950e05ac0c686f10a6e143c4d0855f1dca049c1fd841715da067428383a70116184c2988189097a12dc1428af7025a02541418077083a305c15842b784fe29a215ac6210c46016403c8db0815302a43ba417b998605ec64e42a184fe0b6a08bc4db022d0a5e29981c0851f0dec150427f8bd20a8213dc37d054109c61bc82a084df1014150425b86ee0a8212cc373054109561b882a084830dbc150423d86d20a82118c367054108be1b282a084570e0c150418b82e2062a0e5c4b7039508961758566843b0be412d4205855208ba0ffc3031355020e04187dc83b70e540ed41038276040a015c2a9005503a628a80e8809f020c02740e78106039a03fc07f001d04ae29d812a8097012c00741fd810639fa0fdc0090679034606882351bfa04a4052824107ae08920f9c50d04a9077625282a0803b384400e86b683b7062425e872a83af126c279418b85ee09440c540678bc6019c29a8e16838f16242fe8330819b290c4b180cd145d051e0b28147031105b6150848b1c0a05b20e2c4ed09d211fc240828e8307060c086c10d07460a820dfca070dca288a0d9c2a10bea0432097c2a1025e1f4c0ed41ad8fea08c41a341ab869e0a82036c06d0541069e1d081b30541034e1ce80d3054105be0b682a0826f0cb415041338de22c4412c85b105a60c3428785370c3e033c65381370da611cc5f5412f825e33041c08cc2825f0df41bb8cc68237389c009801504fd045e271855e8187045c061811b08ce09e40318e9b0b0a04ca07cc535053e0c92061c729022e119c13c806306a6178c2f081b304f604bc061848b0a6a03e2099c1b3062d045e3c284670742045c13d84670742045c18b41318956006208bc4670365044607d815e81b7041c66940d185d20bcc0eb40ad882a0f84223826e80f301e453840918af63b5a016c7950059020e287800e80f329943288a3680b71f0c6b5405980b23a8c52e40598c22183c513402d94ba13344b540278d3200b2011c3431a4a034200cc091001e0e5c13880ad035e016c0b78059003206b4102802303fe009c11580db038e09cc0fe808503ba01e2013c1af07fa309414b81fd102207ec6eb801705e2071a011cd1b022e044411583fd056a07f200cc02309c60e5c02c81af0c220bcc0078271015a07cc01381bf02621aa4405877b0266346c041823d00320c72099c00f072e09c40d780db034d04c62808505043a06ac04c851c81b7036c00f4027872e003c13881310606009a098c16f035e1844179800f072e09c4056811702220b34370881107f6375c05b86a9026604c40e241f3801e0e5c13881af03520bc43ff8733059a0e5c02c816f001e09c405681af03e609cc08b811103560ad6099859284e714240458272830717bc0c185f48007180c00141b383660e041bf84c4805b1a6c065802c836706cc1c183711ae50aae37289cc85270a4c4ac81a913fd05860b0840112b2068c4cc42a184f60c5a14fc4d91c6507c637a812683db07b40f88d02853b2bb40d489b28537068c14ac1a912b90a4e0d1819d13310a36503819d134105ce0b989ca84e7183c1cc8272846316dc118428393822bfc0cf8a1884b739a45fb825a84d32f1c4ea425b9a6e0d146f383228453136c5de41e180ea10f20bccda71b8a05e46b741d589b620820e5c43b1d6906e67718017031101fe287807e835f003c01c40a5801e131a02fc6750149016600f800f00b209ec0d782710df2017c00b81cb0371069e0f981a7035a096c11441cb8c5207cc0d481ac835f06bc00786f904e209ec0b7805b036236341b8837306da36dc6e18e611b4906be0b78023090e003c37c827100b209ec23b8269008a07846ca83fb0832005c10882bf039606bc3de81d483c3016c26441b98c5206fa069c405086101661cb81b904f612ac00782710df2016406981e100bf09043108419080a368202cc4ab001e09c437c80e100b21a2c02f85f51b8d059e2ba8167160509ee25580f884c3158c1a8855c804f009c4d5425b8c220bcc17f829b19b5095620a855a8057087c0158d40818b0314794423785ce0f8a117c1871a2107ae6ec8b74821715dc5e240eb92ea18444da40b9895a27943088a1280f714f400680b8804f07ac024829f00f604ec11b81a90346042c046801701d602441178eef004d094e02482498216067c046424785d2336a00cc0190b15003e00c800e82030064080418980320622019c0190065016600c8058848300643dc423d8032314a11bc0190e7908d600c873684670064425422f80322cb2115c019159d08a600c8adc844b0064592421d80322cf2102c01915f906d600c81b48407006450241ff803224920fec01915d507ee00c8ab283e700644a441eb8032251a0ebc0191509075600c8a288397006453641c78032267a0dfc019139106be00c8966835b006458441ab80322cc20d3c0191545069624280e3097a0ecc0af40e981d2) (ReplayFast.packedGroup 6 0x389420f8ec4814317d43108059016102361568211040e023426c84ed0142203a052c191037a086c16282d903ee075a046c53508b20c9410c400b8262002c0468621014a0d8c05c80bc8143154437a8de10db208ec050815e817b17d409880b1854201fa052c621026217d405c8062811b0624003800b001e04c4232808d016217d4345803380660292058c2ad05f203b40d6403380660964115827b1a8d00ce0588033047a356a058cd49051e35ea052c0d11b0609ec6a7408d8362098c0af80cf025a0ab2044c22b051e358c6968cff03ca029203fcdab04aa3602006ce2700c20232005c007001e062420b800b0aee003403b839a801b002c2bb800f082e16b403b81a6801704c40078417001604641a58565001e0a7c15680e91d65002e0058009001a057c06b82ac80f315dc03bce171d160232039c01d04c501a63108131019602e4032cd89047a35b2031c0631aba08ac6b0406384f60a3c6d540418e96010202ec12313c5014e09880b8808301046ae82551a950106147823d1af900be06a87de802b09a40dd81ee800f031400781890262017426084bd00ca17d400380d30ab2154c00a8009001a057406f80e500820a84014801d1e52043a014c00f00e618840f0862300ae36ea00ac05d001e062426085f50262031425e8065000e034c2a985590a9a02d400a8029005e08341088f290dae06842bb8069039e1f7c16582da805f0624062800f00ba130425e80070bea04c403280d30ab2154c00a80290c4200bc34580cb00a602f2017c189018a003c02e84c1097a001c2fa813100ca034c2ac8553002a00a431080f701c21c140e78cdd002201640ca82a11a8634746e781b9011100a62fa8131001e019406980b3029a0a8400e8f290052397466e8063050a1a2c0178d83047a3592031c5fb0c5a01e403b40299c221adc16082c505f20384058821a803b160c2bb80cf0039005600784c10bea04c425e806501a6154c2ac854d016a009c00a820d0422018c10386d702ba1a2c034814d199e0a8417c807f1c22090c014802f18dd01a634582110bea18840d08069059602f602c802f000101a6103820d0bea04c4448818b04a20a846394015801e13042fa8131097a019406985530ab2153405980b5004e01a40ab87df054200540088cdd02ea073c06580798e0a03da00ac01300f2033c00a82cf05b20d6c28d4015838e005400983af091901e670886b7058e0be40f181f48023188402c81951b7d001e007818900ba13042fa8027097a03141f380110a9a15642a98e2704c600242c185770b02033c0e7801d0236337402c80068023003c0c4805d0982031417781310312003c062805d098212f403280bd07ce17d400781311c4e01843b78263002602dc2bb809d039e06e40088cdd0792068403c8178817b0624062805d001e130401384bd0a9e155405e406f946e29cc0378a3e817b389c0308263002602dc2c18581013a05c408d4065868a1d2c078405d8312058c0628131028e02f409c806300ca01740078189028e14440dc818501c603242fa83d1034e337405a8e090c42188c02c8079056a04146b440c9801e144420b839b00d701ac759405d801e058c0988147017a04e4031805d001a168405b84170bea032466e80f51cba095c11f8083033202e602b80eb0171032609882da818b003c0c481310a6a12dc07c80f501920fec20b80b5016617d40b18147023e0454062800b03ee0a5c2748117075a0c9436d817719ba086c16083111bc207a40d680fb029207743568204818b045408f8025096e051c06f80c483df080c4bd40c58bea03d416d8cdd018a033c0f781c1042a184c576819f142108564f5819f150d07064d9861312f506be2178483091205b2087ccdd05b5032600784b70a6a1d9c13080c9053e075434d831102c6051c0d78115021e17d45bb85ad016e0e6c10b84891cb103e60c4800f0372088400784b70a6a04c40b181471bda047c07280d70a6607dc07c83fb082e02d42fa81c109d2045c1d683250db605dc10d81bd06223784041826704ae33740ee820592ca25ec0c382039dde25b20eec2a10376274c52580a5049506ee0cf826913a23bbc4ef4177842a064422481bb0c5903e600784b7028e058c08f80d703ee05dc11080e50a6637b429a813104c2158c14f80f90d360c4477286db0436090c12886210d9a122c0ee817f05b609b46738a1500ae03ae0cf80ea83bb33744b48a2b14b609cc53841af82c6051c08680bd088506360d880d2805f00bc53441879332258c3098020825b093c0fe40eb92f6184c075405780ae2c2a093ca15033a068c4cd408b8536022a023c4bf008d0416138822f1b0104064cd81371331038607b859d050903460688241045e3592068cdad0462357a052c629149500be0178a3e812717d413f826f1b31023674380b680ab14dc6c34049808a32e408287608073143420a83210126056c759402b8bea09bc0d582a11ae5007e17c86990a1a105410f82a90056061c1028bb9008a0f7c1f086ad045100661fd84170259003e00f800f00320cac07082528033012409380190312068c046400f8072003c00c8202801f00e400780190201003e01c81af00aa140409380a5035e003c00c80b9046a091a01cc049024e003c02a80a500720634214800f04660342093c049024e0064124412d84fe))) (q (q (ReplayFast.packedGroup 6 0x3bac00980fb199e088c1448e24802705bc775812102c6009c29a850b08e2107c0a48ee905aa1b6c34282750dea3894357801303ae04f400a401d82420c241a3874b0af211c446b82d504ee3bac37a821b058a06b200dc00d0016003c00e810d007e027400d802102421d9c0884021803a002c006810d007e027404081a71d0e02bc1848cf10f0a086a00ec0b7001a002c007809f041e085c08681a7003a00840af84450e960d2c01b80788043003408681d3034e003c2b186db001604c407f812100ea01dc52380cf0042015c02e8465161a00a4016401d8156029c007876701b201441b180470a650036005800d003a3a1c057800f0ac60c242fa80251baa048418980370d9a072a012c5f5071216b401f84351e3e1d0404e401d801e00342fa80b7014e085c05580371baa00742d6802501b20d2a01bc47b06250076007800d0ac6002c2fa80b70156082404f810906121b6c09880751baa010c22280f301fe00742328b0d0052281c016c1930e72205c6d94029860e281a00ec2fd064e0072006c281001d002e007851100160034704801d801e0a04759400d801e144405a80af07660a940af8537044e342c11b8eb28017003c28881a50016105c035810c8017003c288817107a204340b780b501663bac0f482c305820b14164821b0a921dbc0098535038a17fa002c011000e003c0c484c1096e003405a85590aa617d401480050016061470481e90fbe1884161815b005a3ab410881a100ca0b2c02c4005831200440068029001e13042fa85530ab202cc05a84b7097a001c132813100ea007463f80730542291c0208005006e055c0ac85170202326c11e81ec808301046544005831e001439d81b4808308f4655403799a208f466a4029801e13042fa85530ab212f41e88141005100360078189097a13040088007001a002c01b804103b60d0c69285b71a0a00a2020c189001a003c25b84c1031a003c26085f4806f003c25b800b00ea05640ab811d097a13042fa803701a604bc1f3835d019a15dc0e68cdc806f003c25e84c1068637a469285b7016e00740078555096e3b9435f809105860b041078286803b003c26085f5005100360c480070022003c25e84c1001a00742aa85f501a60f441a18de91a4a16dc05b80370053003c25e84b7098204c41508028806f003c25b8ee50d7e024410781e6803b06240038011001a003c260801d0bea034a00ec00f096e12f426083d1068637a469280750b6e02dc1078217050a02440f386b903c2015c0d08dce801b003c0068511098212dc1f3801d02b6374c3d681e6803b003c26084b707ce1eb4145400d801e130425b800c8023062400382a9001e06e40088163028e37b4090811d003a00dc3c2821101ae03940d380bb0bae07440738053008210fc6ea4037806e003a00ec2a9001e058c0908ded003a00de20b825f036217d40b7401d8552003c0b1811d028e035c07281130242158c184853303ee39241a4821a8023062400382a9001e06e426084bd096e097c10f8131001e17d4013802d01a615642a982a100220844142806905f238a4615823d18210046184821f1c920074310801100a6066200ec0830096007419a402d86120f9c7498eac804705f40cf85031429002e0ab83b30fbd001e0c48007001600b401b804f001e143c25b84bd02b2130409882ad0bea0be4031802300e2059c50382a11aca33640c7825b196202cc6cd404f801e12dc25e8159098204c403a804f029501c61ac800e80c7003c3458beb0e0a1bc430f8e12809f003c28782f90046391c1488131009e018c511807113f1018e345819f136626ec4ca80a3026e036a01bc02d0312001c0058063006e183c02b813102e500de59981890016001c016803700c7003c25b84bd02b21304031808915fe291c56881070c4217d413f8cd681130a440cf89cb13760c042808153048d018e1488131008a25740988a21026227ac4fc82ff077501160988a06805b001c016800e80671dbc3d686d88017003c003800b005b06e4156400b800e003c0c4800b0a6a00cc20b8eb509ba137c022802d055a0c4472c806307363c5c0d3406386aa396c0af8587047500b600784171d6a143c02280530c4209ac27a84df0db60a7c14881310c4a1b4407780c30416085c1568239016e021c0168b0b012a1aa440387e5150e18fc2f28021030e09cc520402d8c4200b401085e500c61934123822d05fe0c044f040639c8e072418e8bd50ef100b672382d706020c741238777005a28b2022c00f082e0c4a019c00b001e0624022850f1d6a02d42328535000e0ab42fa822103020be40118063006607f432d824f049a05b40af8a8d092613a414b4033819e108c0d7803280c701140c4800b001e001c15681810a1e0be4011880f0db63ad405a8465052204c422c806302be339412781fd0c0a09f42fa83fb0262005468980890262003c7238461063a1de43f2801880c711640c482ad03020be401185f507f6047c0aa85491c4a033c0fe8063049a0054689808d038217d40cf807d142a05ec09b8a10811b17d40444015802a07744b140458016062402280530c42003c29a82610ece17d40d9807f02561d2c0cd8e2480ff01fc12c822b1af9011600780270c4202cc0058535000e062409885f5011a014c031804500420a8405080110aae1bd46f0812b014a) (ReplayFast.packedGroup 6 0xa4c0938261082e04dc1a687950fc600640034013802e00340078535002607640f9801b0a1e003c2b180010262003c20b808b0c42014c6da401b801a3abc0074017801e14d400686db03b20004098855f0a1e005c375828c802f00040988150802711c40074011800204c4146400d801e12d4005c00100da001a004c1a31431001e0008131148e068c4ed400584de380a001c1310006281c0008295000a04c40018a0713d6003c589803b14223bbc51140058262000c5038001144200145088505025206a44ae89db100e1d6409889eb0c22281c3758001001e0a8c123822d0572021c11287ed13e50016098800313d628843088a070dd6003c20a8005142a0024178895d002e02644f9800704de03f44ed4009826227ac3088a07100a201c3af87590012257400b832113e6031c0a289da801304c450381a9000100160988a07000210e44f980170529000e0008131000600141464007801e12ec0184005801e001c20a850d00062a1c0028b0b0c22000422d801701320c847598ab508722bdc05684470976042c1ef8263075200d4069400780062a1c0028b0b0c220004098800f15da1884003850b051a12a455a8a870276061452381030566070c67b400780062a1c0028b0b0c220004098800f15ee10e455a80070fda0a32003c00315ee10740028b0b0a0a2a1c30886950a5a05ac0438008800b000c296816b001e00144d08b131c1200ec5768015010e2c3434b800715ee107427f80099dee1e4c1b540078006003c00289a100762c34704808f010e2c4c00a8a93000212a40268ab5007a001c3a98763036e2b4400a80010276077c52382b319ce02ec66e4007950e04fc5234005833a0002001c1a3000304c4001800d037e002c00680090262003c0008007097a000c50a84c1000a143420a8eb5092e288c50389eb1432257434b83030c5236cc0ff81330a5606ac20e826f02d2140c408829100be190437f89f90c0a0e9410f821d07b9002e0018131144204c4000800f000e13040018009001a032c00286f512ba105411481f10a1a3ad44ed85f50092002c03382be801b003c002850d082a001c29b85610db63b9400481310002000c2608eb512ba0c44019800b0056286a005c07d04de00ac0f5861113cd00260078007000a10540044003801e001c00284150006002604d8099005e14cc05b40038012002c0078005082a001c0018ee50002002409984c104de143475a827f0bea007c345819f0146366a001c009001e000400384c1000609fc005c19f12d1000e004800f0002001c260826f00061b6c25e800b12f626ec4e585010c223764326400b833e00260078001000e130413780030db6001420a80091dca291c586827f0b31002600780010a9e1bd40078001000e1304002850d082a3ad40988311006600ac57f4003801e000400384c1000600241378001001e001c26085f5000a143420a85610a6e3ad40988d9d05420adc13f81b9162600e40374009801e000c002850d082a158429b80cb1626067c1554003948e003c0028415000e08a40248001098217d428685610a6e3ad4098827f001209bc0498d9d000618a406583e716062c4c0154009801e000400384c1000a105411480490bea08441378002800f249c0078005082a001c18088ff0012232c0dc832101322c4c12e890f12960a9c1f480dd016d00260cf80068003003c00080090009001e09888e08003001c098800111c1001e000892709de00060078005000e06e400784151b0e004c23e800d012e02bc02a8563053e0044005850d1d6a3acc00f845f03fa1a2c7288197003a067c0518001004210d400d8da3195a0fdc6bb401b8c66006c65a401d81fe1a2c0b38001003a00860bf8487004232c46e083ef1b350086317863b1b45007636d81a7086a17940b3868b161a18a402d824b00370fb46c54013801a003c02a84150ac60a7c00883db021a16a40c1401181d21bd2005c00b001b003c20a80b70412361c27384e50a1a3ad409880850156084c06b815f00f60be4759400b8262003c04380451c8e105402a85630db6003400580c70022008c4bd896103fe0a4414c8163024a2552008c00f082a158c36d8d870a3e0154098872d0e5e1ccc3bb801102c60494230831d053232844fe401185220aa4230831c8017003c20a85630db601542868eb50262057c0b281250522002a006ce4712a227444ef82cd03fe2044148872f02ca031c011400b88c202a418e4007801e001428684151d6a001c0fd800b0642026406a85330b25002e003800f082a07542868eb30016003419d86191971002e007850d082a3ad40fd8d8709ce13942b1859304021acc005400d801e143420a8563000e0a7c0ea8eb3026a3ad40fd80af001a058c0af82ad199e00440d3878519e2385c23487fa80233c5478f8e7d0ff5003609282ad02860592005c209042614cc16f80bf0182057a004c4150ac6015458986f4800f17d4007850d082a3ad40d38eeb036201840b1801d05590016098800f0312001c00880050016003400d84170166004c03a8009002a0084775801c804305bc3fa807e803b1eb43b781b10ff5002618480091c4e05bc2228043028e09e400e801500fd00762d98ef503f10056543861315d9004e090815f00260024021816f1dd638942a486850ff5004e090815f055e0c241fd801d02de)) (q (ReplayFast.packedGroup 2 0x157420b800a800b00340078535000e361c0024007801a003c29a8ee70549001600081310526001c00880010352003c00986f10a6a0004098897b0c26068c122800512c1001e0008131000e005c27f8126800f001c00a8017853a000200ac0010c2625ec0d48014800f003c00986f1002e003429a80010262) (ReplayFast.packedGroup 1 0x28003000204c40048afe800b0034000813b0262003c0098005000e143428885570c42014c0b0814f1b25001e0078535001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25398 : (runProg 6 (evenMask 217) (s25398,get4 s25398 0) p25398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h4 h16 h39 h56 h60 h68 h72 h80 h87 h88 h96 h103 h120 h124
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u88 (R u87 (R u72 Z1230 72) 87) 88)
  have u84 := (R u88 (R u87 (R u72 Z1233 72) 87) 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25398 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1118 u24 24),(R Z5261 u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6528,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z226 65),(R Z4364 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1403,(R (R Z5457 u86 86) u96 96),Z1403,Z1403⟩,⟨Z2230,Z6684,Z2230,Z2230⟩,Z3042⟩,⟨⟨Z522,(R Z4964 u86 86),Z522,Z522⟩,⟨(R u29 Z1556 29),(R Z5741 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2335 45),Z7531,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3318⟩,⟨⟨Z715,Z5115,Z715,Z715⟩,⟨(R u4 Z1837 4),Z6156,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u113 Z2511 113),Z7782,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4058 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1286 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z6566,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z2784 u86 86) u120 120)⟩,⟨⟨(R u39 Z315 39),Z4614,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1427,(R Z5501 u86 86),Z1427,Z1427⟩,⟨Z2253,Z7029,Z2253,Z2253⟩,Z3158⟩,⟨⟨Z548,(R Z5005 u96 96),Z548,Z548⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5786 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2383 45),Z7578,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3382⟩,⟨⟨(R u16 Z781 16),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1869 u68 68),Z6244,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u49 Z2528 49),Z7811,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4178 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1342,(R (R Z5364 u84 84) u96 96),Z1342,Z1342⟩,⟨Z2174,Z6606,Z2174,Z2174⟩,(R u56 (R Z2864 u24 24) 56)⟩,⟨⟨(R u65 Z446 65),Z4909,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1484 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2286,Z7249,Z2286,Z2286⟩,Z3211⟩,⟨⟨(R u16 (R u4 Z570 4) 16),(R (R Z5044 u60 60) u124 124),(R u16 (R u4 Z570 4) 16),(R u16 (R u4 Z570 4) 16)⟩,⟨Z1756,Z5852,Z1756,Z1756⟩,⟨Z2435,Z7725,Z2435,Z2435⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5180 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1945,Z6372,Z1945,Z1945⟩,⟨(R u49 Z2577 49),Z7838,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4270 u84 84) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1358,(R Z5397 u84 84),Z1358,Z1358⟩,⟨Z2199,Z6651,Z2199,Z2199⟩,(R Z2993 u124 124)⟩,⟨⟨Z497,(R (R Z4934 u60 60) u124 124),Z497,Z497⟩,⟨Z1500,(R Z5711 u96 96),Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z7493,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3268⟩,⟨⟨(R Z615 u68 68),Z5072,(R Z615 u68 68),(R Z615 u68 68)⟩,⟨Z1818,Z6080,Z1818,Z1818⟩,⟨(R Z2485 u80 80),Z7754,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3570⟩,⟨⟨Z982,(R Z5210 u86 86),Z982,Z982⟩,⟨Z1973,Z6432,Z1973,Z1973⟩,(R u113 Z2616 113),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z5266 u96 96),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2041,Z6536,Z2041,Z2041⟩,(R u56 Z2737 56)⟩,⟨⟨Z256,Z4474,Z256,Z256⟩,⟨Z1409,(R (R Z5462 u86 86) u96 96),Z1409,Z1409⟩,⟨Z2235,Z6692,Z2235,Z2235⟩,(R Z3047 u124 124)⟩,⟨⟨Z533,Z4982,Z533,Z533⟩,⟨(R u93 (R u87 Z1590 87) 93),(R Z5746 u96 96),(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨(R u45 Z2339 45),Z7541,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3331⟩,⟨⟨(R Z721 u80 80),Z5122,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1847,Z6192,Z1847,Z1847⟩,⟨(R u113 Z2515 113),Z7790,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4096,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1316,(R (R Z5322 u84 84) u86 86),Z1316,Z1316⟩,⟨Z2136,Z6576,Z2136,Z2136⟩,(R u56 (R u39 Z2795 39) 56)⟩,⟨⟨(R u72 Z331 72),Z4656,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1442,(R (R Z5595 u60 60) u124 124),Z1442,Z1442⟩,⟨(R Z2266 u60 60),Z7131,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3182⟩,⟨⟨Z556,(R Z5010 u96 96),Z556,Z556⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5801,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7585,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3427⟩,⟨⟨(R u16 Z789 16),(R (R Z5154 u60 60) u124 124),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u109 Z1905 109),Z6274,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2549 113),Z7817,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3716⟩⟩,⟨⟨⟨Z88,(R Z4196 u86 86),Z88,Z88⟩,⟨Z1346,(R (R Z5371 u84 84) u96 96),Z1346,Z1346⟩,⟨Z2178,Z6616,Z2178,Z2178⟩,(R u113 Z2921 113)⟩,⟨⟨Z469,Z4915,Z469,Z469⟩,⟨(R u93 Z1488 93),(R Z5654 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2293 u124 124),Z7277,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3235⟩,⟨⟨(R u4 Z579 4),Z5050,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1762,(R (R Z5867 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u16 Z2454 16),Z7735,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3500⟩,⟨⟨Z929,Z5186,Z929,Z929⟩,⟨Z1950,Z6400,Z1950,Z1950⟩,⟨(R u49 Z2588 49),Z7844,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3761⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4280 u84 84),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1369,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1369,Z1369⟩,⟨Z2209,Z6658,Z2209,Z2209⟩,Z2997⟩,⟨⟨Z501,(R (R Z4941 u84 84) u96 96),Z501,Z501⟩,⟨(R u29 Z1504 29),(R Z5719 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z7498,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u56 Z3278 56)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5085 u60 60) u84 84) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u4 Z1822 4),Z6092,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u49 Z2492 49),Z7760,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3582⟩,⟨⟨Z998,(R Z5217 u86 86),Z998,Z998⟩,⟨(R u39 Z1978 39),Z6496,(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u56 Z2647 56),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z5282 u60 60) u124 124),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2067,Z6546,Z2067,Z2067⟩,(R u56 Z2749 56)⟩,⟨⟨(R u72 Z277 72),(R Z4536 u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1413,(R (R (R Z5470 u60 60) u86 86) u124 124),Z1413,Z1413⟩,⟨Z2239,Z6706,Z2239,Z2239⟩,Z3051⟩,⟨⟨Z539,Z4990,Z539,Z539⟩,⟨(R u93 (R u87 Z1594 87) 93),(R (R Z5758 u60 60) u124 124),(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R u109 Z2359 109),Z7545,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3339⟩,⟨⟨(R u16 Z732 16),Z5129,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1855,Z6208,Z1855,Z1855⟩,⟨(R u113 Z2519 113),Z7797,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4122,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1327,(R Z5342 u84 84),Z1327,Z1327⟩,⟨Z2151,Z6584,Z2151,Z2151⟩,(R u56 Z2842 56)⟩,⟨⟨(R u72 Z383 72),(R (R Z4700 u60 60) u124 124),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R Z5602 u96 96),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨Z2270,Z7161,Z2270,Z2270⟩,Z3198⟩,⟨⟨Z560,Z5022,Z560,Z560⟩,⟨Z1730,Z5810,Z1730,Z1730⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7612,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3455⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5160,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1924,Z6292,Z1924,Z1924⟩,⟨(R u113 Z2553 113),Z7824,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4228,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1350,(R Z5376 u84 84),Z1350,Z1350⟩,⟨Z2184,Z6632,Z2184,Z2184⟩,Z2965⟩,⟨⟨Z481,(R Z4921 u84 84),Z481,Z481⟩,⟨(R u93 Z1492 93),(R (R (R Z5660 u60 60) u96 96) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),Z7356,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3246⟩,⟨⟨(R u16 Z584 16),(R Z5057 u84 84),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1789,Z5902,Z1789,Z1789⟩,⟨Z2469,Z7740,Z2469,Z2469⟩,Z3512⟩,⟨⟨(R Z933 u84 84),(R (R Z5193 u84 84) u86 86),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1961,Z6414,Z1961,Z1961⟩,⟨(R u113 Z2602 113),Z7851,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3765⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u8 8),(R Z4318 u86 86),(R (R u4 Z163 4) u8 8),(R (R u4 Z163 4) u8 8)⟩,⟨Z1388,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1388,Z1388⟩,⟨Z2217,Z6668,Z2217,Z2217⟩,Z3012⟩,⟨⟨Z505,(R (R (R Z4949 u60 60) u84 84) u124 124),Z505,Z505⟩,⟨(R u29 Z1508 29),(R Z5724 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z7514,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3293⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5091 u86 86) u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u4 Z1827 4),Z6126,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u49 Z2497 49),Z7769,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3591⟩,⟨⟨(R u4 Z1009 4),Z5242,(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨(R u39 Z1989 39),Z6508,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R (R Z2677 u84 84) u120 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1193 87),(R (R Z5300 u60 60) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6552,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z2777⟩,⟨⟨(R u72 Z288 72),(R Z4548 u96 96),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1418,(R (R (R Z5478 u60 60) u86 86) u124 124),Z1418,Z1418⟩,⟨Z2243,Z6951,Z2243,Z2243⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z544,Z5000,Z544,Z544⟩,⟨(R u16 Z1622 16),Z5773,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u109 Z2363 109),Z7556,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3355⟩,⟨⟨(R Z773 u80 80),(R Z5139 u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1865,Z6220,Z1865,Z1865⟩,⟨(R u49 Z2524 49),Z7804,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4146 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1335,(R Z5353 u84 84),Z1335,Z1335⟩,⟨Z2159,Z6596,Z2159,Z2159⟩,(R u56 Z2851 56)⟩,⟨⟨Z406,(R (R Z4726 u60 60) u124 124),Z406,Z406⟩,⟨(R u29 Z1474 29),(R Z5607 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2277,Z7207,Z2277,Z2277⟩,Z3206⟩,⟨⟨Z564,(R (R Z5039 u60 60) u124 124),Z564,Z564⟩,⟨Z1749,Z5841,Z1749,Z1749⟩,⟨(R u109 Z2412 109),Z7626,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5172,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1935,Z6366,Z1935,Z1935⟩,⟨(R u113 Z2557 113),Z7832,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4244 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1354,(R Z5383 u84 84),Z1354,Z1354⟩,⟨Z2188,Z6644,Z2188,Z2188⟩,Z2979⟩,⟨⟨Z489,(R Z4926 u96 96),Z489,Z489⟩,⟨(R u93 Z1496 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z7386,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3263⟩,⟨⟨Z601,Z5064,Z601,Z601⟩,⟨(R Z1813 u103 103),Z6036,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2478,Z7747,Z2478,Z2478⟩,Z3531⟩,⟨⟨(R Z959 u23 23),(R Z5203 u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1967,Z6424,Z1967,Z1967⟩,(R u113 Z2612 113),Z3797⟩⟩,⟨⟨⟨(R (R u4 Z167 4) u8 8),(R Z4336 u86 86),(R (R u4 Z167 4) u8 8),(R (R u4 Z167 4) u8 8)⟩,⟨Z1394,(R Z5438 u86 86),Z1394,Z1394⟩,⟨Z2223,Z6676,Z2223,Z2223⟩,(R Z3022 u60 60)⟩,⟨⟨Z509,(R (R Z4955 u86 86) u96 96),Z509,Z509⟩,⟨(R u93 Z1533 93),(R Z5736 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2331 45),Z7519,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z671,(R Z5097 u86 86),Z671,Z671⟩,⟨Z1832,Z6146,Z1832,Z1832⟩,⟨(R u113 Z2507 113),Z7775,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3617⟩,⟨⟨(R u93 (R u87 Z1083 87) 93),(R (R Z5255 u60 60) u124 124),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u39 Z1998 39),Z6516,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u49 Z2682 49),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1119 u24 24),(R Z5262 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z2035 39),Z6532,(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2731⟩,⟨⟨(R u65 Z227 65),Z4444,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1406,(R (R Z5458 u86 86) u96 96),Z1406,Z1406⟩,⟨Z2231,Z6685,Z2231,Z2231⟩,Z3044⟩,⟨⟨Z524,(R Z4965 u86 86),Z524,Z524⟩,⟨(R u29 Z1557 29),(R Z5742 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2336 45),Z7533,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3319⟩,⟨⟨(R Z718 u80 80),Z5117,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u4 Z1838 4),Z6160,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u113 Z2512 113),Z7785,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4078 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1292 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z6568,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z2786 u86 86) u120 120)⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4616,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1430,(R Z5502 u86 86),Z1430,Z1430⟩,⟨Z2255,Z7033,Z2255,Z2255⟩,Z3169⟩,⟨⟨Z550,(R Z5006 u96 96),Z550,Z550⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5787 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7581,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3384⟩,⟨⟨(R u16 Z783 16),(R Z5146 u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1870 u68 68),Z6252,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u49 Z2530 49),Z7813,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4180 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1343,(R (R Z5366 u84 84) u96 96),Z1343,Z1343⟩,⟨Z2175,Z6608,Z2175,Z2175⟩,(R u56 (R Z2865 u24 24) 56)⟩,⟨⟨(R u65 Z447 65),(R Z4910 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1485 93),Z5645,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2289 u124 124),Z7251,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3216⟩,⟨⟨(R u4 Z573 4),Z5045,(R u4 Z573 4),(R u4 Z573 4)⟩,⟨Z1759,(R (R Z5854 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u16 Z2444 16),Z7726,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3493⟩,⟨⟨Z894,Z5181,Z894,Z894⟩,⟨Z1946,Z6378,Z1946,Z1946⟩,⟨(R u49 Z2578 49),Z7839,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4273 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1359,(R Z5398 u84 84),Z1359,Z1359⟩,⟨Z2203,Z6652,Z2203,Z2203⟩,(R Z2994 u124 124)⟩,⟨⟨Z498,Z4935,Z498,Z498⟩,⟨(R u29 Z1501 29),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z7494,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u56 Z3272 56)⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R Z5077 u84 84) u96 96),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨Z1819,Z6082,Z1819,Z1819⟩,⟨(R Z2486 u80 80),Z7755,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3572⟩,⟨⟨(R Z986 u84 84),(R (R Z5211 u86 86) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1974,Z6436,Z1974,Z1974⟩,(R u113 Z2617 113),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z5267 u96 96),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u56 Z2042 56),Z6538,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z2742⟩,⟨⟨Z267,(R (R Z4503 u60 60) u124 124),Z267,Z267⟩,⟨Z1410,(R (R Z5463 u86 86) u96 96),Z1410,Z1410⟩,⟨Z2236,Z6696,Z2236,Z2236⟩,(R Z3048 u124 124)⟩,⟨⟨Z534,Z4985,Z534,Z534⟩,⟨(R u93 Z1591 93),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2356 109),Z7542,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3333⟩,⟨⟨Z722,(R (R Z5124 u60 60) u124 124),Z722,Z722⟩,⟨Z1849,Z6196,Z1849,Z1849⟩,⟨(R u113 Z2516 113),Z7792,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4104,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1321,(R (R (R (R Z5324 u60 60) u84 84) u86 86) u124 124),Z1321,Z1321⟩,⟨Z2138,Z6578,Z2138,Z2138⟩,(R u87 Z2831 87)⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R (R Z4664 u60 60) u124 124),(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨(R (R Z1460 u84 84) u96 96),Z5597,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R Z2267 u60 60),Z7139,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3183⟩,⟨⟨Z557,(R Z5011 u96 96),Z557,Z557⟩,⟨Z1712,(R (R Z5804 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u45 Z2394 45),Z7587,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3430⟩,⟨⟨(R u16 Z790 16),Z5156,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u109 Z1906 109),Z6276,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2550 113),Z7818,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4210 u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1347,(R (R Z5372 u84 84) u96 96),Z1347,Z1347⟩,⟨Z2180,Z6620,Z2180,Z2180⟩,(R u113 Z2927 113)⟩,⟨⟨Z475,(R (R Z4918 u60 60) u124 124),Z475,Z475⟩,⟨(R u93 Z1489 93),(R Z5656 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),Z7285,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3237⟩,⟨⟨(R u4 Z580 4),(R (R Z5054 u60 60) u124 124),(R u4 Z580 4),(R u4 Z580 4)⟩,⟨Z1763,Z5868,Z1763,Z1763⟩,⟨Z2456,Z7736,Z2456,Z2456⟩,Z3503⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R Z5190 u60 60) u124 124),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1951,Z6406,Z1951,Z1951⟩,⟨(R u49 Z2589 49),Z7845,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4294 u84 84),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1370,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1370,Z1370⟩,⟨Z2210,Z6660,Z2210,Z2210⟩,(R Z2998 u124 124)⟩,⟨⟨Z502,(R Z4942 u84 84),Z502,Z502⟩,⟨(R u29 Z1505 29),(R Z5720 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z7500,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u56 Z3279 56)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5086 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1824,Z6100,Z1824,Z1824⟩,⟨(R u49 Z2493 49),Z7761,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3585⟩,⟨⟨(R u4 Z999 4),(R (R (R Z5219 u60 60) u86 86) u124 124),(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R u39 Z1983 39),Z6498,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R Z2652 u60 60),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),Z5283,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u72 Z2069 72),Z6548,(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R u56 Z2750 56)⟩,⟨⟨Z282,(R (R (R Z4542 u60 60) u96 96) u124 124),Z282,Z282⟩,⟨Z1414,(R Z5471 u86 86),Z1414,Z1414⟩,⟨Z2240,Z6708,Z2240,Z2240⟩,Z3105⟩,⟨⟨Z541,(R Z4991 u96 96),Z541,Z541⟩,⟨(R u93 Z1595 93),Z5759,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2360 109),Z7546,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3351⟩,⟨⟨Z750,Z5131,Z750,Z750⟩,⟨Z1856,Z6212,Z1856,Z1856⟩,⟨(R u113 Z2521 113),Z7798,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4124,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1328,(R Z5345 u84 84),Z1328,Z1328⟩,⟨Z2152,Z6586,Z2152,Z2152⟩,(R u56 Z2843 56)⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4702,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R Z5603 u96 96),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨Z2272,Z7165,Z2272,Z2272⟩,Z3199⟩,⟨⟨Z561,Z5023,Z561,Z561⟩,⟨Z1734,(R (R Z5814 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u45 Z2398 45),Z7618,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3456⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z5162 u60 60) u124 124),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1925,Z6350,Z1925,Z1925⟩,⟨(R u113 Z2554 113),Z7825,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4234,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1351,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1351,Z1351⟩,⟨Z2185,Z6634,Z2185,Z2185⟩,(R Z2969 u60 60)⟩,⟨⟨Z483,(R Z4922 u86 86),Z483,Z483⟩,⟨(R u93 Z1493 93),(R Z5661 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z7360,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3258⟩,⟨⟨(R u4 Z585 4),(R Z5058 u86 86),(R u4 Z585 4),(R u4 Z585 4)⟩,⟨Z1799,Z5926,Z1799,Z1799⟩,⟨Z2472,Z7741,Z2472,Z2472⟩,Z3527⟩,⟨⟨(R Z934 u86 86),(R (R Z5197 u84 84) u96 96),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1962,Z6416,Z1962,Z1962⟩,(R u113 Z2603 113),Z3767⟩⟩,⟨⟨⟨(R (R u4 Z164 4) u8 8),(R (R Z4326 u86 86) u96 96),(R (R u4 Z164 4) u8 8),(R (R u4 Z164 4) u8 8)⟩,⟨Z1389,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1389,Z1389⟩,⟨Z2218,Z6670,Z2218,Z2218⟩,Z3015⟩,⟨⟨Z506,(R Z4951 u84 84),Z506,Z506⟩,⟨(R u29 Z1509 29),(R Z5732 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),Z7515,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5092 u86 86),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u4 Z1828 4),Z6132,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u49 Z2498 49),Z7770,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3613⟩,⟨⟨(R Z1011 u24 24),(R (R Z5244 u60 60) u124 124),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u39 Z1990 39),Z6510,(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R (R Z2678 u84 84) u124 124),Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4050,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1200 87),Z5301,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2083,Z6556,Z2083,Z2083⟩,(R Z2781 u120 120)⟩,⟨⟨Z291,(R (R Z4580 u60 60) u124 124),Z291,Z291⟩,⟨Z1419,(R Z5489 u86 86),Z1419,Z1419⟩,⟨Z2246,Z6986,Z2246,Z2246⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z545,Z5001,Z545,Z545⟩,⟨(R u16 Z1625 16),(R (R Z5776 u60 60) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2364 109),Z7559,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3357⟩,⟨⟨(R Z774 u80 80),(R Z5141 u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1866 u68 68),Z6230,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u49 Z2525 49),Z7806,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4148 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1336,(R Z5357 u84 84),Z1336,Z1336⟩,⟨Z2165,Z6598,Z2165,Z2165⟩,(R u56 Z2852 56)⟩,⟨⟨(R u1 Z408 1),(R (R Z4728 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1475 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2279,Z7241,Z2279,Z2279⟩,Z3207⟩,⟨⟨Z565,Z5040,Z565,Z565⟩,⟨Z1750,(R (R Z5844 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u109 Z2420 109),Z7691,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3469⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5175 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1936,Z6369,Z1936,Z1936⟩,⟨(R u113 Z2558 113),Z7834,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4246,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1355,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1355,Z1355⟩,⟨Z2189,Z6648,Z2189,Z2189⟩,Z2990⟩,⟨⟨Z491,Z4928,Z491,Z491⟩,⟨(R u93 Z1497 93),(R (R Z5699 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z7390,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3264⟩,⟨⟨Z607,Z5068,Z607,Z607⟩,⟨(R Z1814 u103 103),Z6046,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2482,Z7748,Z2482,Z2482⟩,Z3534⟩,⟨⟨Z960,(R (R (R Z5205 u60 60) u84 84) u124 124),Z960,Z960⟩,⟨Z1969,Z6426,Z1969,Z1969⟩,(R u113 Z2613 113),Z3799⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4350 u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1395,(R Z5441 u86 86),Z1395,Z1395⟩,⟨Z2224,Z6678,Z2224,Z2224⟩,(R Z3023 u60 60)⟩,⟨⟨Z510,(R Z4959 u86 86),Z510,Z510⟩,⟨(R u93 Z1536 93),(R Z5737 u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2332 45),Z7521,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨(R u16 Z682 16),(R (R (R Z5099 u60 60) u86 86) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u4 Z1833 4),Z6148,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u113 Z2508 113),Z7776,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3619⟩,⟨⟨(R u93 Z1088 93),Z5256,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2030,Z6518,Z2030,Z2030⟩,(R u113 Z2708 113),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1121 u24 24),(R Z5263 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6534,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,Z2734⟩,⟨⟨Z244,(R (R Z4458 u60 60) u124 124),Z244,Z244⟩,⟨Z1407,(R (R Z5459 u86 86) u96 96),Z1407,Z1407⟩,⟨Z2232,Z6687,Z2232,Z2232⟩,Z3045⟩,⟨⟨Z528,(R Z4980 u96 96),Z528,Z528⟩,⟨(R u29 Z1566 29),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),Z7539,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3320⟩,⟨⟨(R Z719 u80 80),Z5118,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1845,Z6170,Z1845,Z1845⟩,⟨(R u113 Z2513 113),Z7786,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4080 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1307,(R (R Z5317 u84 84) u86 86),Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z6570,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2787⟩,⟨⟨(R u72 Z328 72),Z4620,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1437 u60 60),(R Z5587 u96 96),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2257,Z7087,Z2257,Z2257⟩,Z3180⟩,⟨⟨Z551,(R Z5007 u96 96),Z551,Z551⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5797,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2385 45),Z7582,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3413⟩,⟨⟨(R u16 Z784 16),(R Z5147 u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1871,Z6270,Z1871,Z1871⟩,⟨(R u49 Z2531 49),Z7814,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4190 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1344,(R (R Z5368 u84 84) u96 96),Z1344,Z1344⟩,⟨Z2176,Z6610,Z2176,Z2176⟩,(R u56 (R Z2866 u24 24) 56)⟩,⟨⟨Z455,Z4912,Z455,Z455⟩,⟨(R u93 Z1486 93),Z5646,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2291 u124 124),Z7257,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3232⟩,⟨⟨(R u4 Z574 4),Z5046,(R u4 Z574 4),(R u4 Z574 4)⟩,⟨Z1760,Z5856,Z1760,Z1760⟩,⟨(R u16 Z2450 16),Z7733,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3495⟩,⟨⟨Z906,Z5182,Z906,Z906⟩,⟨Z1947,Z6382,Z1947,Z1947⟩,⟨(R u49 Z2579 49),Z7841,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4276 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1360,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1360,Z1360⟩,⟨Z2204,Z6654,Z2204,Z2204⟩,(R Z2995 u124 124)⟩,⟨⟨Z499,Z4936,Z499,Z499⟩,⟨(R u29 Z1502 29),(R Z5716 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z7495,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u56 Z3273 56)⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R Z5079 u84 84),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨Z1820,Z6084,Z1820,Z1820⟩,⟨(R Z2487 u80 80),Z7757,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3575⟩,⟨⟨(R u4 Z992 4),(R Z5213 u86 86),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1975,Z6440,Z1975,Z1975⟩,Z2628,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z5274 u60 60) u124 124),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u56 Z2044 56),Z6540,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z2743⟩,⟨⟨(R Z269 u8 8),(R (R Z4504 u60 60) u124 124),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1411,(R Z5464 u86 86),Z1411,Z1411⟩,⟨Z2237,Z6700,Z2237,Z2237⟩,(R Z3049 u124 124)⟩,⟨⟨Z536,Z4986,Z536,Z536⟩,⟨(R u93 Z1592 93),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2357 109),Z7543,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3335⟩,⟨⟨Z724,Z5126,Z724,Z724⟩,⟨Z1850,Z6200,Z1850,Z1850⟩,⟨(R u113 Z2517 113),Z7793,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4110 u60 60) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1322,(R (R Z5325 u84 84) u86 86),Z1322,Z1322⟩,⟨Z2145,Z6580,Z2145,Z2145⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨(R u87 (R u72 Z334 72) 87),(R (R Z4684 u60 60) u124 124),(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z5599 u96 96),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R Z2268 u60 60),Z7150,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3195⟩,⟨⟨Z558,Z5014,Z558,Z558⟩,⟨Z1723,(R (R Z5808 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u45 Z2395 45),Z7591,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3451⟩,⟨⟨(R u16 Z793 16),Z5158,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u109 Z1917 109),Z6280,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2551 113),Z7821,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4212 u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1348,(R Z5373 u84 84),Z1348,Z1348⟩,⟨Z2182,Z6624,Z2182,Z2182⟩,(R u113 Z2933 113)⟩,⟨⟨Z478,Z4919,Z478,Z478⟩,⟨(R u93 Z1490 93),(R Z5657 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2301 45),Z7312,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3242⟩,⟨⟨(R u16 (R u4 Z582 4) 16),(R (R Z5055 u60 60) u124 124),(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨Z1765,(R (R Z5872 u60 60) u124 124),Z1765,Z1765⟩,⟨Z2466,Z7737,Z2466,Z2466⟩,Z3505⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (R Z5191 u60 60) u124 124),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1956,Z6408,Z1956,Z1956⟩,⟨(R u49 Z2590 49),Z7846,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z161 4),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1380,(R Z5410 u84 84),Z1380,Z1380⟩,⟨Z2211,Z6664,Z2211,Z2211⟩,Z2999⟩,⟨⟨Z503,(R Z4946 u84 84),Z503,Z503⟩,⟨(R u29 Z1506 29),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z7512,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3280⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5087 u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u4 Z1825 4),Z6102,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u49 Z2494 49),Z7762,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3586⟩,⟨⟨(R u4 Z1003 4),(R Z5220 u86 86),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u39 Z1984 39),Z6500,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R (R Z2675 u120 120) u124 124),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R Z5295 u60 60) u124 124),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u72 Z2071 72),Z6550,(R u72 Z2071 72),(R u72 Z2071 72)⟩,Z2754⟩,⟨⟨(R u72 Z284 72),(R (R (R Z4544 u60 60) u96 96) u124 124),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1415,(R Z5472 u86 86),Z1415,Z1415⟩,⟨Z2241,Z6712,Z2241,Z2241⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z542,Z4997,Z542,Z542⟩,⟨(R u16 Z1612 16),(R (R Z5771 u60 60) u124 124),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u109 Z2361 109),Z7552,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3352⟩,⟨⟨(R Z771 u80 80),(R (R Z5135 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1858,Z6214,Z1858,Z1858⟩,⟨Z2522,Z7802,Z2522,Z2522⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4126 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1330,(R Z5347 u84 84),Z1330,Z1330⟩,⟨Z2156,Z6588,Z2156,Z2156⟩,(R u56 Z2845 56)⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R Z4722 u60 60) u124 124),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u29 Z1470 29),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2273,Z7168,Z2273,Z2273⟩,Z3202⟩,⟨⟨Z562,(R (R Z5026 u60 60) u124 124),Z562,Z562⟩,⟨Z1735,(R (R Z5815 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u109 Z2409 109),Z7622,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3458⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z5163,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1930,Z6358,Z1930,Z1930⟩,⟨(R u113 Z2555 113),Z7826,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4236,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1352,(R Z5380 u84 84),Z1352,Z1352⟩,⟨Z2186,Z6636,Z2186,Z2186⟩,(R Z2970 u60 60)⟩,⟨⟨Z486,Z4924,Z486,Z486⟩,⟨(R u93 Z1494 93),(R Z5662 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2312 45),Z7364,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3260⟩,⟨⟨Z594,Z5061,Z594,Z594⟩,⟨Z1800,Z5935,Z1800,Z1800⟩,⟨Z2473,Z7742,Z2473,Z2473⟩,Z3528⟩,⟨⟨Z936,(R Z5199 u84 84),Z936,Z936⟩,⟨Z1963,Z6418,Z1963,Z1963⟩,(R u113 Z2604 113),Z3793⟩⟩,⟨⟨⟨(R u4 Z165 4),(R (R Z4328 u86 86) u96 96),(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1390,(R (R Z5432 u86 86) u96 96),Z1390,Z1390⟩,⟨Z2219,Z6672,Z2219,Z2219⟩,Z3018⟩,⟨⟨Z507,(R Z4953 u86 86),Z507,Z507⟩,⟨(R u29 Z1510 29),(R Z5733 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,Z7516,Z2329,Z2329⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5093 u86 86),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1830,Z6134,Z1830,Z1830⟩,⟨(R u49 Z2505 49),Z7771,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3614⟩,⟨⟨Z1042,Z5245,Z1042,Z1042⟩,⟨(R u39 Z1995 39),Z6512,(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4052,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1255 29),(R (R Z5304 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z6560,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z2782 u86 86) u120 120)⟩,⟨⟨(R Z298 u86 86),Z4596,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1424,(R Z5494 u86 86),Z1424,Z1424⟩,⟨Z2247,Z6995,Z2247,Z2247⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z546,(R Z5002 u96 96),Z546,Z546⟩,⟨(R Z1628 u24 24),(R (R Z5780 u60 60) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u109 Z2365 109),Z7560,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3359⟩,⟨⟨(R u16 Z778 16),(R Z5142 u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1867 u68 68),Z6232,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2526 49),Z7807,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4164,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1337,(R Z5358 u84 84),Z1337,Z1337⟩,⟨Z2166,Z6600,Z2166,Z2166⟩,(R u56 Z2857 56)⟩,⟨⟨(R u65 Z434 65),Z4904,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1477 29),Z5623,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2281,Z7242,Z2281,Z2281⟩,Z3208⟩,⟨⟨(R u4 Z567 4),Z5041,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1751,Z5846,Z1751,Z1751⟩,⟨(R u109 Z2421 109),Z7718,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3471⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5176,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1937,Z6370,Z1937,Z1937⟩,⟨Z2575,Z7835,Z2575,Z2575⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4248,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1356,(R Z5388 u84 84),Z1356,Z1356⟩,⟨Z2197,Z6649,Z2197,Z2197⟩,Z2991⟩,⟨⟨Z492,Z4930,Z492,Z492⟩,⟨(R u93 Z1498 93),Z5701,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z7490,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u56 Z3266 56)⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z5070 u60 60) u124 124),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1815,Z6062,Z1815,Z1815⟩,⟨(R Z2483 u80 80),Z7749,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3564⟩,⟨⟨(R Z962 u23 23),(R Z5206 u84 84),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1971,Z6428,Z1971,Z1971⟩,(R u113 Z2614 113),Z3800⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z4358 u60 60) u86 86) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1396,(R (R Z5443 u86 86) u96 96),Z1396,Z1396⟩,⟨Z2225,Z6680,Z2225,Z2225⟩,(R Z3024 u60 60)⟩,⟨⟨Z511,(R Z4960 u86 86),Z511,Z511⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5738 u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u45 Z2333 45),Z7523,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨Z696,(R Z5100 u86 86),Z696,Z696⟩,⟨(R u4 Z1834 4),Z6150,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u113 Z2509 113),Z7777,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3620⟩,⟨⟨Z1114,Z5257,Z1114,Z1114⟩,⟨(R u39 Z2031 39),Z6520,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u113 Z2713 113),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6535,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u56 Z2736 56)⟩,⟨⟨Z247,(R (R Z4460 u60 60) u124 124),Z247,Z247⟩,⟨Z1408,(R (R (R (R Z5461 u60 60) u86 86) u96 96) u124 124),Z1408,Z1408⟩,⟨Z2233,Z6688,Z2233,Z2233⟩,(R Z3046 u124 124)⟩,⟨⟨Z531,Z4981,Z531,Z531⟩,⟨(R u29 Z1569 29),(R Z5745 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2338 45),Z7540,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3325⟩,⟨⟨(R Z720 u80 80),Z5121,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1846,Z6184,Z1846,Z1846⟩,⟨(R u113 Z2514 113),Z7789,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3641⟩⟩,⟨⟨⟨Z35,Z4084,Z35,Z35⟩,⟨Z1315,(R (R Z5318 u84 84) u86 86),Z1315,Z1315⟩,⟨Z2133,Z6572,Z2133,Z2133⟩,(R u56 Z2789 56)⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z4649,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R Z1438 u60 60),Z5593,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2260,Z7127,Z2260,Z2260⟩,Z3181⟩,⟨⟨Z555,(R (R (R Z5009 u60 60) u96 96) u124 124),Z555,Z555⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5799 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2386 45),Z7583,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3422⟩,⟨⟨(R u16 Z787 16),Z5151,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6272,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2532 49),Z7816,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3710⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4194 u86 86),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1345,(R (R (R (R Z5370 u60 60) u84 84) u96 96) u124 124),Z1345,Z1345⟩,⟨Z2177,Z6612,Z2177,Z2177⟩,(R u49 Z2895 49)⟩,⟨⟨Z459,Z4914,Z459,Z459⟩,⟨(R u93 Z1487 93),(R Z5653 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2292 u124 124),Z7266,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3234⟩,⟨⟨(R u16 (R u4 Z576 4) 16),(R (R Z5048 u60 60) u124 124),(R u16 (R u4 Z576 4) 16),(R u16 (R u4 Z576 4) 16)⟩,⟨Z1761,(R (R Z5866 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u16 Z2453 16),Z7734,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3498⟩,⟨⟨Z907,(R (R Z5184 u60 60) u124 124),Z907,Z907⟩,⟨Z1948,Z6386,Z1948,Z1948⟩,⟨(R u49 Z2587 49),Z7842,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4277 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1368,(R Z5401 u84 84),Z1368,Z1368⟩,⟨Z2207,Z6656,Z2207,Z2207⟩,(R Z2996 u124 124)⟩,⟨⟨Z500,(R Z4940 u84 84),Z500,Z500⟩,⟨(R u29 Z1503 29),(R Z5718 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),Z7496,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3274⟩,⟨⟨Z618,(R Z5083 u84 84),Z618,Z618⟩,⟨Z1821,Z6088,Z1821,Z1821⟩,⟨(R u49 Z2490 49),Z7758,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3581⟩,⟨⟨(R u4 Z997 4),(R Z5216 u86 86),(R u4 Z997 4),(R u4 Z997 4)⟩,⟨Z1976,Z6448,Z1976,Z1976⟩,Z2644,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),Z5278,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u56 Z2047 56),Z6544,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u56 Z2748 56)⟩,⟨⟨(R u72 Z275 72),(R Z4520 u96 96),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1412,(R Z5466 u86 86),Z1412,Z1412⟩,⟨Z2238,Z6704,Z2238,Z2238⟩,(R Z3050 u124 124)⟩,⟨⟨Z537,(R (R Z4988 u60 60) u124 124),Z537,Z537⟩,⟨(R u93 (R u87 Z1593 87) 93),(R Z5752 u96 96),(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R u109 Z2358 109),Z7544,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3337⟩,⟨⟨(R u16 Z729 16),(R Z5127 u96 96),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1852,Z6204,Z1852,Z1852⟩,⟨(R u113 Z2518 113),Z7796,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4112 u60 60) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1323,(R (R Z5341 u84 84) u96 96),Z1323,Z1323⟩,⟨Z2150,Z6582,Z2150,Z2150⟩,(R u56 Z2841 56)⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z4698 u60 60) u124 124),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5601 u96 96),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2269,Z7157,Z2269,Z2269⟩,Z3197⟩,⟨⟨Z559,(R (R Z5018 u60 60) u124 124),Z559,Z559⟩,⟨Z1729,Z5809,Z1729,Z1729⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7606,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3452⟩,⟨⟨(R u16 Z796 16),Z5159,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1920 u103 103),Z6288,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2552 113),Z7822,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4220,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1349,(R Z5375 u84 84),Z1349,Z1349⟩,⟨Z2183,Z6628,Z2183,Z2183⟩,Z2946⟩,⟨⟨Z480,Z4920,Z480,Z480⟩,⟨(R u93 Z1491 93),(R Z5658 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2302 45),Z7352,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3245⟩,⟨⟨(R u16 (R u4 Z583 4) 16),Z5056,(R u16 (R u4 Z583 4) 16),(R u16 (R u4 Z583 4) 16)⟩,⟨(R u39 Z1770 39),Z5890,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2467,Z7739,Z2467,Z2467⟩,Z3506⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z5192,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1957,Z6412,Z1957,Z1957⟩,⟨(R u49 Z2591 49),Z7847,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3764⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),(R (R (R Z4304 u60 60) u84 84) u124 124),(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨Z1383,(R Z5411 u84 84),Z1383,Z1383⟩,⟨Z2212,Z6666,Z2212,Z2212⟩,Z3011⟩,⟨⟨Z504,(R Z4947 u84 84),Z504,Z504⟩,⟨(R u29 Z1507 29),(R Z5723 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),Z7513,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u56 Z3284 56)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5090 u86 86),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1826,Z6114,Z1826,Z1826⟩,⟨(R u49 Z2496 49),Z7767,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3589⟩,⟨⟨(R u4 Z1005 4),(R Z5236 u96 96),(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u39 Z1987 39),Z6504,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),Z5296,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u72 Z2074 72),Z6551,(R u72 Z2074 72),(R u72 Z2074 72)⟩,Z2768⟩,⟨⟨(R u72 Z286 72),(R Z4546 u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1416,(R Z5476 u86 86),Z1416,Z1416⟩,⟨Z2242,Z6950,Z2242,Z2242⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z543,(R (R Z4999 u60 60) u124 124),Z543,Z543⟩,⟨(R u16 Z1618 16),Z5772,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u109 Z2362 109),Z7554,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3353⟩,⟨⟨(R Z772 u80 80),Z5137,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1861,Z6216,Z1861,Z1861⟩,⟨(R u49 Z2523 49),Z7803,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4130 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1333,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1333,Z1333⟩,⟨Z2158,Z6592,Z2158,Z2158⟩,(R u56 Z2846 56)⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R Z4724 u60 60) u124 124),(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨(R u29 Z1473 29),(R Z5606 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2275,Z7206,Z2275,Z2275⟩,Z3205⟩,⟨⟨Z563,Z5027,Z563,Z563⟩,⟨Z1736,(R (R Z5840 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u109 Z2411 109),Z7625,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5164,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1931,Z6362,Z1931,Z1931⟩,⟨(R u113 Z2556 113),Z7829,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4242 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1353,(R Z5381 u84 84),Z1353,Z1353⟩,⟨Z2187,Z6640,Z2187,Z2187⟩,(R Z2972 u60 60)⟩,⟨⟨Z488,Z4925,Z488,Z488⟩,⟨(R u93 Z1495 93),Z5666,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z7383,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3261⟩,⟨⟨Z595,(R Z5062 u96 96),Z595,Z595⟩,⟨(R Z1812 u103 103),Z5942,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2475,Z7743,Z2475,Z2475⟩,Z3530⟩,⟨⟨(R Z957 u23 23),(R Z5201 u84 84),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1966,Z6420,Z1966,Z1966⟩,(R u113 Z2605 113),Z3794⟩⟩,⟨⟨⟨(R (R u4 Z166 4) u8 8),(R Z4334 u86 86),(R (R u4 Z166 4) u8 8),(R (R u4 Z166 4) u8 8)⟩,⟨Z1392,(R Z5434 u86 86),Z1392,Z1392⟩,⟨Z2220,Z6674,Z2220,Z2220⟩,(R Z3020 u60 60)⟩,⟨⟨Z508,(R Z4954 u86 86),Z508,Z508⟩,⟨(R u93 Z1532 93),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),Z7517,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5096 u86 86),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u4 Z1831 4),Z6138,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u113 Z2506 113),Z7774,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3615⟩,⟨⟨(R u93 (R u87 Z1082 87) 93),Z5253,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u39 Z1996 39),Z6514,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4056,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1281 93),Z5306,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z6564,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z2783 u86 86) u120 120)⟩,⟨⟨Z300,(R (R Z4612 u60 60) u124 124),Z300,Z300⟩,⟨Z1425,(R (R (R Z5500 u60 60) u86 86) u124 124),Z1425,Z1425⟩,⟨Z2249,Z7021,Z2249,Z2249⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z547,(R Z5003 u96 96),Z547,Z547⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5782,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2382,Z7563,Z2382,Z2382⟩,Z3373⟩,⟨⟨(R u16 Z780 16),(R Z5143 u96 96),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1868 u68 68),Z6238,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u49 Z2527 49),Z7810,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4172,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1341,Z1341⟩,⟨Z2173,Z6604,Z2173,Z2173⟩,(R u56 (R Z2862 u24 24) 56)⟩,⟨⟨(R u65 Z440 65),(R Z4906 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1483 29),Z5633,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2283,Z7248,Z2283,Z2283⟩,Z3209⟩,⟨⟨Z569,Z5042,Z569,Z569⟩,⟨Z1753,(R (R Z5851 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u109 Z2424 109),Z7722,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5177,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1943,Z6371,Z1943,Z1943⟩,⟨(R u49 Z2576 49),Z7836,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4253 u84 84) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1357,(R Z5389 u84 84),Z1357,Z1357⟩,⟨Z2198,Z6650,Z2198,Z2198⟩,Z2992⟩,⟨⟨Z496,Z4931,Z496,Z496⟩,⟨(R u93 Z1499 93),(R Z5710 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),Z7491,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3267⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z5071,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R Z1817 u103 103),Z6072,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2484 u80 80),Z7752,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3566⟩,⟨⟨(R u87 Z979 87),(R Z5207 u84 84),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1972,Z6430,Z1972,Z1972⟩,(R u113 Z2615 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4362 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1400,(R (R Z5455 u86 86) u96 96),Z1400,Z1400⟩,⟨Z2229,Z6682,Z2229,Z2229⟩,Z3025⟩,⟨⟨Z512,(R (R (R Z4963 u60 60) u86 86) u124 124),Z512,Z512⟩,⟨(R u29 Z1554 29),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),Z7525,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3317⟩,⟨⟨Z714,(R Z5101 u86 86),Z714,Z714⟩,⟨(R u4 Z1836 4),Z6154,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u113 Z2510 113),Z7781,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3632⟩,⟨⟨(R Z1117 u24 24),(R Z5259 u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u39 Z2032 39),Z6524,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u113 Z2719 113),Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25398 ok25398)
