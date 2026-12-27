import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s33985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 7674674275065304383502) (lf 57349)) (node (lf 103915728511117) (lf 1144031961552699459) (lf 103915728511117) (lf 103915728511117)) (node (lf 5167996939) (lf 16913465468) (lf 5167996939) (lf 5167996939)) (node (lf 13503584176538450182190) (lf 1130511268005314572) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 4899020807) (lf 810734798842003486) (lf 101166076067876) (lf 4899020807)) (node (lf 134702591025317) (lf 7084360458003596869660) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098995421161226388) (lf 7379508373079091216430) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204444672183) (lf 891803996086911014) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 46731190509587) (lf 107213927055404) (lf 127556637229126) (lf 46731190509587)) (node (lf 1548459) (lf 1116987276191432734) (lf 1548459) (lf 1548459)) (node (lf 1135030266232471708) (lf 8265096207105371308084) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3195139) (lf 16846225512) (lf 3195139) (lf 3195139))) (node (node (lf 12819095695) (lf 1144014371850010678) (lf 12819095695) (lf 12819095695)) (node (lf 869299194305118384) (lf 11543347244) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369543845) (lf 1135017065582264392) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 6125057699778824273932) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3383707) (lf 6493929535256949604372) (lf 1597575)) (node (lf 91277957943850287122169870) (lf 1144052854756982908) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436399631) (lf 7379508371979579588652) (lf 5436399631) (lf 5436399631)) (node (lf 15638077617) (lf 1130537656284774412) (lf 15638077617) (lf 15638077617))) (node (node (lf 5167751181) (lf 136350381883422) (lf 8560172046994641551398) (lf 5167751181)) (node (lf 93696104730989123407855654) (lf 7896071240443822080028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068439) (lf 8265006131814288850990) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372058511608756486326) (lf 936845489918836784) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47832447049751) (lf 810743594935025710) (lf 135255768875116) (lf 47832447049751)) (node (lf 4362575917) (lf 8264952079822667284510) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 8265042165009354391606) (lf 14967038111) (lf 14967038111)) (node (lf 3375377) (lf 6493884492663606050824) (lf 3375377) (lf 3375377))) (node (node (lf 1351843) (lf 1008913531800387648) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 138550143057966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 1144031961552699468) (lf 16577847527) (lf 16577847527)) (node (lf 3211591) (lf 96766418878476) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 878297595318222876) (lf 129752305074196) (lf 10000343173)) (node (lf 1450033) (lf 95667980976156) (lf 1450033) (lf 1450033)) (node (lf 794705) (lf 864785691555921964) (lf 794705) (lf 794705)) (node (lf 68727329415253) (lf 936833944174329870) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 385039) (lf 13423370312) (lf 7674728336952530599984) (lf 385039)) (node (lf 7010591510958326464662) (lf 9298113862040845713436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 1117009267498057774) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 1130534360702631992) (lf 2072827) (lf 2072827))) (node (node (lf 1515671) (lf 1135002771931029550) (lf 1515671) (lf 1515671)) (node (lf 12684992669) (lf 8265006123018195828766) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 1144050657008795702) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 96766150443016) (lf 3522845) (lf 3522845))) (node (node (lf 1368103) (lf 1008916280780783688) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 109964048269376) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16712016101) (lf 1144050659156279382) (lf 16712016101) (lf 16712016101)) (node (lf 3424597) (lf 129751768203276) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617368583) (lf 963856087936163868) (lf 96767089967126) (lf 2617368583)) (node (lf 12148170899) (lf 7895981168451274506268) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 1135001672419475500) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 16845537300) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3288440841) (lf 17046986878) (lf 129754720993336) (lf 3288440841)) (node (lf 16711622837) (lf 109961766567966) (lf 16711622837) (lf 16711622837)) (node (lf 6510321749) (lf 864790089602433076) (lf 6510321749) (lf 6510321749)) (node (lf 8523800687) (lf 16845946950) (lf 8523800687) (lf 8523800687))) (node (node (lf 10478020865789331144716) (lf 136351521988660) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575599) (lf 1117009266424315934) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 9298113881832055013440) (lf 7047258181) (lf 7047258181)) (node (lf 3375405) (lf 8707908112678497615880) (lf 3375405) (lf 3375405))) (node (node (lf 15772016811) (lf 16644595788) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 14362001484) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792233005) (lf 10402988040) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440993) (lf 90169483231246) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286727) (lf 3359091) (lf 7674737325460087685134) (lf 286727)) (node (lf 8707655931444491223180) (lf 1135030262339436640) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162629) (lf 6715398563727063498796) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911023) (lf 1130517865075179532) (lf 16040911023) (lf 16040911023))) (node (node (lf 109960357789828) (lf 864777994370547742) (lf 8781541981979301953572) (lf 109960357789828)) (node (lf 9002857885867424759972) (lf 1116991674103791644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 7084369475098456277038) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310421719) (lf 11141341222) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12147925139) (lf 1008900880973979692) (lf 9003056051943247773766) (lf 12147925139)) (node (lf 1564843) (lf 7084333437505344225310) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 1135043457619820596) (lf 8523620447) (lf 8523620447)) (node (lf 3293443) (lf 16846323828) (lf 3293443) (lf 3293443))) (node (node (lf 12953313437) (lf 105564055633984) (lf 12953313437) (lf 12953313437)) (node (lf 614467) (lf 16644407340) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 8265105225299742343240) (lf 7047274567) (lf 7047274567)) (node (lf 3408193) (lf 8560027917512914272268) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3244417) (lf 91269397528596) (lf 1335443)) (node (lf 131403519221927) (lf 6346391615862070296604) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449665551) (lf 1116991675177533484) (lf 7449665551) (lf 7449665551)) (node (lf 130857723101360) (lf 738675560569667598) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 774704907278172292) (lf 1135014319085289502) (lf 7674737338654227218470) (lf 774704907278172292)) (node (lf 101717107957911) (lf 9371810766343270563868) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 900815588086579246) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641238713) (lf 1130531061630828592) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642899) (lf 864786790463569966) (lf 14429642899) (lf 14429642899)) (node (lf 4094074909) (lf 7084369466302363254814) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348688) (lf 963870381587398710) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522833) (lf 6124958618387998687240) (lf 3522833) (lf 3522833))) (node (node (lf 1351717) (lf 1135012670153392192) (lf 1351717) (lf 1351717)) (node (lf 954873085387358340) (lf 12080218164) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781927) (lf 138555109113932) (lf 16577781927) (lf 16577781927)) (node (lf 3391821) (lf 101164465455116) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074117765) (lf 819740898585133084) (lf 6494001593950499291158) (lf 11074117765)) (node (lf 4362477613) (lf 109961632350236) (lf 4362477613) (lf 4362477613)) (node (lf 6510223433) (lf 1116998272247398444) (lf 6510223433) (lf 6510223433)) (node (lf 136905641320661) (lf 1130531059349127182) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 783713206178758790) (lf 14228676692) (lf 114361021104176) (lf 783713206178758790)) (node (lf 9076653869361651826838) (lf 9371909845535072895004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 1117010367009701934) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 13153894427) (lf 2072701) (lf 2072701))) (node (node (lf 12416360585) (lf 864790095440904244) (lf 12416360585) (lf 12416360585)) (node (lf 1564735) (lf 900806791993557022) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 8265042170506912530496) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 107761266884616) (lf 3473695) (lf 3473695))) (node (node (lf 127005875364007) (lf 1135017070347386952) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 123158187999296) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 1144052860461236348) (lf 7449976939) (lf 7449976939)) (node (lf 3408215) (lf 8707908114877520871436) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4765048839) (lf 136349911375900) (lf 108861718052886) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 9371720694350722990108) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262509879364) (lf 9298113870836938735660) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9150688575524852891828) (lf 10403102742) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1225005487863463944) (lf 878297596391964716) (lf 108864805060676) (lf 1225005487863463944)) (node (lf 499763) (lf 16644292638) (lf 499763) (lf 499763)) (node (lf 6241820749) (lf 1116998272784269364) (lf 6241820749) (lf 6241820749)) (node (lf 1148555360443678910) (lf 1130533262130511942) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 85837127663780156267462668) (lf 864791194952532022) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292319) (lf 1117010365935960094) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 9298122889031309770816) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 6789041407241773760524) (lf 3359023) (lf 3359023))) (node (node (lf 26941055131685) (lf 139646433067075) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035269) (lf 17046683724) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980484331) (lf 1130533257969762312) (lf 16980484331) (lf 16980484331)) (node (lf 3539297) (lf 7674593210272011567118) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 8781541969884674048014) (lf 1106053)) (node (lf 1433647) (lf 1144037459110920259) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 7822203208151649861676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960209) (lf 16845471756) (lf 16040960209) (lf 16040960209))) (node (node (lf 11476770955) (lf 89620801486878) (lf 135250937036836) (lf 11476770955)) (node (lf 9002857885867424645268) (lf 819740899189112860) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12617996332616565440534) (lf 8264961095818015064110) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310323383) (lf 1071947981182058534) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12147990677) (lf 136352529481772) (lf 134154378182736) (lf 12147990677)) (node (lf 1466523) (lf 7895990176750040891422) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 7822284278442500816950) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 1071986464089030764) (lf 3514795) (lf 3514795))) (node (node (lf 15101075615) (lf 954868679756505152) (lf 15101075615) (lf 15101075615)) (node (lf 1663171) (lf 100067235512366) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 9372081006510169096264) (lf 7449927719) (lf 7449927719)) (node (lf 3522881) (lf 7305658327697637818380) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 878288799225069596) (lf 7674674278363839266836) (lf 872488965)) (node (lf 131403384971431) (lf 711654508132024348) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879407022094) (lf 7379517379178834346028) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 111830139851395719213236274) (lf 792718756098211854) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 774704907278172292) (lf 11544059948) (lf 8781541983078813581350) (lf 774704907278172292)) (node (lf 101717107859607) (lf 954848888547278876) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 9371846805035894243374) (lf 778333) (lf 778333)) (node (lf 1121531563521933496) (lf 1130534360165761072) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429642887) (lf 954858789453594670) (lf 14429642887) (lf 14429642887)) (node (lf 8389107741) (lf 8264961087021922041886) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 1144014369366573110) (lf 843877) (lf 843877)) (node (lf 3211543) (lf 78074452492296) (lf 3211543) (lf 3211543))) (node (node (lf 88255274414894044026257412) (lf 1144019866924638272) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 139650057355316) (lf 1630279) (lf 1630279)) (node (lf 197919140266084) (lf 9298167936022699835476) (lf 197919140266084) (lf 197919140266084)) (node (lf 3359055) (lf 8707745985290935238668) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221798021) (lf 900805692213452828) (lf 91269531746326) (lf 13221798021)) (node (lf 12953460911) (lf 16644276252) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 7896107278036934131756) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028069) (lf 1130534357884059662) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 95668115988614) (lf 15033720928) (lf 134152230699056) (lf 95668115988614)) (node (lf 171527639580724) (lf 1135043456009207836) (lf 171527639580724) (lf 171527639580724)) (node (lf 1826971) (lf 9371954891426951331886) (lf 1826971) (lf 1826971)) (node (lf 139104664527037) (lf 1130531062973005892) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 237595) (lf 98966985867316) (lf 237595) (lf 237595)) (node (lf 8523358271) (lf 9371846796239801221150) (lf 8523358271) (lf 8523358271)) (node (lf 1925283) (lf 963875879145537600) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 114358336749576) (lf 3195173) (lf 3195173))) (node (node (lf 1035927981061849222) (lf 116553870311491) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453641) (lf 13422395464) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 698134917183275016) (lf 16040943819) (lf 16040943819)) (node (lf 3359067) (lf 7305577264003856629774) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355786375) (lf 10940039198) (lf 127553416003606) (lf 13355786375)) (node (lf 64325255864357) (lf 783712102170083356) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 9371909854331165917228) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975260727) (lf 792723704772952100) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1225023082331209736) (lf 819749701120606252) (lf 129755526299716) (lf 1225023082331209736)) (node (lf 516147) (lf 6641602572536254922782) (lf 516147) (lf 516147)) (node (lf 6241755165) (lf 8265042163909842763828) (lf 6241755165) (lf 6241755165)) (node (lf 9408965512754617893054) (lf 1130538759688732742) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8117414155484147122316) (lf 954863187500105782) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325151) (lf 9371954882630858309662) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 9371954901322555981888) (lf 16443580645) (lf 16443580645)) (node (lf 3522863) (lf 78074720927756) (lf 3522863) (lf 3522863))) (node (node (lf 59926672416781) (lf 1135023662652096579) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044949476249747652) (lf 139652204838996) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906676909) (lf 639588121155059724) (lf 15906676909) (lf 15906676909)) (node (lf 3178857) (lf 8781397854696597929998) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 129751902421006) (lf 1597573)) (node (lf 61026049810471) (lf 138555109695612) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939107644646129676) (lf 9297942734051098345516) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040730801) (lf 1130533258238197772) (lf 16040730801) (lf 16040730801))) (node (node (lf 7453250302387237781643) (lf 963857187447791646) (lf 96768163708966) (lf 7453250302387237781643)) (node (lf 65424767508519) (lf 9371765730346996776988) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 7379562416274619760686) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372063017957968363702) (lf 882802294390292528) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14295670933) (lf 1144008874291871788) (lf 134155988795496) (lf 14295670933)) (node (lf 2056347) (lf 9371729702649489375262) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 9298023804341949300790) (lf 15101321431) (lf 15101321431)) (node (lf 3227913) (lf 1130538762373087342) (lf 3227913) (lf 3227913))) (node (node (lf 1843393) (lf 963877535526600768) (lf 1843393) (lf 1843393)) (node (lf 55531042086981) (lf 116559910174766) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040927463) (lf 1135023662652096588) (lf 16040927463) (lf 16040927463)) (node (lf 3227973) (lf 6789194529629104635916) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 774704902311346204) (lf 8560181044298291658772) (lf 2483200005)) (node (lf 8781442908838841073806) (lf 1116979579475705884) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510223437) (lf 1116992774689177644) (lf 6510223437) (lf 6510223437)) (node (lf 16577880243) (lf 1130511268139532302) (lf 16577880243) (lf 16577880243))) (node (node (lf 122891) (lf 12080930868) (lf 130853024677926) (lf 122891)) (node (lf 135801968418967) (lf 1134992876326453276) (lf 135801968418967) (lf 135801968418967)) (node (lf 778315) (lf 136351119409198) (lf 778315) (lf 778315)) (node (lf 1024123) (lf 12348489755) (lf 1024123) (lf 1024123))) (node (node (lf 7896026205551422750854) (lf 1008913530592428078) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980123837) (lf 7379562407478526738462) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 1117015865104793654) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 90169080578056) (lf 3391773) (lf 3391773))) (node (node (lf 810742502000967812) (lf 109964249628744) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118210990497927) (lf 123157516910646) (lf 118210990497927) (lf 118210990497927)) (node (lf 197919140249672) (lf 9372081013107238862932) (lf 197919140249672) (lf 197919140249672)) (node (lf 3490127) (lf 8707754992490189996044) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1543577607) (lf 107212853313564) (lf 9076545764274534137878) (lf 1543577607)) (node (lf 3691421747) (lf 6715389547731715719196) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 954857684640301100) (lf 14295916691) (lf 14295916691)) (node (lf 136905641205941) (lf 1130511268542185492) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5435940877) (lf 2031811) (lf 108863999754296) (lf 5435940877)) (node (lf 136902151184567) (lf 95668115193886) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056395) (lf 7379517383576880857140) (lf 2056395) (lf 2056395)) (node (lf 1139548161054572732) (lf 1130537660042870852) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1302683) (lf 963869282075697204) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 136350045667358) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 1144019866924712000) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 129751499767816) (lf 3162407) (lf 3162407))) (node (node (lf 11745468587) (lf 123151745384515) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 16644636744) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1130500272620437512) (lf 1941613) (lf 1941613)) (node (lf 3539291) (lf 7231799294908138962958) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208417415) (lf 783715955963707422) (lf 135249997512726) (lf 11208417415)) (node (lf 93091568025196665124454420) (lf 1116988375568859164) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470204565) (lf 1135043457082949676) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775538391) (lf 1062939682415673380) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14161191059) (lf 900814488306286627) (lf 8707908145663846449220) (lf 14161191059)) (node (lf 417835) (lf 774706002426953758) (lf 417835) (lf 417835)) (node (lf 15101304989) (lf 1008905279020564532) (lf 15101304989) (lf 15101304989)) (node (lf 8389402689) (lf 1130531063778312272) (lf 8389402689) (lf 8389402689))) (node (node (lf 10551960982613777399830) (lf 136351656992822) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362543153) (lf 95669054717996) (lf 4362543153) (lf 4362543153)) (node (lf 15906676933) (lf 954873077803089992) (lf 15906676933) (lf 15906676933)) (node (lf 3424567) (lf 6493920523659648335884) (lf 3424567) (lf 3424567))) (node (node (lf 97318390292621) (lf 1008923977362178134) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044949476249747592) (lf 139652339056726) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 792718755963994124) (lf 1957999) (lf 1957999)) (node (lf 3342697) (lf 7305703364793423233038) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 155653) (lf 3162479) (lf 101164599672846) (lf 155653)) (node (lf 130303739076749) (lf 136354475565152) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 17047683198) (lf 15772246155) (lf 15772246155)) (node (lf 17114718443) (lf 891797947766325260) (lf 17114718443) (lf 17114718443))) (node (node (lf 1188989884648439812) (lf 819744752982736926) (lf 107763145932836) (lf 1188989884648439812)) (node (lf 134702859460757) (lf 810733699934355484) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002017000365523092) (lf 8264952088618760306734) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775440087) (lf 1130512369261789222) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 46732801187861) (lf 954857689941966892) (lf 129755660517446) (lf 46732801187861)) (node (lf 1548443) (lf 9297933719155262193694) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 1117015864970575924) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 15838961772) (lf 3219847) (lf 3219847))) (node (node (lf 14966579343) (lf 1144014369366499382) (lf 14966579343) (lf 14966579343)) (node (lf 1597507) (lf 116559775957036) (lf 1597507) (lf 1597507)) (node (lf 9003074085041038983332) (lf 1144024264971223112) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506491) (lf 6493992581253686394892) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3408255) (lf 82473304375316) (lf 1204363)) (node (lf 91277957943850287122137102) (lf 1144052852273938499) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449747471) (lf 810742496027377708) (lf 7449747471) (lf 7449747471)) (node (lf 130857723298000) (lf 1107970729880502284) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 42334217805837) (lf 136350045593630) (lf 8707745999584586399782) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 8265006121918684200988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 1116998272381616174) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554793) (lf 11812429872) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10256777044238822162438) (lf 819750800632234030) (lf 135256305746036) (lf 10256777044238822162438)) (node (lf 4362575901) (lf 1116991674238009374) (lf 4362575901) (lf 4362575901)) (node (lf 17114587295) (lf 1117002670965063734) (lf 17114587295) (lf 17114587295)) (node (lf 3408145) (lf 6789032397843495747592) (lf 3408145) (lf 3408145))) (node (node (lf 1368227) (lf 136352327270435) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 139649654702126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 136354475016268) (lf 16040911047) (lf 16040911047)) (node (lf 3260743) (lf 8560081960708442816524) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 810737553593761820) (lf 130851816718356) (lf 11074084997)) (node (lf 35737416622125) (lf 98966515908636) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395977) (lf 7822284272944942678060) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329300565) (lf 9529679886) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3154370575) (lf 1335372) (lf 107763951239216) (lf 3154370575)) (node (lf 9076653869361651925158) (lf 9371900838335818137628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 9298113871936450363438) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 891820488761327684) (lf 2089211) (lf 2089211))) (node (node (lf 12416376969) (lf 1135014320159031342) (lf 12416376969) (lf 12416376969)) (node (lf 16980091053) (lf 1116998271307874334) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 9372080996614564446262) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 7674674271766769500168) (lf 3359007) (lf 3359007))) (node (node (lf 30239724199943) (lf 136352864206915) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466154191170060422) (lf 12885524544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 1135043460572610656) (lf 15638241481) (lf 15638241481)) (node (lf 3473749) (lf 130851279847436) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4764852231) (lf 1008895937198424092) (lf 101165136543766) (lf 4764852231)) (node (lf 16308936883) (lf 8264916049926136627228) (lf 16308936883) (lf 16308936883)) (node (lf 64327135158341) (lf 1144008871808434220) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513108) (lf 747682760361295894) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5435924489) (lf 17046683715) (lf 130854232637496) (lf 5435924489)) (node (lf 16711688377) (lf 10603823134) (lf 16711688377) (lf 16711688377)) (node (lf 6510321741) (lf 7822284277342989189172) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 1044943973456347206) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478164980977407000588) (lf 1135006073083625524) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 9298113863140357341214) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 9371900858127027437632) (lf 7047258149) (lf 7047258149)) (node (lf 3391789) (lf 5460875833932270125068) (lf 3391789) (lf 3391789))) (node (node (lf 15771984011) (lf 138549404860492) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035271) (lf 15033172044) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429788191944845590604) (lf 9127813128) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3473761) (lf 6494001589552452780046) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 548871) (lf 3252619) (lf 108861181181966) (lf 548871)) (node (lf 8707709976289488486540) (lf 1135030259721961539) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 7084333445201925619756) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 9395462156) (lf 17114718383) (lf 17114718383))) (node (node (lf 1138699) (lf 878307491057238046) (lf 114360215797796) (lf 1138699)) (node (lf 9002857885867424759956) (lf 9297969746852769595420) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 7379517380278345973806) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310421687) (lf 16845684774) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14295408787) (lf 1008913530458210348) (lf 127557308317776) (lf 14295408787)) (node (lf 1564827) (lf 7379481342685233922078) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 1144050656874577972) (lf 6510338079) (lf 6510338079)) (node (lf 3350935) (lf 16846340214) (lf 3350935) (lf 3350935))) (node (node (lf 15100797085) (lf 105558217089088) (lf 15100797085) (lf 15100797085)) (node (lf 680003) (lf 138550008840236) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 9371909869724328706120) (lf 7047274535) (lf 7047274535)) (node (lf 3440961) (lf 8707601870102859120652) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 107215269134371) (lf 96766955749396) (lf 1597587)) (node (lf 105015240155279) (lf 6420178592157042720796) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322920488879407054918) (lf 9297969755648862617644) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 130857454665904) (lf 747682759824424974) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 85771370446980) (lf 1144003926154002462) (lf 108862791794726) (lf 85771370446980)) (node (lf 135802102669491) (lf 900805692481929244) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108003719927611542) (lf 7822320302841473335342) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905708437736) (lf 1062946279485440048) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10671546503) (lf 878307492130979886) (lf 10671546503) (lf 10671546503)) (node (lf 8389107765) (lf 7379517371482252951582) (lf 8389107765) (lf 8389107765)) (node (lf 15101321425) (lf 1008906378532192310) (lf 15101321425) (lf 15101321425)) (node (lf 3195157) (lf 6493893499862860808200) (lf 3195157) (lf 3195157))) (node (node (lf 10773348927599370608674) (lf 1135012667535679552) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1026930679425286276) (lf 123157382692916) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 139654620758092) (lf 15503777959) (lf 15503777959)) (node (lf 3457357) (lf 7674728317161321299980) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 864780749122306076) (lf 7231871356900223533078) (lf 13221601413)) (node (lf 1369129474381430828) (lf 10469605404) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101206729) (lf 9298023798844391161900) (lf 15101206729) (lf 15101206729)) (node (lf 136905641320629) (lf 1062934733740933134) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 86871016292486) (lf 14362001475) (lf 127555160834096) (lf 86871016292486)) (node (lf 9076653868811560468630) (lf 1117015863359963164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 9371909855430677545006) (lf 1827027) (lf 1827027)) (node (lf 8389566573) (lf 13154607172) (lf 8389566573) (lf 8389566573))) (node (node (lf 1515657) (lf 864790088998453300) (lf 1515657) (lf 1515657)) (node (lf 4362592311) (lf 7822320294045380313118) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 9298059838636526469184) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 8707745983091911983112) (lf 3490079) (lf 3490079))) (node (node (lf 819750800901554310) (lf 1144024264971190339) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 16644571200) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 85221681618958) (lf 16040960235) (lf 16040960235)) (node (lf 3424599) (lf 8781695091172493295628) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9597689991) (lf 1134992876326379548) (lf 8781541974282720559126) (lf 9597689991)) (node (lf 1482805) (lf 6641611578635998052380) (lf 1482805) (lf 1482805)) (node (lf 12544200348022960848916) (lf 9371900847131911159852) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9298262528114529304756) (lf 16845553686) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1225023080049508360) (lf 810742501865848876) (lf 114362363281476) (lf 1225023080049508360)) (node (lf 499755) (lf 138549069316126) (lf 499755) (lf 499755)) (node (lf 8389369941) (lf 9298023803242437673012) (lf 8389369941) (lf 8389369941)) (node (lf 1148555360443547838) (lf 1071965573368102982) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10537312397) (lf 864791188510081078) (lf 10537312397) (lf 10537312397)) (node (lf 17114325175) (lf 9371909846634584522782) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 9371909865326282195008) (lf 7852564517) (lf 7852564517)) (node (lf 3408175) (lf 7231763265011608305676) (lf 3408175) (lf 3408175))) (node (node (lf 59926672416811) (lf 963886874261880899) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455598217) (lf 123159530176596) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726061) (lf 1130534357481406472) (lf 15906726061) (lf 15906726061)) (node (lf 3162467) (lf 91268994875406) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 9076689875064563744782) (lf 1138821)) (node (lf 26941189316623) (lf 1144037463741677664) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 7895990184446622285868) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960177) (lf 1044920335097200652) (lf 16040960177) (lf 16040960177))) (node (node (lf 13624254603) (lf 86866519416862) (lf 7231916401692590342182) (lf 13624254603)) (node (lf 1499191) (lf 8264961085922410414108) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672278) (lf 1116992774823395374) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310192311) (lf 1130534359494672422) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14295474325) (lf 1135001675037114412) (lf 135253889826896) (lf 14295474325)) (node (lf 2056371) (lf 8264925058224903012382) (lf 2056371) (lf 2056371)) (node (lf 1040479) (lf 7896071254737473241142) (lf 1040479) (lf 1040479)) (node (lf 3547567) (lf 1130534364192292972) (lf 3547567) (lf 3547567))) (node (node (lf 1581213) (lf 954870336271843392) (lf 1581213) (lf 1581213)) (node (lf 1728707) (lf 105564793733166) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 963886874261880908) (lf 7986798663) (lf 7986798663)) (node (lf 3547567) (lf 91268860657676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 10940022812) (lf 101165002326036) (lf 2483101701)) (node (lf 131403384938639) (lf 7822131141761518780444) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879004368910) (lf 819749695282135084) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16577896691) (lf 1130500273023090702) (lf 16577896691) (lf 16577896691))) (node (node (lf 94568470126724) (lf 13087637548) (lf 9076689888258703278118) (lf 94568470126724)) (node (lf 135802102669479) (lf 963856087936237596) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 954858784151928878) (lf 761939) (lf 761939)) (node (lf 136905708339384) (lf 1130537658700693552) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14429905047) (lf 954858784151855150) (lf 14429905047) (lf 14429905047)) (node (lf 12953559221) (lf 1116992773749653534) (lf 12953559221) (lf 12953559221)) (node (lf 827459) (lf 8265096208204882935862) (lf 827459) (lf 827459)) (node (lf 3277079) (lf 8781289765007005958152) (lf 3277079) (lf 3277079))) (node (node (lf 99517413499013) (lf 1144021520621748288) (lf 99517413499013) (lf 99517413499013)) (node (lf 5839069255) (lf 105565330604086) (lf 5839069255) (lf 5839069255)) (node (lf 1621353597059760200) (lf 9371954912317672259668) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3408207) (lf 8781532961585907662860) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7231862348606289805445) (lf 900827138327379996) (lf 8560036930209727168534) (lf 7231862348606289805445)) (node (lf 12953460909) (lf 138548935098396) (lf 12953460909) (lf 12953460909)) (node (lf 7718215763) (lf 8265042159511796252716) (lf 7718215763) (lf 7718215763)) (node (lf 139104933028053) (lf 1130537656418992142) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 783713206178758790) (lf 15033172035) (lf 135251742343216) (lf 783713206178758790)) (node (lf 12416639157) (lf 1144050655263965212) (lf 12416639157) (lf 12416639157)) (node (lf 1728715) (lf 1135043457217167406) (lf 1728715) (lf 1728715)) (node (lf 139104127525053) (lf 1062957274601717828) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 253979) (lf 98961147322420) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 954849988058906654) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 1008911876090331200) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 8560226073697495678984) (lf 3227941) (lf 3227941))) (node (node (lf 8486322024707295297670) (lf 117658683621452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 116561655005256) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 1130480481410842632) (lf 16040943787) (lf 16040943787)) (node (lf 3391835) (lf 81373390077966) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10134610055) (lf 13087522846) (lf 129752439291926) (lf 10134610055)) (node (lf 64325255864341) (lf 7822203199355556839452) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 1117015864433705004) (lf 117112149942421) (lf 117112149942421)) (node (lf 65428660084791) (lf 882795697320525860) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1543675923) (lf 864785697394393132) (lf 130855037943876) (lf 1543675923)) (node (lf 516139) (lf 6715389548831227346974) (lf 516139) (lf 516139)) (node (lf 8389369885) (lf 9371846808334429126708) (lf 8389369885) (lf 8389369885)) (node (lf 8523849825) (lf 13959913552) (lf 8523849825) (lf 8523849825))) (node (node (lf 1302559) (lf 954863182198366262) (lf 1302559) (lf 1302559)) (node (lf 9371810785588483047582) (lf 1135043456143425566) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638241477) (lf 1135043458425126976) (lf 15638241477) (lf 15638241477)) (node (lf 3244337) (lf 8559928838321111941132) (lf 3244337) (lf 3244337))) (node (node (lf 59926403915789) (lf 1135023667417153620) (lf 59926403915789) (lf 59926403915789)) (node (lf 936859236700815496) (lf 123159664394326) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16980484269) (lf 738675560435449868) (lf 16980484269) (lf 16980484269)) (node (lf 3211625) (lf 9076545759876487626766) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 130851414065166) (lf 1138823)) (node (lf 61026049777679) (lf 139654621061246) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 9371729710346070769708) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906709713) (lf 1071941932861472780) (lf 15906709713) (lf 15906709713))) (node (node (lf 1155085) (lf 963877533244899358) (lf 101166210285606) (lf 1155085)) (node (lf 65424767508503) (lf 7379562406379015110684) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164759) (lf 864786791067549742) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372063017957968232630) (lf 1130511270421233712) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 99516339626117) (lf 1144008871808360492) (lf 135255500439656) (lf 99516339626117)) (node (lf 9224227824150015983770) (lf 7084360459103108497438) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 9371810780636921724982) (lf 17114603743) (lf 17114603743)) (node (lf 3293449) (lf 5239505895649074839560) (lf 3293449) (lf 3293449))) (node (node (lf 123158188507292) (lf 1008911876090232867) (lf 123158188507292) (lf 123158188507292)) (node (lf 46734412128261) (lf 117659421818926) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577798375) (lf 1144030862041055308) (lf 16577798375) (lf 16577798375)) (node (lf 3260741) (lf 7231916387398939181068) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630683653) (lf 878296495806578716) (lf 114359142055956) (lf 4630683653)) (node (lf 8781505959783715651726) (lf 9297870667660967264284) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 663629) (lf 9297978762848117375020) (lf 663629) (lf 663629)) (node (lf 16309182643) (lf 891790796242771982) (lf 16309182643) (lf 16309182643))) (node (node (lf 2080497671) (lf 12215148598) (lf 135251071254566) (lf 2080497671)) (node (lf 135802505322663) (lf 1144000075715411996) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007711) (lf 1135002771931103278) (lf 1007711) (lf 1007711)) (node (lf 1040507) (lf 12349300792) (lf 1040507) (lf 1040507))) (node (node (lf 1237141) (lf 136351120121902) (lf 1237141) (lf 1237141)) (node (lf 12685058221) (lf 864777994974527518) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 9298167919530025418806) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 91268592222216) (lf 3440925) (lf 3440925))) (node (node (lf 1026919682631049378) (lf 954873077803057219) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023044231) (lf 16644489270) (lf 127008023044231) (lf 127008023044231)) (node (lf 16712016103) (lf 1117015867252277334) (lf 16712016103) (lf 16712016103)) (node (lf 3539279) (lf 114358605185036) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2617319431) (lf 954852741669879836) (lf 7231916392896497319958) (lf 2617319431)) (node (lf 3691405331) (lf 7084324429206577840156) (lf 3691405331) (lf 3691405331)) (node (lf 16309215443) (lf 963864884029259820) (lf 16309215443) (lf 16309215443)) (node (lf 136905641074869) (lf 1130512368053829652) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3288457225) (lf 16912769148) (lf 114361557975096) (lf 3288457225)) (node (lf 16711622839) (lf 98966650126366) (lf 16711622839) (lf 16711622839)) (node (lf 1663131) (lf 8264961099116549947444) (lf 1663131) (lf 1663131)) (node (lf 1139548160517701820) (lf 1130538759554515012) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1269907) (lf 1008905279020490804) (lf 1269907) (lf 1269907)) (node (lf 8523341871) (lf 1134993975838081054) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 7896161332227578953792) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 130851011411976) (lf 3260711) (lf 3260711))) (node (node (lf 11611234443) (lf 123158389325900) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 138551887888456) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792478797) (lf 1130511267736879112) (lf 68726792478797) (lf 68726792478797)) (node (lf 3318163) (lf 7305586271203111387150) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 783713201077731358) (lf 91270471270436) (lf 13355901063)) (node (lf 101716973740197) (lf 9297942725255005323292) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653364932) (lf 1144050656337707052) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775538359) (lf 1130500274633703462) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12013723795) (lf 900827139401121836) (lf 114362497499206) (lf 12013723795)) (node (lf 94905178124558540946620442) (lf 7822194193255813709854) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353237) (lf 136351522062388) (lf 16980353237) (lf 16980353237)) (node (lf 211114689265760) (lf 1071971070926241872) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 10551960982613777399822) (lf 136351656206390) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806208975238779568176) (lf 98967589650476) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676901) (lf 963880277192048712) (lf 15906676901) (lf 15906676901)) (node (lf 3178809) (lf 7674512144379207122956) (lf 3178809) (lf 3178809))) (node (node (lf 95119232770189) (lf 136353803845699) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044949476249731208) (lf 16644833376) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449960495) (lf 1130500272888872972) (lf 7449960495) (lf 7449960495)) (node (lf 3178861) (lf 7674638246268285353998) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 107761669537806) (lf 286725)) (node (lf 6936768500368374268044) (lf 136354475016259) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128656485138570) (lf 139654889193596) (lf 128656485138570) (lf 128656485138570)) (node (lf 16040943791) (lf 1130512367516958732) (lf 16040943791) (lf 16040943791))) (node (node (lf 13490004103) (lf 819741998096760862) (lf 108862657576996) (lf 13490004103)) (node (lf 134702322458773) (lf 7896017197248293535772) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653250196) (lf 1116991675311751214) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775440055) (lf 936839992360697894) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10182981046450943836164) (lf 954857684640227372) (lf 130855172161606) (lf 10182981046450943836164)) (node (lf 2056381) (lf 9371720695450234617886) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 9298167918430513791028) (lf 6510338135) (lf 6510338135)) (node (lf 3260675) (lf 16846258284) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140077751713934) (lf 900825483422752832) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 117659287601196) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 8265096218100487585864) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 7305649320498383061004) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3473791) (lf 6493992585651732906004) (lf 1335435)) (node (lf 97318524510375) (lf 1144052856904466556) (lf 97318524510375) (lf 97318524510375)) (node (lf 7449698375) (lf 7896017206044386557996) (lf 7449698375) (lf 7449698375)) (node (lf 130857723297968) (lf 1130538755796418572) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 95118293049483) (lf 1134996726899245086) (lf 8781532975879558823974) (lf 95118293049483)) (node (lf 93696104703966975552176150) (lf 1116998271173656604) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108007568553951430) (lf 9298023799943902789678) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554745) (lf 16845766704) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10671546515) (lf 819750794189783086) (lf 10671546515) (lf 10671546515)) (node (lf 8389140541) (lf 9297969747952281223198) (lf 8389140541) (lf 8389140541)) (node (lf 1144037465621446814) (lf 9298059833138968330294) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3457297) (lf 7674476113383164837896) (lf 3457297) (lf 3457297))) (node (node (lf 1400995) (lf 136352327295040) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 105565196386356) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 1135030259721961548) (lf 16040911015) (lf 16040911015)) (node (lf 3293511) (lf 8707655913298387664908) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 878300893853155356) (lf 134150351650836) (lf 13221568645)) (node (lf 3288719405) (lf 100066027552796) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 7896071249239915102252) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 10403037198) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96217938911371) (lf 1597516) (lf 7674737344151785357360) (lf 96217938911371)) (node (lf 9076653869361651925142) (lf 8265105201110486532124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 9371900848231422787630) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 1130512371275055172) (lf 2056435) (lf 2056435))) (node (node (lf 1220745) (lf 1144009971319988270) (lf 1220745) (lf 1220745)) (node (lf 16980091037) (lf 9298023791147809767454) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 900825483691229248) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 101164197019656) (lf 3408159) (lf 3408159))) (node (node (lf 10847144907794593103878) (lf 136352865214536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035945575395639430) (lf 116561118134336) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712016073) (lf 1144050659827368032) (lf 16712016073) (lf 16712016073)) (node (lf 3539285) (lf 134149814779916) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2617434119) (lf 1008892084880957468) (lf 107762206408726) (lf 2617434119)) (node (lf 12282388627) (lf 1116987276057215004) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 7896161321232462676012) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513076) (lf 1130494776001740822) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5436219405) (lf 17047249022) (lf 135252279214136) (lf 5436219405)) (node (lf 1116998273120780468) (lf 117658348077086) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8389402717) (lf 7896071253637961613364) (lf 8389402717) (lf 8389402717)) (node (lf 140204310388927) (lf 1130531063107223622) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10478164998020038606868) (lf 1135006070465912884) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114341567) (lf 9371900839435329765406) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 8265105220901695832128) (lf 7315693637) (lf 7315693637)) (node (lf 3457325) (lf 6051171644292049518604) (lf 3457325) (lf 3457325))) (node (node (lf 8633859947400709554314) (lf 138546787221571) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 2031692) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429788191944845590572) (lf 16845438984) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3490145) (lf 7231871352502177021966) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 8560181040999756775438) (lf 286739)) (node (lf 8707709974640019669132) (lf 1135030264486920288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 7379481350381815316524) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144045712696983726) (lf 10403020812) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 80396297311661228071944203) (lf 900806791725080606) (lf 127554355527716) (lf 80396297311661228071944203)) (node (lf 9002839869819446395028) (lf 9371756723147742019612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 819750794793762862) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805995245751) (lf 1130531060959739942) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99516339626131) (lf 136350985904172) (lf 129756331606096) (lf 99516339626131)) (node (lf 2056383) (lf 783713201681711134) (lf 2056383) (lf 2056383)) (node (lf 778327) (lf 7379562420672666271798) (lf 778327) (lf 778327)) (node (lf 3449251) (lf 1130533264412213352) (lf 3449251) (lf 3449251))) (node (node (lf 1581215) (lf 107215269232704) (lf 1581215) (lf 1581215)) (node (lf 1614019) (lf 139649520484396) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 9298167929425630068808) (lf 7986864231) (lf 7986864231)) (node (lf 3473729) (lf 6494001588452941152268) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 734173611149213724) (lf 8707655917696434176020) (lf 7158066364012550996100)) (node (lf 131403519221903) (lf 6641539521041959993372) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322848423588385046542) (lf 9371756731943835041836) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 129757943038128) (lf 1130494775464869902) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 94567463469188) (lf 1144001175226966046) (lf 8560181054193896308774) (lf 94567463469188)) (node (lf 105015777091735) (lf 9298059818845317169180) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553853078) (lf 8265042160611307880494) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1121531563521933496) (lf 1130533260654116912) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12282224791) (lf 900827139535339566) (lf 12282224791) (lf 12282224791)) (node (lf 4094009373) (lf 819741998700740638) (lf 4094009373) (lf 4094009373)) (node (lf 15101305041) (lf 136351656280118) (lf 15101305041) (lf 15101305041)) (node (lf 3277077) (lf 7231763262812585050120) (lf 3277077) (lf 3277077))) (node (node (lf 10773348923200854310916) (lf 1135014321366990912) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670170696942895236) (lf 16644472884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 1144052852273938508) (lf 1908841) (lf 1908841)) (node (lf 3490125) (lf 107761535320076) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074183301) (lf 864776894858919964) (lf 7305658333195195957270) (lf 11074183301)) (node (lf 106114751783085) (lf 117658213859356) (lf 106114751783085) (lf 106114751783085)) (node (lf 15034097864) (lf 9371810775139363586092) (lf 15034097864) (lf 15034097864)) (node (lf 139104664576213) (lf 1130533258372415502) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95667109314694) (lf 14362894422) (lf 129754184122416) (lf 95667109314694)) (node (lf 1515577) (lf 9298167905236374257692) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 1117015864567922734) (lf 1827019) (lf 1827019)) (node (lf 8389566525) (lf 13154345028) (lf 8389566525) (lf 8389566525))) (node (node (lf 101165137297544) (lf 878307492533633076) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362592303) (lf 8265042151815214858270) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 9371846814931498893376) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 7674737322161552801800) (lf 3522847) (lf 3522847))) (node (node (lf 1035927981531652258) (lf 1144024269602144328) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 40136939708425) (lf 138551351017536) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 96767426125872) (lf 15906726091) (lf 15906726091)) (node (lf 3473751) (lf 6124985643284297842702) (lf 3473751) (lf 3473751)))) (node (node (node (lf 10134560903) (lf 1144003926019784732) (lf 9076689879462610255894) (lf 10134560903)) (node (lf 29140480991253) (lf 6715398554930970476572) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308438262509879316) (lf 8265105209906579554348) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9298276040562678857908) (lf 1130531059885998102) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1225023082331226124) (lf 810742495423397932) (lf 8560226106682844512324) (lf 1225023082331226124)) (node (lf 499739) (lf 139648580960286) (lf 499739) (lf 499739)) (node (lf 6241820701) (lf 9371810779537410097204) (lf 6241820701) (lf 6241820701)) (node (lf 1148555359906676926) (lf 1130534361642156102) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14832345237) (lf 878307492667850806) (lf 14832345237) (lf 14832345237)) (node (lf 12819226783) (lf 1117015863494180894) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 1117015865775882304) (lf 6778560549) (lf 6778560549)) (node (lf 3457327) (lf 7305550241306580729868) (lf 3457327) (lf 3457327))) (node (node (lf 26941055082509) (lf 1008922871206674499) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 16644735060) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639725) (lf 1130537656016338952) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195235) (lf 8560036925811680657422) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 114358739402766) (lf 1204357)) (node (lf 61026184060967) (lf 138555109433468) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827885064449117683724) (lf 8264925065921484406828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040927441) (lf 1130531059214909452) (lf 16040927441) (lf 16040927441))) (node (node (lf 11476787339) (lf 107212987531294) (lf 7305703377987562766374) (lf 11476787339)) (node (lf 31339772796967) (lf 1116992773615435804) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038389123694614) (lf 9297978763947629002798) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135805189939383) (lf 1130537658029604902) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12147925125) (lf 1135001672419401772) (lf 129757942218856) (lf 12147925125)) (node (lf 1400987) (lf 1116988375703076894) (lf 1400987) (lf 1400987)) (node (lf 778271) (lf 8265006136212335362102) (lf 778271) (lf 778271)) (node (lf 3383707) (lf 1130537662727225452) (lf 3383707) (lf 3383707))) (node (node (lf 1843357) (lf 963875884313002048) (lf 1843357) (lf 1843357)) (node (lf 1613893) (lf 109962840309806) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 1008922871206674508) (lf 7986798631) (lf 7986798631)) (node (lf 3178821) (lf 8560036924712169029644) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 13087506460) (lf 107762072190996) (lf 4630585349)) (node (lf 7010555477762724118670) (lf 7895918118056491204636) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 7896026213243641315372) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 1130504671069667342) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 11678277678) (lf 114360350015526) (lf 1171471)) (node (lf 135802102669463) (lf 1008892084881031196) (lf 135802102669463) (lf 135802102669463)) (node (lf 761931) (lf 963865983540887598) (lf 761931) (lf 761931)) (node (lf 136905574121656) (lf 1130538758212337712) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 118209782145171) (lf 963865983540813870) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559213) (lf 9297978755151535980574) (lf 12953559213) (lf 12953559213)) (node (lf 843843) (lf 1117010367546572854) (lf 843843) (lf 843843)) (node (lf 3293463) (lf 81372987424776) (lf 3293463) (lf 3293463))) (node (node (lf 125906229502117) (lf 109962102145096) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 109963377180726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059760200) (lf 1135043459767304276) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3440975) (lf 108861046964236) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1105927) (lf 89620667269148) (lf 8707610882799672016918) (lf 1105927)) (node (lf 105564995961004) (lf 139648446742556) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150867) (lf 9298059827641410191404) (lf 14430150867) (lf 14430150867)) (node (lf 139104933028021) (lf 1130538755930636302) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1006739465) (lf 15033983072) (lf 9003056039848619868208) (lf 1006739465)) (node (lf 136901614297269) (lf 9372080982320913285148) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056403) (lf 1144050656471924782) (lf 2056403) (lf 2056403)) (node (lf 1139548161054703836) (lf 1130533261996294212) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 221195) (lf 107214463926324) (lf 221195) (lf 221195)) (node (lf 4228309023) (lf 963857187447865374) (lf 4228309023) (lf 4228309023)) (node (lf 1990819) (lf 136352327368768) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 8707800026287440527368) (lf 3309861) (lf 3309861))) (node (node (lf 1400875) (lf 117653516156995) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 117661166649416) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772246187) (lf 698136016694919176) (lf 15772246187) (lf 15772246187)) (node (lf 3440987) (lf 6124994650483552600078) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208351879) (lf 774708756708950046) (lf 130851950936086) (lf 11208351879)) (node (lf 64324987297813) (lf 7895990175650529263644) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 9298167914032467279916) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975031351) (lf 891802896575283236) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3422740499) (lf 864785690951942188) (lf 134153572876356) (lf 3422740499)) (node (lf 516123) (lf 7084324430306089467934) (lf 516123) (lf 516123)) (node (lf 15101305045) (lf 954862082686812212) (lf 15101305045) (lf 15101305045)) (node (lf 8523849793) (lf 13959651408) (lf 8523849793) (lf 8523849793))) (node (node (lf 10551816850382935736334) (lf 963870381587324982) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 1144050655398182942) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 1144050657679884352) (lf 15638241445) (lf 15638241445)) (node (lf 3391797) (lf 8707502790911056789516) (lf 3391797) (lf 3391797))) (node (node (lf 90671650296583557193433100) (lf 1144030862041055299) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8560226109437932765320) (lf 16644751446) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590573) (lf 747682759690207244) (lf 139104127590573) (lf 139104127590573)) (node (lf 3228009) (lf 6789194530728616263694) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 135249460641806) (lf 1204359)) (node (lf 91276186993368266130636814) (lf 139654620758083) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7449747531) (lf 6715425585324827770924) (lf 7449747531) (lf 7449747531)) (node (lf 15906709681) (lf 1130534357749841932) (lf 15906709681) (lf 15906709681))) (node (node (lf 3020136461) (lf 1008895937332641822) (lf 7305793449980110340134) (lf 3020136461)) (node (lf 30239992635415) (lf 864776895462899740) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 7822284274044454305838) (lf 135804653068487) (lf 135804653068487)) (node (lf 9150697582724241866934) (lf 891809493645049904) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7822230220957683957892) (lf 1144021519279570988) (lf 130857722298476) (lf 7822230220957683957892)) (node (lf 1548349) (lf 7379508364282998194206) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 900819986133090358) (lf 15101321375) (lf 15101321375)) (node (lf 3326217) (lf 5460866824533992112136) (lf 3326217) (lf 3326217))) (node (node (lf 303139) (lf 1008911880586788928) (lf 303139) (lf 303139)) (node (lf 97926681115943860034904130) (lf 123156980039726) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638257863) (lf 1008923970718318668) (lf 15638257863) (lf 15638257863)) (node (lf 3293509) (lf 7305703363693911605260) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630814725) (lf 783715955829489692) (lf 9002947938064399990804) (lf 4630814725)) (node (lf 8781505959783715618958) (lf 9371657643955939688476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223433) (lf 9371765739143089799212) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056519836713138) (lf 891797947900542990) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154370575) (lf 12886237248) (lf 101166881374256) (lf 3154370575)) (node (lf 135802505322647) (lf 8265096193911231774748) (lf 135802505322647) (lf 135802505322647)) (node (lf 680011) (lf 1144009971320061998) (lf 680011) (lf 680011)) (node (lf 1007731) (lf 16845832248) (lf 1007731) (lf 1007731))) (node (node (lf 10134659209) (lf 136351119335470) (lf 10134659209) (lf 10134659209)) (node (lf 12685058205) (lf 7822284265248361283614) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 9371954895824997842998) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 7231916385199915925512) (lf 3473693) (lf 3473693))) (node (node (lf 1026915284114751620) (lf 954873085252239432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035945575462789314) (lf 138550679928886) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257865) (lf 9298167937122211463254) (lf 15638257865) (lf 15638257865)) (node (lf 3375445) (lf 9076734909961325903884) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4764803079) (lf 954848888547205148) (lf 7305703369191469744150) (lf 4764803079)) (node (lf 7717969971) (lf 7379472334386467536924) (lf 7717969971) (lf 7717969971)) (node (lf 14430134419) (lf 1008900880974053420) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461525) (lf 9932333076) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5435940873) (lf 16912449603) (lf 9002947957855609290808) (lf 5435940873)) (node (lf 12953526453) (lf 100066161770526) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956932425629850) (lf 9297978767246163886132) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 13288824902) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269899) (lf 1008913530995081268) (lf 1269899) (lf 1269899)) (node (lf 8523341855) (lf 1144001175227039774) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 8265096213702441074752) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 134149546344456) (lf 3309863) (lf 3309863))) (node (node (lf 15772000427) (lf 16644333644) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 139651399532616) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792429645) (lf 1130512367248523272) (lf 68726792429645) (lf 68726792429645)) (node (lf 3375457) (lf 7674521152677973508110) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13356032135) (lf 878297595452440606) (lf 7305703376888051138596) (lf 13356032135)) (node (lf 134702322573477) (lf 9371729701549977747484) (lf 134702322573477) (lf 134702322573477)) (node (lf 990909030104334484) (lf 9372080991117006307372) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204444672231) (lf 1130504672680280102) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 7748434236364146507923) (lf 94568939356204) (lf 8560226107782356140102) (lf 7748434236364146507923)) (node (lf 1564861) (lf 7895981169550786134046) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 1135006070465986612) (lf 14832803997) (lf 14832803997)) (node (lf 211114689265728) (lf 1130537660848177232) (lf 211114689265728) (lf 211114689265728))) (node (node (lf 86441664369572064459407374) (lf 1135007172595253302) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575601) (lf 105564659515436) (lf 12953575601) (lf 12953575601)) (node (lf 16443547845) (lf 1008916274136842312) (lf 16443547845) (lf 16443547845)) (node (lf 3211577) (lf 81373255860236) (lf 3211577) (lf 3211577))) (node (node (lf 97318390243469) (lf 1135024764781297750) (lf 97318390243469) (lf 97318390243469)) (node (lf 630859) (lf 138553498501216) (lf 630859) (lf 630859)) (node (lf 69826438291503) (lf 1130504670935449612) (lf 69826438291503) (lf 69826438291503)) (node (lf 3195245) (lf 96766553096206) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 8707745986390446866446) (lf 155655)) (node (lf 8707709976289488486564) (lf 136354475827296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 6641611587432091074604) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 936833944040112140) (lf 17114718439) (lf 17114718439))) (node (node (lf 13490004101) (lf 864780749256523806) (lf 8560181053094384680996) (lf 13490004101)) (node (lf 6936804533563976614036) (lf 8264952078723155656732) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 9371756733043346669614) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 11140382747) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10182981059645083369476) (lf 1008900885470511148) (lf 134153707094086) (lf 10182981059645083369476)) (node (lf 1564851) (lf 6715398556030482104350) (lf 1564851) (lf 1564851)) (node (lf 794719) (lf 9371954894725486215220) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 16846274670) (lf 3285391) (lf 3285391))) (node (node (lf 1302685) (lf 900827140743299136) (lf 1302685) (lf 1302685)) (node (lf 581699) (lf 123156845821996) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 9371900862525073948744) (lf 7449944167) (lf 7449944167)) (node (lf 3375425) (lf 90169349013516) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3506559) (lf 90169885884436) (lf 1597579)) (node (lf 97318524477583) (lf 86871887822876) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449862215) (lf 8264952087519248678956) (lf 7449862215) (lf 7449862215)) (node (lf 1071986469257216176) (lf 1130485979371716622) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 95118293049477) (lf 1134993975838007326) (lf 9076680881059448520742) (lf 95118293049477)) (node (lf 93696104730988573316399126) (lf 9298023790048298139676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999917328870719638) (lf 9371810776238875213870) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775456441) (lf 1044931880975925296) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159251) (lf 864786796906020910) (lf 12282159251) (lf 12282159251)) (node (lf 4094074925) (lf 9371756724247253647390) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 9371846809433940754486) (lf 1843297) (lf 1843297)) (node (lf 3490065) (lf 76974940848136) (lf 3490065) (lf 3490065))) (node (node (lf 1466531) (lf 136352529645632) (lf 1466531) (lf 1466531)) (node (lf 1026937276696404162) (lf 109963242962996) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781959) (lf 1144037459110920268) (lf 16577781959) (lf 16577781959)) (node (lf 3375437) (lf 7674674273965792755724) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000375941) (lf 819744752848519196) (lf 90170020102166) (lf 10000375941)) (node (lf 4362477615) (lf 105563585773596) (lf 4362477615) (lf 4362477615)) (node (lf 6510223437) (lf 8265006130714777223212) (lf 6510223437) (lf 6510223437)) (node (lf 139104933028083) (lf 1044920335231418382) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 96217938911367) (lf 14228414548) (lf 108863462883376) (lf 96217938911367)) (node (lf 9076626847213796245654) (lf 1117010365801742364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 8265105211006091182126) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 1130517868833275972) (lf 2056427) (lf 2056427))) (node (node (lf 1515669) (lf 819754092724666420) (lf 1515669) (lf 1515669)) (node (lf 9298023808193998979228) (lf 9371810767442782191646) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1990887) (lf 7822320312737077985344) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 7674728314962298044424) (lf 3440927) (lf 3440927))) (node (node (lf 10847144912192639614982) (lf 1135017065582231619) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 117660629778496) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 9372081019704308629600) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359063) (lf 135249326424076) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4764917767) (lf 1008913529384468508) (lf 7674737329858134196246) (lf 4764917767)) (node (lf 16308953267) (lf 9297933718055750565916) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 8265096202707324796972) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618382004) (lf 1130512368188047382) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 5436219401) (lf 783720904101576748) (lf 7674737355146901635140) (lf 5436219401)) (node (lf 516157) (lf 123155906297886) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 8265006135112823734324) (lf 6510321693) (lf 6510321693)) (node (lf 1148555360443678942) (lf 1062958374113345606) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10478164998020038606860) (lf 1144013269854871604) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 8265105202209998159902) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 1117010368217661504) (lf 7315693605) (lf 7315693605)) (node (lf 3506477) (lf 6493893502061884063756) (lf 3506477) (lf 3506477))) (node (node (lf 1417261) (lf 138551552344140) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 16912449612) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429720636300764741676) (lf 1130531058946473992) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3514795) (lf 7305658328797149446158) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 8707754993589701623822) (lf 77978150488493595035746308)) (node (lf 8707709976289488437388) (lf 1144037461594194016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551661581) (lf 783720898263105580) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960233) (lf 9396248588) (lf 16040960233) (lf 16040960233))) (node (node (lf 9597722763) (lf 900827138461597726) (lf 129753378816036) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 7379517370382741323804) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672326) (lf 7896026214343152943150) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310323415) (lf 1062940781927301158) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10537312389) (lf 136350985117740) (lf 130855843250256) (lf 10537312389)) (node (lf 1466539) (lf 7822203200455068467230) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 864791189114060854) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 1130537662458789992) (lf 3482023) (lf 3482023))) (node (node (lf 1843359) (lf 954868685058244672) (lf 1843359) (lf 1843359)) (node (lf 1630403) (lf 98967723868206) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 9371954905720602493000) (lf 7449927751) (lf 7449927751)) (node (lf 3506497) (lf 7231871351402665394188) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 711654507528044572) (lf 9002803822876323872788) (lf 1089541)) (node (lf 96218744414351) (lf 7084261378811794538524) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920488879407054862) (lf 7084369473998944649260) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7986913395) (lf 792711602964226062) (lf 7986913395) (lf 7986913395))) (node (node (lf 94568470126730) (lf 1144021518340046878) (lf 8707755006783841157158) (lf 94568470126730)) (node (lf 135802505339063) (lf 9371846795140289593372) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 9298059828740921819182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708437688) (lf 1071953478740197424) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14429708439) (lf 107214061273134) (lf 14429708439) (lf 14429708439)) (node (lf 8389107757) (lf 7896026205547059920926) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095056) (lf 1135007169977614390) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162391) (lf 7674485120582419595272) (lf 3162391) (lf 3162391))) (node (node (lf 10773348927598900822020) (lf 1144019869408149568) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026937276495052932) (lf 138550545711156) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1621353597059760200) (lf 1117015867118059604) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539277) (lf 8560172032700990390284) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13221666949) (lf 878307490923020316) (lf 7674593214670058078230) (lf 13221666949)) (node (lf 11879702701) (lf 123155772080156) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 900814488574951468) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 1071941932995690510) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 95668115988618) (lf 15033172003) (lf 130853695766576) (lf 95668115988618)) (node (lf 35737953558581) (lf 9371954881531346681884) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056415) (lf 9298167915131978907694) (lf 2056415) (lf 2056415)) (node (lf 114852565098911132447113276) (lf 16845930564) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269787) (lf 900827139937992756) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 9298059819944828796958) (lf 4362592287) (lf 4362592287)) (node (lf 1925315) (lf 954868679756578880) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 108860778528776) (lf 3178789) (lf 3178789))) (node (node (lf 1035923583015338118) (lf 116559171977292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874311) (lf 139650862661696) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726059) (lf 2056219) (lf 15906726059) (lf 15906726059)) (node (lf 3539287) (lf 6493920524759159963662) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11208302727) (lf 1144000075715338268) (lf 114359276273686) (lf 11208302727)) (node (lf 31339638464533) (lf 7084333436405832597532) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 1117010366875484204) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 1130534358420930582) (lf 2023543) (lf 2023543))) (node (node (lf 1225023082331226120) (lf 878300894926897196) (lf 127556503011396) (lf 1225023082331226120)) (node (lf 1007677) (lf 6420241643651337650206) (lf 1007677) (lf 1007677)) (node (lf 8389369933) (lf 900818886621462580) (lf 8389369933) (lf 8389369933)) (node (lf 1148553160883421374) (lf 1130537660177088582) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14832345229) (lf 100066497495094) (lf 14832345229) (lf 14832345229)) (node (lf 17114325167) (lf 9298167906335885885470) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 9298167925027583557696) (lf 15906709733) (lf 15906709733)) (node (lf 3506479) (lf 7674485122781442850828) (lf 3506479) (lf 3506479))) (node (node (lf 59926672416805) (lf 136353669611587) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035209) (lf 138552693194836) (lf 128107132035209) (lf 128107132035209)) (node (lf 16980484325) (lf 698136016963354636) (lf 16980484325) (lf 16980484325)) (node (lf 3309923) (lf 8707610878401625505806) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 127552879132686) (lf 1335429)) (node (lf 61026184060943) (lf 138555109113923) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947084) (lf 1116988376642601004) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927409) (lf 1062934733606715404) (lf 16040927409) (lf 16040927409))) (node (node (lf 13624270987) (lf 954849988058832926) (lf 7674638259462424887334) (lf 13624270987)) (node (lf 31339772698647) (lf 9297978754052024352796) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 9371765740242601426990) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372063017957968363734) (lf 1130538757541249062) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14295408773) (lf 1135014320024813612) (lf 130857453863016) (lf 14295408773)) (node (lf 2056363) (lf 9297942726354516951070) (lf 2056363) (lf 2056363)) (node (lf 8523603999) (lf 1116998272918487094) (lf 8523603999) (lf 8523603999)) (node (lf 3211529) (lf 1130537662861443182) (lf 3211529) (lf 3211529))) (node (node (lf 15101075613) (lf 963875879145463872) (lf 15101075613) (lf 15101075613)) (node (lf 46734412161093) (lf 11677564974) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 136353669611596) (lf 6912794663) (lf 6912794663)) (node (lf 3195205) (lf 8707610877302113878028) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 774708756574732316) (lf 108861583835156) (lf 4630618117)) (node (lf 8781505959783715651750) (lf 8264852999531353325596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436448841) (lf 8264961094718503436332) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 882790748645785614) (lf 16577880275) (lf 16577880275))) (node (node (lf 2080497675) (lf 13087653934) (lf 127554489745446) (lf 2080497675)) (node (lf 135801968418983) (lf 136349911449628) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007709) (lf 1008901980485681198) (lf 1007709) (lf 1007709)) (node (lf 2056315) (lf 1130512370469748792) (lf 2056315) (lf 2056315))) (node (node (lf 118209782210711) (lf 1008901980485607470) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559197) (lf 9371765731446508404766) (lf 12953559197) (lf 12953559197)) (node (lf 843811) (lf 9298122883533751631926) (lf 843811) (lf 843811)) (node (lf 3375389) (lf 82472499068936) (lf 3375389) (lf 3375389))) (node (node (lf 125905692565637) (lf 109956263641155) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023060679) (lf 117659958689846) (lf 127008023060679) (lf 127008023060679)) (node (lf 197919140266056) (lf 1144050659022061652) (lf 197919140266056) (lf 197919140266056)) (node (lf 3457359) (lf 8560181039900245147660) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1006706695) (lf 85767007789084) (lf 8781397859094644441110) (lf 1006706695)) (node (lf 1466419) (lf 6420241642551826022428) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 9371846803936382615596) (lf 16309199059) (lf 16309199059)) (node (lf 136905641205973) (lf 1130494775867523092) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3288457229) (lf 2031779) (lf 107764488110136) (lf 3288457229)) (node (lf 12953526455) (lf 94568603549726) (lf 12953526455) (lf 12953526455)) (node (lf 1728667) (lf 9372080992216517935150) (lf 1728667) (lf 1728667)) (node (lf 1139548161054703804) (lf 1130534361507938372) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1286299) (lf 954862082686738484) (lf 1286299) (lf 1286299)) (node (lf 8523341879) (lf 1008893184392658974) (lf 8523341879) (lf 8523341879)) (node (lf 1597603) (lf 1135012667535753280) (lf 1597603) (lf 1597603)) (node (lf 3326245) (lf 127552476479496) (lf 3326245) (lf 3326245))) (node (node (lf 3154485291) (lf 123156241842252) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 123158724870216) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 1130484879457419272) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473755) (lf 6493929531958414721038) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13355835527) (lf 878296495940796446) (lf 134150485868566) (lf 13355835527)) (node (lf 93091568025198314593337364) (lf 8264925057125391384604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 9371954890327439704108) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204444672243) (lf 11007123492) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12013707411) (lf 878307491996762156) (lf 135253084520516) (lf 12013707411)) (node (lf 1007679) (lf 7379472335485979164702) (lf 1007679) (lf 1007679)) (node (lf 16980386013) (lf 963869282075770932) (lf 16980386013) (lf 16980386013)) (node (lf 8523620417) (lf 16846028880) (lf 8523620417) (lf 8523620417))) (node (node (lf 10551960965571011592206) (lf 1008906378532118582) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575921) (lf 9372080983420424912926) (lf 4362575921) (lf 4362575921)) (node (lf 16443613413) (lf 9372081002112122585152) (lf 16443613413) (lf 16443613413)) (node (lf 3424565) (lf 6051198665889813790732) (lf 3424565) (lf 3424565))) (node (node (lf 90673421238059478307651596) (lf 1008923970718318659) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044945627757707400) (lf 138552827412566) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135037413930598572) (lf 1130494775330652172) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3309929) (lf 7231916388498450808846) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 6124994653782087483412) (lf 1335431)) (node (lf 91277957880799342247591950) (lf 139654621323390) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7449747527) (lf 7084360466799689891884) (lf 7449747527) (lf 7449747527)) (node (lf 15906513073) (lf 1098963530625744908) (lf 15906513073) (lf 15906513073))) (node (node (lf 5167620109) (lf 1008893184392585246) (lf 107763280150566) (lf 5167620109)) (node (lf 65424633159703) (lf 7822284264148849655836) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 7896071250339426730030) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372063017957162926262) (lf 1130512369932877872) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1237015) (lf 810743601377476654) (lf 134156257230956) (lf 1237015)) (node (lf 4362575925) (lf 810734799445983262) (lf 4362575925) (lf 4362575925)) (node (lf 17114587351) (lf 7896107283534492270646) (lf 17114587351) (lf 17114587351)) (node (lf 3358987) (lf 6124949611188743929864) (lf 3358987) (lf 3358987))) (node (node (lf 319523) (lf 1008911876090257472) (lf 319523) (lf 319523)) (node (lf 97926090784102505085681668) (lf 16644423726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257831) (lf 136353803845708) (lf 15638257831) (lf 15638257831)) (node (lf 3162439) (lf 7674638245168773726220) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 783712101566103580) (lf 127553281785876) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 94568469331996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 663625) (lf 7379562415175108132908) (lf 663625) (lf 663625)) (node (lf 2007157) (lf 1130512367651176462) (lf 2007157) (lf 2007157))) (node (node (lf 253967) (lf 13087801408) (lf 9002839867066505691184) (lf 253967)) (node (lf 135801968320663) (lf 1117009266290098204) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 8265096203806836424750) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1007723) (lf 1130531062167699512) (lf 1007723) (lf 1007723))) (node (node (lf 1237129) (lf 1135002774548742190) (lf 1237129) (lf 1237129)) (node (lf 16980091061) (lf 7896071241543333707806) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 1135043457754038326) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 7674638242969750470664) (lf 3490077) (lf 3490077))) (node (node (lf 1026919682161262724) (lf 963880284506996808) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 963880284776317062) (lf 139650191573046) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835915977) (lf 9371954913417183887446) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391829) (lf 127552744914956) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1543626759) (lf 963859940924637212) (lf 7674638250666331865110) (lf 1543626759)) (node (lf 12282405043) (lf 774704902915325980) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 136350985191468) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461493) (lf 10403086356) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5436219407) (lf 16913031292) (lf 127555697705016) (lf 5436219407)) (node (lf 136902151184565) (lf 105563719991326) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810525) (lf 7379562419573154644020) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 13288562758) (lf 2089087) (lf 2089087))) (node (node (lf 1286173) (lf 136351522775092) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 8265096195010743402526) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 1117009268706017344) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 135249057988616) (lf 3326247) (lf 3326247))) (node (node (lf 11745452171) (lf 16643620931) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 14227767372) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792429613) (lf 936833943771676680) (lf 68726792429613) (lf 68726792429613)) (node (lf 3408225) (lf 82472901722126) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 810737553727979550) (lf 96768029491236) (lf 1122313)) (node (lf 101716973625493) (lf 6715425576528734748700) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653364884) (lf 7084360467899201519662) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204444672215) (lf 1130511269750145062) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1220629) (lf 94563100811308) (lf 8707800060372300988486) (lf 1220629)) (node (lf 1548467) (lf 8264916051025648255006) (lf 1548467) (lf 1548467)) (node (lf 16980353181) (lf 1144013269854945332) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 15570526312) (lf 3187075) (lf 3187075))) (node (node (lf 10671546511) (lf 1135007169977540662) (lf 10671546511) (lf 10671546511)) (node (lf 12953559217) (lf 109962706092076) (lf 12953559217) (lf 12953559217)) (node (lf 16443547813) (lf 136352864239688) (lf 16443547813) (lf 16443547813)) (node (lf 3359035) (lf 6493929530858903093260) (lf 3359035) (lf 3359035))) (node (node (lf 130304007577765) (lf 1135024762163740739) (lf 130304007577765) (lf 130304007577765)) (node (lf 7181279307) (lf 139653010145376) (lf 7181279307) (lf 7181279307)) (node (lf 8523735087) (lf 882790748511567884) (lf 8523735087) (lf 8523735087)) (node (lf 3244397) (lf 9002803819577788989454) (lf 3244397) (lf 3244397)))))))
set_option maxRecDepth 524288 in
private def p33985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc0ca852d0a563fdc1ca829300b6017402b807f00aa40848b4870f1fcd45a602d805d044e42aa810c05500b60a4c8b4805720423faa8b4c713044e032c89d80230272126474584dc8ddf0e54149808100b6015c03f8055089a187c30c824f0c421c3c1fb86ef1fda3fbc7f89097881e45d2377c2930456032c0118139093e128c37786b3212e02845c4509797862f8c37b8be88e5b038402c805b00ba015c02a9097089a1cb4296852b218e01541c783bf00aa1ec424c8ea509ba3ff489dc0970195425e070805b213240861ca829300fe0154387501f871e0efa7eecfdd044e413a7fbc24f1fb32dfc04e8a489fa30e54040805b00ba015c03f805502fe04bc3878fe7071e0f8c1e28fed0b0a45a23cdc38f07811cb682e838f0f351c3e0d18fd0880f0e3c3964007800e026c070870f013e101a62ac6f318a93f5e12887068f631c4c718440780ba0164128829300b601545c0833503b208140d084070f613f460e8859f0b560fda203c141080d3f3e86290970e8716ac38ac1a303a11c3627984e718e91c1e1b08380880f41748be9048820b1c1c3a140078e1e063400380e3020a1c34203819300b2017402b8fcf03261c540c987b105c629427e7ca2902a6145c0ba8fcd885a1ede3da87488f630d848c14715849a28fa082c0e3000e0634082470f813a0284386c193149512c689d87b6820b064c0cc805700ba01641b08104873f147c17ac6c30dd904165138a4f14aa054c28581750d861d1c3a4870d0e1e1f2c3db842d086212f42fc86e90dda19bc28f84951499001e07080e300b2016c02e805700aa001c258835506a60d2c1ab8349020a2b7a152c2271fb10416152839f05ea04141c687150f374174824872d8b560f0238ac17f025e0efc7fc44b98b520742258c18d06aa45cc04f835515c5041617a84b102fe0412258d05f07ba417217acff702fe416a082cffb07ba3fe2003c35506964614003818f15bd001e003918509620d541a580e30136017402b81051682066c57a919302ae0d0459e84fd022605c2082d18506a60d2c08282a5830e29bc04f8c9a820b4614258834b06ae0d2407080e300b2016c02e805700fe0154082809f073e356415289a105ea3f5c7fc8fe3025e12e217ac5230d8605fc82482330dd90a9629186c306920bd4173850709ce10b43d886eb0dda0a9438a85a1059a1cdc0b280ff029a05fc097918b1ff10e7e1cf8bce8e0f20843ee439f8a461b0c0ac86eb0dda16841168229030a3f9c097918a820b46141aa834b06ae45ac29186c30692182c3764007a30a12c41aa835306960d5c07080e3010202740508b3b22d6001c0c38a6e800f3f3402c805d00ae015400580070002061c551884f1096464c54f839f0f361c1c39681051fa23f5c09d8fce9fa305fc062919720413f3629181590692016402d805d00ae015400580070002061c551884f1096464c54f839f0f361c1c3968105203e0614097813b1fa212e47e6501f82fe0314113901f232f042c08b802ca30b06648c2519583b208ea8c2c05700ba038c2589184a327141c2709190a30b46140c6835515ce141c2739191885a463e3d887150fba14a28c5c38f078946160c6835522e7064c51347c7871e12e62d583c483a7068c2d581d28963101c25c835506960d5c17380e101c6016402d805d00ae1f1c8b984b1230a462c28d86c306a60d2c1a486ed0332182c64d518b86ae0d2c1aa918b23094636830817f1ff9462e1a58bc906aa0d4c1a4918b059a0a942918ae6a317462c19a8381049a2e728c5c18d15fd46168c2918aa3070cd41c051738f8e101c1aa835306960d5c1a491830d8645cc28d86ed0c16326c0c88b0ca2e7354c0c68b568f8f12e402b80e300ba12d429487dd0e2a1ec421887c7080e45ca8bac58722d145ce2fc835506960d5c02c805d22ea45ca8b5d16b168d462e5b8818d1ae1462641087b08fff202c3ff51878c66198a8c2c1991ab1460e6d38b5d03162aea414c80b1051460627b833f22ff1b0436d479790221e5a8bec5ab03a145ee3ee917990421f1a8bbc7270fbd1ed638787b68ec7205c3b142f18e1a1f2a152c6c306920bc437586ed0cde17e415284310ef220343da516fa2de2d1c0c98a3ca2eb12f425c835506921b0c37486ed0cde147c291849515c945ce6ac818d16b945c619a915aa2df06348b5516d8eee203439d516b830e2aa2374c6c30dd145a600580010ac20e848b3c5b522cb1e5c40887f28e2705640ae80ca8963027489680ed096212d439487130859458e0ec8236a2c314ec34c512fa25e206a8afc30f047d45760d281a706351c4e38987baa2b707641055159860208da8abc06b0112004c0655145869645128aac70f0e4a03b239cc7890e4f205c39c47118e221c9a3bac8170ee9454e1c8839309b9454619784f32259453e2288492a297097c8a5514d864a0c8c556514b83b20cec18d514982a213cc0b25147869a0d2c645514584b20a8a8a1c57d075945063a7913f901e1d62067c0cf003603423c8c7130f211dc63898770a27b1bfc3f58538a277201c412476d900e1db23b4c8210ed144e622a847e902b205c40a51378f0e44d641087428e971f9c3a5481f9042207a899c53922631fc440787eaa25f1c4439f512d82a202740b3912b81da44a639c88170e45449e04e809f18bd44962eb831509b9) (ReplayFast.packedGroup 6 0x416604780caa0af06940ed802ca0ab0a640e35053803e1562827c38700d20ed2405c1a30b4a15623b9c80b0ee541362d9904b838a412689f87f084570074115501383b208d23e0c80d0f81403e2ac86c50c6e13721d0c38507411e7e407879e835b06740d650098d8a4022806c3850ac20f541d050098c6a13723bdc26f0ac600e40d7475985a21d64407877a9ff3198436c4ff787fa138c2094ff3825e14840c240b38a460dc437640af815e004c0594ff1888e03b27f7c6c30a3e1a4c3754fed8dd20acc11e4fdd82a60d64061817a9fb7197432685588db71b0c1b2851b0dd6168419c84f70db6172c7314fd58a363f4220dc1d9049a08ea20ac415096a106a7e8c6c306ca1bb27e7c4931ccb0bc43a34e638d821b6436d86330aee1562728c1a1008615fc14081be8e07013c1d44701801e1c0c38048038ba210121e2c07b07891bfe36186770dd6132c31e44a1903e1f721e2c38f0946169c1e243bf86de00220e5c573074d02062b181ac80ab068c15881d08003000402c808100ba038482e805520d6038c30c906680ab000402c808100ba015402d904d01c2417402b8fdb044e1d0c2fc81a3039e072c2d4906d0dc2034460182db0d6503461b586e88103000407080e300b2016c02b80550102417c8278fdd1fd1020600080e100b2016c7e790491fa2016c7e7800100b2015402b8fd50e1e414c7328e63071e020406880cd0306004c04b8fed20960f74728879b077e137429d84a08103016c7e7800100b2015438790530b0e0384824808104223fb482583dd0c3e1e6c82a85a70b92157482c85b90fe21bfc40186e10c013fb602c805b01c241240409175081e187c82a4fe98b563f9e0d181ce9f9f01540d185ab039e3f3c113800100b2015c7ef4fcf8002038402c90608efb0d140cd447588e211d426e42a58a4e066a000c00100b601748558001054a3f3a3a1c1a30b3e073a396c5870b6d0a9602a817f054a089c068422f812a08bc06442a580021d0a115c0230195000615280e300b642d4152805700b600047f540078cb61ac2000c05502fe032c012802300261df4396822d04561c3c0a082a5071e001c040805b1fce0f141df81390a76169c1ee82c304be06fc85c90b7213e000483d4fe780aa1c3c0a084a302663f963598bba8efb0a94070805b21311bc63a8877c8b1b14e489885b6854b16ac1c78055054a0f1224fd127156e028453242a58b5604cc0d1805503a1002636186f0800f0a4c07080e300b2016c02e805700aa001c24f80091fb641747f2904c80130a4c02c805b00ae0154004905f209e3f740e94009871e0a4c02c805b00ae0154152904b1cc641247ea8e6507ba0efc728879b0a76168c2d3905720b2187c82a800901a203340c18013012e3fa2250c4550759002602d805900aa1c3c829808104220022152c05900ae01542d581d30b1a0a9482d449f85260384071805b00ba015c02a849f0942402486290a91fcb089c81044a1893e016c02e80571fca3f9c39680e100b6017424f8fe5212a001c250909c9fc70e340d080510059128602d805d00ae3f9c11690b1042205fc149808100aa032c01181391fc61284859861f215e002431090ac9fc70a4c02a805b00ba015c7f3817f0196008c09c8141002644ec11690b1045608441c68e831d0202047f690ad1fde126c22a90b300123f8c8574fef9fda0e3425284dd0a5a09440cd86ed09fa0ebc29d853f0afa1ad434c4fed871a0fa42b98e511fd30eb422a84dc9fcb0a4c02a81a30396127c070805d00ae3f947fc821100ae0174114901103460a4c040805d00ae01540e885a90b3e404c80680090c3e403a7f2c227093e1d0e070805d218d127e003829301c6016c02b80550e86074c24f872d1fd1127e14981d30e5a3f947168e2b07ba0e3c3cd83bf0a76151424f84991ca21374202801307553946296844c8e871d0c00380e101c6016c72890b49fc715e41d74e518422020402d805700aa3f8c7288fe507ba020402d805700aa1c3c3cd8fed0b46169c7f88ff30012187c7f74e5184220e3c149805502fe08b4065870f0026008c09c84a31fee0f74728879a9fef429485090a70012187c8514fe3871e424c7f183dd02fe032c3cd80131ca314ec1d54743852601543a1472b90221caa3f5c80f10051e767288e4f09b919c63a887f28b1b0f743cd400b8b0201441d540098b1a002c004855d0b9216d43f886ff0fd6200c29c86710c011d5e3ed879c800f001c149805900b6017402a87571fee4134810c1a303953fde14980070eae016402d805503a641427e8c61920ad1d5e3ab872d1f9d1d4640887509f9f017402b900a8eaf01540e9805b00ae3fac396c17f019d1c3e1f1870b8b3a1e6a000c5870ac2002400091750b6a02843fc81ad0ddf1c2c3ab409982ba0262003c3950526016c02b807f00aa1cb4003818f089a3f3c377861f02fe3f44387840f1fdd3f3e070805900ae4632396c0e101c6016c02e80570e5a3f3c7fb9009044e42a27fbc0550f3616ac85a4fcf872a038c02d807f00aa1c3c85a472d80b6017402a8fce800f0a4c040805900b6017402b80550e5a001c7fb86ef0f36187c2d59055081e2f42377c05700ba016c02c8ff707c6187c30c86ee9fef3f6c113904c8ddf0e54040805900b601fc02a870f20ae415484b9052800f1cb400380810282)) (q (ReplayFast.packedGroup 6 0x52c030920507c20f1c8469081038e0a5c09f9046a42713d423e41c7a10615840e352118abe16d28a2c0372289483e1c082ff058115a62b483a2a41b0bf4165520b808a48262b983aaa40f166c35385c6a12312348485205a3ea3f84901d08b08424212900c06f011147fe265852ea3fb099407e51fb80de08a28fcc5970eb516e63a684be8b6f0b6c16345318b7214c42db50898846108484451f788f2450a8fac071203d3fde0388ff6a3e7148c0c251f18a3614ba8e8d16522d146168b4856100761fcc3cb83a2a2eb01848e851738b1607128b4c5610b654516205900ca25b1ad431986b2a24b157c2dc50678af20eaa826d085079e4232825c4cb08fd08a61148ff98b4a3f9a1e1c5ab07853fde2ce83c29fdb16a483348218b1645a240bc3d322e520361b58fec90130cb489648078b1641323f7c58b20951f9e2c585b68fcb1b1c89247db871a46123ecc38722e902060ce80808faf1b047fc46db8db63f523eac4391fed05960a8816482eb054c0ba417b82a605ea367c6b90d9d06ae0ce81aa836306740d841af833a06ba0b3c15102cd05a60a8816882c305440b0416382a2058a1cec38507391e4e167914482fb054c0be417982a605e20bbc15302ed0ed61c383b4838b067c0e246e38d761b8a3a6c7930e991d063c987408e531e4c39447d38fce1f923dcc7e70f711eb63f387ac8e131f6c38447a58fb61e9239ac7db0e691eae40387aa8e4b201c3924777901a1dda38fc8170e3d1c1640b87048f53205c3d44631904218c23c0c8210f010236410808c8c63202431845398fde14e225fc7d9097d1f463ea84be8f071f5c25f47818fa212fa38fc7d3097d0bee3c182fa8e0b1e0417d408d8e3e0232007c705001d1c26384800ea3df168c1de51a980d246a2164c38f05910a461c78290a0b71b1482d46ed8a361bb27f9c1591fe5200e1c88802a3db14547ee4703871a1c0a0e5c38d039508be03a822e81fb056c07e463d8d8a18f20f2c1a503c91b9e36186e68dd71b0c37541cd83460732202c391080905c60ab8170837f06840df41bb834206ea0dec1a103790ea61c683a8875f0e341d745d78d8e175a36cc6c10db11b5e36086d68dab1b0436a43c3871e0f0a134c1a704d1117e1c9845e830b05640c246dd8d821b721d5c38d07550e9e1c683a6857f01e415f48118b4e20427f7c36b1fdd02ce36180b283a701f40e9400b871a002a8f5c30f06120b0a8f4c4550949083e31986a0838f162c0cf84b9038d073e03781a3044e073a104c2090602083a8f3c0710f35479603891e38b461e6a8f0c5792381452e1b3914a8e7f1cfc17d87e70f051e1603781d08ebf1e143af504b833e1cb410a904aa09b067c10a904ca093147c1df47cb897e1f2c24944b9a09216d215fc1a3057e12e28efc3fb0f3507460d181d0a3bb1f7c3dfc8170f7d476e01a8082a3b305cc0cd44778e720dea07cc0f909b911ce23b847287470e141d151d7833e071a8e1c19f0b16470a8eac33f063542ce0d190b2895b067c25651d3897e1f2e3e5880d0fa942ce15890b2a3a3162c8d151cf8ac2161c2d951b988d646968d287be83a316a40e85097a2ca428a38ed0970e39127624e91b890230e3c03d84a307851d6e032875a8ffb20443fe51cd83e2159420785e68eff20843bf82faa347067c8d1410784e6119c08351cb867e0a1a2cac0650b2a1d6a1e0c38f0b3a0f9c1e051c9834642ca242c687058d120624084c30909471e34384aa875b0e341d651c589a61334252480f807e0222397c80f0e5d46fe2ce91bea3870a5c0e351c1871a012c1d551bf871e17141e051bd8dc208545d145e78b92179a8ddc639063505fe0bf80caa33b46743d247178e2e020a8dcc49709b946de33b8558a36b0adc15d831a8fdb20443f68538a36716741ef91b18ae6171a8d7c08f019941560cf805b0b2a41520e8c2b303a146b61c28035074546ae3938744a353067c2cb81c6a34f12fc3e991a5902e1f7c29451a3842607128d0c21101a5467e027814c8ff31fe43af50c5852e09cc3ac90c48403162c14b90c52092466a0fcc20103f20c6a8cec7db0eb9464e3d291930b5d466e2ae85b4a3331684350854d0c19464e3ed87f6895b08540e244ab8956132c256440780fa101a8c6c45509514616319857d0ab145f68be8122a2870e348a15183808e05ac82f47f98f0a1fe42d8517d8e661e8a8bac593091a0ed28b9d0a300ba1fdc041871b8fb61c6a164c5a700e20f0a163c2c7060e0b228b5c5710d52171a3bdc19d0ef543160cf90c4a2d3067c14c81c7209216da898c6eb0c1943162c58065038d201631986a50d390ef61c783bc8eb7067c0798297038e048c3ad8733900a1cca148c07707810a3614882ff051942ce03e917ca16304bc29084a8a15f044c27e847ea15342a4856c6f90dee3012854cbfd0dea2ffa853c4c709820dac37550a58d0203420dcc1a1009206e2336c0bf01822b62333c66d0a7e199a376c30505fa1bb23b2c8070ec9428e2c485b4a143075c110447388e6137284ec6330cc90abe319857d0cc90aae15782ab0635425e3c287f8a12b023c056469f8c6619a234dc69b0a8e1a7a20dc3610835424e06681db011e0832836c38d09ea0eba3bcc80d0ef141ae103820f03b602aa833c6990d2e0afc253505f811e02aa82ec15d02ae02aa82dc4570c79) (ReplayFast.packedGroup 6 0x4c9c70b4e7983da07c473c4e919d56085c1098e909d57136c26884c909ae38ac10a879c9bff05740ac80d29bf30c0c18a820b1d563b4c6fc490186060c541058dff1d5637e44808ed39ce207cc0ad815d11fa103c7698e98920337e47558303062a082c0ad815702ba06847f1802d1d32103c480809d10b1380e0ad815d234137fe7018303062a082c6ff815b02ba3b9c0f781f11be6068401681f11bea0c541858713046a37bc8d182130bc224ba8d1cdf5062a0c0c18584c9046a37bc109917f128546860de81a10a8200b2773c303062a082c6ff8e031dce1c4c8d048fd82b6057447e89010059468618a815b061605740ac823511d221dc0168875234223f243bc159120221dc8d0c0c31c6e103c6f74ee786060c54105815b02ba3b4e1c688b10059380e18183150416056c0ae8e171c0600b40d08e7903da22c2747c09f11f9380e1818315041637fc7478e1702ba05641c6838f1da63b9c01b859700d2468473c81ed0ada06b4701874ea34315040de4e03a27e468c0e291a11c9537fe0ad815d034600b42a08dff1c2e380c0de8e789c07055c0f6932c9bff0e341c7932903de159c480932f1bfe380c01e93311c2616241e59333a4460202998c38d03de24049978dff08121854703532f82ae07bc99553298a82055c99481f1265b2404995c09f10754ca60de8df2a647386c9918e1b1c2e15741818315041637e40ad830b02ba37d411b821511d207bc6f981a11fc600b46ff838f1c0601a41e5880691d3056c0ae88e911ce00b2991c15b02ba068c991802ca64f07bc6f9532582ba056406d80cb1bdd4c8e1c78e0308521c4c6f747d789f60cfc3eb53218146059a98fc393071e129a947c43909c6028c0b3928f26194c762bc857708f54c6e2908687026e12a298cc34509fe4bfc8bf864726151e2e3bc878aa62f1b1c98ac5d109b94c4e0d281a304694c4628486bb02a2139c38f530f88aa11f2986c4e3082d4c2e2f785e90ab14c26327865f0ab14c1e28285091ad54c162a3853b0cd14c0e27390ec8e531ca43f450fd89a6133425450ed865a02740b34f53a1da3d4c1e690fca60313f432992ff868a1b62944c4ef25124b3a966c4ff25994be6190824325f14bf62a6866aa5f70dbc11ec67f0a3e1baa11cc23d061208e297cc1d703ed4bde2288780a5eb182c97752f3805a154420252df8d264b7a8f5d1eb046d4bc628d92ef86de0bd2976c5ff04414bae3d58748a5d313dc8bf52e78c8a09da972c45d01f94b8e19c917ea5c3130c25452df82660b1296ec51f1fa14b6e04d81f4a5b315ec0de477184421dc421752d7a5a6088296ac6810dd54b4e3a5876ea5a31da411052cf8bc213bc36752cd868a45fa965c7910f5d4b2630590a4882f0ff420b52c78caa1b62962c7090a714b0e2f885eb0ab14ae61a192b8a583194c1a192bf89ee1b6295ec11908fd4aee3bc8746a57313dc95452b78afa0eaa95ac5a50399116622c80fc8f8b1d043e252b3840a4ac62bd81bea55f044414552ad88aa129a955c07500594aa62f9917ea54f1edc21752a58b4e0ef2245c0c30a2a1aec2ff842f0f661eec3da871f0e9a20940be848b0dc54a8e28a812107663f340be52a1861e081a94fc45508f54a761848206a5371f04234529986c208ea94bc2590efd4a569478412a5270c9c27480a302d3040c0b45291a51e05a23b8c7710f754a3e3d5873ca51b169c8f3481b8f5a206a945c40509b94a2640c87ab082d4a1e23f847b250b013c83352838f6a10b2940c57503753fc605080bd048a05ec7f8927f8e4a1d2293ec575008606f27fbc3e71fed4936926827105a147562cb81c481ef19a4331825f23a9020e07b826880030004041527b86e2148c375527980ee478a2b4c4670ad1475e8ce91d6a4ef1ed43c14ff980ea3fe293ac049037949962c09264a4ab013492a52738b02014491952719fce452c38a405580f20152142c04d0afe0a140df526f8f92123a936c04b075149ae2c08051075d49a62a6853d0cd1499e14081bea4cb01441d65263843645ca930c1fd0c4d497e1ee91c0a4b7158492d417f80e605fa92ec57307d247028fbc04f23ed496e1d183a109d2114492cc41724af1eac3c144ad8b2212b292ac57524a709fc0df524d84e24932928c07b0e15493e2b683a0a4931674924524d8ad606ba925c11905151bc612f82c485a31bc4168524987c60a42923d167074149163e087d0a48715fc0df5241898212a291fc53b0f3548f619d915aa47704a407e5239808601bc91a52378aea06f291ac59f0aea48ce38a8fe7037e452c0de52318b0206fa917c309041548b602283eb011148ae2c081bca45307f40de43c180e20f02913c07107ce0222912c7510fe616c25dbc2cd058e0a5c5db52238ea2487a84bc561212e45127fcc2331ff142468489046a3a347448a24fe18fe61e5c21d900c838f071c7f052218e3e1f7a0e3c1c70842422a90dc5a91fcd41f6133905a838f071c90d907d01be422a844c1e10ab11f1e8b28530838f071c037908b04521f1c844521f8fe616ba90ec65b0cb20eba23cc479075d486e0e3806f0f8d02462e9809103c9486632d847aa40b102480641c79fc2422c2109205038e0f9c84252178a3a14ba0e3c1c71fc1480e1b5831a838f071c901521589ee1b520e3d07b038e3f828e1c5a32315420603291c2838f))) (q (q (ReplayFast.packedGroup 6 0x47522b4c03b0ad145ce19792ce8fb3019c3ec44798afa11e28acc0512455417619c92e8a0a713fc97f4fe387da482a1e1c07d07853f3e278932088ef13c423b93209e23002c8f082049df70cfc08c866105153bce28d836b0dd53bae190824906f53b0e27690ec9c6f13c471b4eaf8c1602ca753ce111c1a1372751cfcf02f13a860bd927f01dd3a76128915907013a661fe84e9097d3a1626084cb0cb64af273cc12d06d20b0273ac6550dad023e11b823b011e4aaa739c33b25420a22738c4f302cd393e54d809f1a89391e33f86ae9c830d945e04e3d822605c271bc09f02cd38c61b7860b0dd138ae28a86eb0dce0d242fc92a702f538a633e91b69c070dc429180b30dd6181c8db4dff86e247ca14ac2f906960a541bd4dcd8696090c0eb837b05f60a5614a821c9b97010c96c48e9806a158440b418183020dbc06746bf8d7a1afc89e47b180b645ca3cec3e5101d11e602784788eaf16a438a471780de16a49394671973e091c5e541af84ea06ba25cc0110f35071625c81c487d302fc447402f805e378443b83e920b9109609f84a887d3004401f831080af00f42b681ac805f00bc02b414f80ea4162069c02120a502c61f49066805f02c40088311005e3c0c30d8ea101ba034c71840b1802200bc18a830b0162167c0a7842504763f9a212c01101a60c420a7c02f0c1e3c0a058c0b11e0600bc30780111bfe036c71540b1805e3c0c30d80b11e0600bc30781c1002237fc06d8e3d1c82107c72740b1805e004438780e71de500be7818877005e0f1c8f08e79016100be01780b190ee3a9c0ac905d0022036c82c8e46805f02c443b8671084a21dc017814f0ce20e3c38b926700961d5a38bc877005e02c40a786711e06056c0ae87571fc61c5c8458efb1d423a142b184268eaf1c4c74c80db1c6d1c5e2bc925e829f21dc0a78671802241720a7c0b1029e109621293390e2619c2212d3351e05053e21285611d461c4c06d8e2b029e109e02d8806884b00bc213807d0849109e03e88e9084d19c606d8e40884f391406d8ea2884b0c541858713047637520a7c4db09a2132426b8f1081a7056482c40b180ae004407380dd0f6102062c585b280af417443b402f90ee10940588057005e417202bc15702ba02ac0a780490022079c02b87510102036c71440578e2e05740ac805d00b6015c069414f82ae02ba058ce9d00ba3c0c0ab815d0162055c0ae80ab0b12373404d814f02ae012c0248e031d3239c405781e701021d3c3aa879f0eae0ed41d083fd0a1a10ec92d442590ee19c474e8eaf00ba417401785891b9a026c0a781570096012474c8e71083e02bc0f380810e9e1d543cf8757076a109c212925a8ce3136c26884c909ae036c07386711b961e7499e905c9b9716240ab8dcb20ba02bc017804b0092079c73985632665372e2c4805d0136053c0ac8035239e1fcc3f887970f3e0ed4213842520ba496c00890591b9519c60ab8eeb20ba4c9c057802f00923b0c0f38e75239e19c404040b1805e00cc738820301614cf60088712a67715841d053398c223c0a99bc3dd20cd4cd63088ea0a65f0124997533180a24b62997c57b040606f2996c3f101114b660ff92d8a6570ec41fb5329907a0274473532780964172992c3150606055c0ae80ab015e0124103526782b605740d1807d0059468601f80aa845b08b40674fe9a4ce06fc740c27f08fd39de28b817a9c0f134418582f49bbf39dc30f88769bab01f47f44dd19baa374406a80d91bbd37466e880dd1c0d37566ea8def01c6390273bc15709a213240ac852f0335397e16e83809beb103c6074df385820a5c5c84b838cfe129243bce0d10ee3a8c0708de090ef3a8c188806b1d02383241dc0c116210c4641d887723420c44488c579008a0fac1d543119d460c54181831103420814458891103da1c4c0d18df506164c4c6f78213116924460ab8833034202746f9431186060c5443b9325008608147518e770082397c26b84c9008211f4021831103da3832188c30302ae0c445c18a3f020624445bd4e77808639da992c15b02ba00b40ac887302ae20d44628713013e02fc6f753238b1245a28d1c2db02661a1c16251a1a3463a8c38991a101be37ba8d0d1a1234537fe18a830b1bfd468e7038ea301ae1c4c72051a181ca3a8a788c7130f393b9e323863c9da704cc0a64eab8c8e1b626ffc2371bfd3a4676583cd1db93a0606b8e449cf30f647654e298e2638a2725c54d0bed21de7518de101c23832018c03110ed000601880009c3f01741da4e17871a0e3c1fb4e138952462a701c5610ac63a640288e709bf3194c36c491d9162027441949018dc2360a47ec5450bed20ee751883b1c2e035c3898e4a907720ec1818315041623f426b84c9008a010423e80431c1a07c4480840f18b2397c0ab8a5f06060c440818c231223052c1434901808a3b2a47ec8fd1c1a1c4c06b8dd491fb038499240d39c7a034c74048e982ba0564069c23301a521de38e800090770c0c18a820b1c06240418183150416056c268830b099205746fc8e7911fa21dc11b81a3005a20ec4748e1b2646384c17a917f123a245c37086cb1c4624443518e1e91d3055c995483b9cf2055c41d809f1c2d21de73c815d02b223a443b8f11042e0324725487791d205740ac80d302b6057474881a3005a0e3443b4e799cf2) (ReplayFast.packedGroup 6 0x19fc20e8cad1626331c090851102ea1d243a387b505e2087220ec67f0cfa19bc14ad369064a1ae406783bd052a1e9c1df815305421d243a3874b0eda1ed41788dcd18a631b428a8121043b08741d984bd09290efe57f932716ad0a5619286b9226a1da4150829515fe10740eb8e3b0efd0be605993610f0e44d41df867f05f22c4c9ab8cc685f30efc33f878701660be220ecb4d07662d9a1dfc0b326a10bee60a92bd14ed0a9e5498c36843b10fc1d9842c84330864364826b0dbe1b9405986e90dce0c1c260819b067604440b88287040607f4226862884334d0c059866d17f619fc33e866f0d9209ac36f86e501662e749b082f90f0e2ee419286b9054e2b9c5f987490e8e1d2c0a981210eda1de410e829505f608645f98bd7019e0ef41d9901085f344d4153cae705434e0c5f9425d88aa42ba12dc2f904320a8210ec21d05f20a9a062c0c70189070e12f8157067a044435e82870afe4dc40de83bf00924dd2046c0c106a6075c122832f0d720544279809d10124af439b873d0ed21dfc3928765043a088412d825d01d207dc0fa8591038617ec20e85df006602349625383817a0d64986536b86d61b0c0ac8e79025a0c6c6ff81db00ea0332409cbc90dcb4e0c5d58bff10264dac9cb86e4a6a74be4717c7650e791b9619286b90cda1b949b480cf04aa2e747179353170e4ed45dc53b78cda0c9435c8c73199a34e45b6934d02a64ed63a491350e961db43c38dcc8dcb1b0c19d8bfb0b8a1acc35a867d0cee19640cd8157022223549da86030dca45742ac53b582ae0cec36193b522ba0bd49618559099a4ba29dac33b060e0c2414381a12586156431285d703fa13140b853b3a26a4d4a9d8c0b51bfd2a4e95e8a92a75b06cc82f5397a75a2fea3b5c32504c618cc18d828b03aa03fc110876b0e4e4e5a9d6c3710b8a4e3405986b50c06181c31f8659275a0cec19e8907275e4af43a0881d22e62f8a9d7c0b30c06219c4318e02a75b49ec33f80b30c0e0dc49c686590c06034c8c585c50a460564361915d26be1f6c0c293ab827e0fda951c9070ab2075c49c47b98f721e3a0fdc33b03f64a8a9d1c43b01d94d7e05986070c06380c069935ea6d74e8c9d5938b26d20c949a687450ec64daa9d5d3a327164ea60cd93a786760dac12f86c302ae044435e831b050e06d40fd817109fa198c2a3868b05860b149d2c0791fcd4e8e12f8e7906d604b416286911bfe01d47f35381a69a31cc56593810e894e7e331828aa5a34da46668c7315960d3408dc1d725a24af2086c10d023600b29c5c5c50d021aca9b7cb310a2a2cc49b7817aa6eb13040b852f3a2c616a49bb481390262fea4ebd2f315fd204e5ff938317564e7c9c5824f1c6219f430592ef0a06133475790a526da41241b7938d0b8a1b0c4098819226a1eac9ba93271d0a1ad432c93a513ae4e9a993c4ef0bc24c9a9c5c24f048238c433e860b25de140c26884cd1d5e42949b6904906de4e342e286c31d0a1ad431f8659274631749c5833d22ba4e9c9d2c61f27494e9e4ed90890bae15629c5d38b274b4dfc1d7933ea71710d45ab938b156a02fc40453a38d7245cc6368aff26ea319c0a993a18e9a114474c539f9c6219f430590a50b8a0dbc312939d0d6a19642fb81e126ed4e76718867d0c1642941b7939b83b24dda9ccc34d069e2c4a9cbd14915954e5604d8e70a6eb30dc636937515fd42261878301062a4222062c0c500594e4e131863ca7230a24145804d0379241e483890b0ab14e3e32c86b4a71b098c32586fea71713bc2798ab4a09319fc824412b8a4604ac0c253898a4604ec0c252d7a3da0d6496b52d1a5a21cda9c3c24503ae0cbc27785e101424c843b387ad082d0a7610e829d02e94e1689a817aa7074de45d553818e4e4af299ac69126694dfe99f8011008a462c1fc537d8166066a9bdc249170d4de61708bfaa6ef08dc9b3823aa6eb04840bc537383be08fa9b8c36f0d861a443459089a2ba422418d536f817e2cc29b6c34f06962cc29b5cccd18e6368c0eb9320a6d3091c1248c14a6c30d349b052f3869e4bca9b3c0750e294d9603f83f6a6c717143155361869632429afc02701994d761b79194a6b7098c18d5359817a05ea9abc12102e92af655e8e371b294d5629f853b0d394d4e5ce91ed15cd4d463c3913526994d3e18d915d03ba156213dc33b04f54d3666691ed16d94d2e5f18e37149d4d260608938a68f44dc1bd534580960eba9a1c247173918de31b8558a68301ac6ff533f87f60fc4038918aa04301bc8104095812a079299ec0bf0a2a05ea13dc20704f60c6a99cc5f90a460dc400453358d161562999c0c1087603ba993c0a1082f10ec20b53218bc24aaa986c51102f54bfe1a7817aa5e702fc0bd52e983ba175a914c04924514b7e090851102f14b3e08c8480a57b13cc87652af8c821fb2342c67b0d0a1562955c0a103ed4a8e0b58286a51f1714359527382220cf40b85267830e2dc2931c1d9040d497e30286090ab1496e1aa92a29fe30d647f84e9d86c23a72927c58b233548ae1c892f2a4170cb49475097879e425a8e8c3d523a1453e282914e8ad7161c8cd41af8ad606ba8f9c36b25bd478621c930c8d7b0cf4957463180b6498a0aac6bd0c6102360aa808c9f9f0cb47e74e75867e39d2738c3311ce11e76038879ca3ab00f492751b780d2)) (q (ReplayFast.packedGroup 6 0x1e243938acaa26338dc8768c5c9df7075c9554e859c064e045fd86551cea3a1446a81a704c64c2c2dd86b49d0b0cfc32a8e750bde4e426d9c3230642298a6d8d1ab03f50bae175837a9b1b11947be46bd8cb6046414641c38b421a820e0c66f0bf21b8a048cbfb0382024432a86bd20a619540e18c77159e027419f8e750db2176426f91311b4e24e639e87ab082d1af65fd88630121087630786b48387195419f86d909824bd2048c1c117f60b840488dc706de087412f81c30d021ab6162812d033508760488dc703822fec69d834b0d5a31d412489390c163abc718904925de2dbc3378dbd0a063a1499e80bf024236c43a4874708a21c943da82f1092a03b4074821d076210d403f8d8d0d6317141fc46ad8122371c3b581c197f60b8404886ad04be070432a833f1df61af4145828901fe06849a48a13159e33446d9832309da059439e87651cea17642bd8da7013e4be43588c76a6931a0485386d88383371c667836b23e61a04123834d1b7a0b14161812d03822dbc05e93830e921db411192c58bf24292356cbfb0d5a380c951c65520a524e60508da48d5b2ffc7018bfb0caa0cfc36c938126d2132426084c31cea4d841708091258a17bc2f486ad22621cdc3b48939033649ec1b893890cee45749af49399cea17a42f78655067e1b64260828d0516068418382630dd60bd433e8e290bf24a8c49c934904414e06701937197f6218e2f98e748d5b219c4318e290dce1ab49c985990ab1380e0488bfc846302cc3018e028387097c0ab833d258a0d9c18d914b02220b4c14386bd0afe371c5069371058608c40e1537da67a4dd605f85faa6d717cc9665359830e2dba25dd135017a0a5425d817aa6af46ac71b5351a2a6398a9a6d1ab26794bce07f811902ca0584276809d18cd44c627d9130a5b7027c89552d186120832962c6c30d82371a8aac37b1dd60c8c531513186462af471b8ec318b942be1918e3695972b2c71b8da281234de40484e3ba26a37361a7933c81231bd40484907880e12aa372c131077212aa048cdcd120e0244364826b0dca38ec0c38111067a44c46c78c7716e210fc1a780bf267a1d143a487a90e4a42bc0b8809b049203b2898c60b04be1af419e8111050e15fc0e18019037938ee04889071b9a1b2413586e5030e044471d50af89fa369c6d985e1014240462228397082938ee19e8bff26f6182c97784c102e2026c573936d017e4cf43a4872501da10fc5eb4dcd81221bd40cd8eaf17fd314e1b68ff2952707d40d4828c8bbf2e1c52785df17ad275e09f8dff0335241e04886f5120d1dae12781d90ed5241e1278bff273a2fea358c6b103351dae1b7860b25e638c2388c2c71baa471a358c15906d204b41628685077f1b1c0ee831a853b0cec0da865905110a560a991350ed20a743bf42198cda39da0fdc51726b1079663b92bd159d024604886c9215104ae2e286b0824b01ac044411b946e02f453b4091843217e4092811b0256097c1b586030d86066c0ab833d02221af418d915d050e02440f2857f02e2009c99a90a682570dac12f812d030e37fc16280b50d024b4208dc12526c2046c336812b182a2c4c28a817b0e8a1ea49938cb682570864092811b276e033c336936126d2181c2fc86c904d61b7c372812b03f61acc30b8ffc83f719b4337867f077e0a52095cb31186e075c96b411b824a08642fc86c904d61b7c372852306e2061c08d80b5030a3fcc08f80c1182a32b453b8cc7087e4af41d9850d0e6e46248bc842b097a1254337927a8237061c09293690d9209ac36f86e50e2208641b8818726c204949b486070c0617e4968938d02564ebc08d89068257061c54992d0824b1b2419d812504be4dac1b5825f06761b0c0cd815702224e9c18d868103f6429c0b84125843204940cd8157022204aa17cc64b051504ae19d86070c062fec4eb82f9060e0a1c14581a10c9604aa17cc33b0d8645749c6812b91aa1562092c2190c0e180c364826b0dbe1b94361852306e2061c092876b195a04ac666867f226104ae53b84f3087e24e41b8833b0d8605648ae85230c0e180c2fc8325198e0ecc28684310f661c9c0b280ff199a44c44eb8e28824b0dc419d86c302b2457410c85230c0e180c05a9349030a3fcc9c4812b024a314c13182f913ae1562629c33b06360a1c0d990568ed71dac93d867f17f51dae123837106761b0c0ac915d030e4d8430386030bf249ec3b5938d18a51dae3b5869c98a723542ac8a938cb2170435a49d7836a196414642f984c6181c34e927a8433086485282f906d6097c059938102220cf414381a902ae1b0c18d81d527024da419282f518e64d34260874502e21d8c96d43bf8f0e1e2489a87a905420efa388cc15195a29dc2efc4f3083b10fc40442f98432429436493a90676097c9b54219816619b4364826b0dbe1b9410c80b326d24d84192937d05f2324461b81d7083a1d149b7441d8ec64c8469542f982220cf4059936926c20be420e86e90dce0c1c2608503050e05c40d4809b0bbe32b4589817b087e17ee8aa87488bbf0c9435c85df0e8a1d243a587a90e4a1db41df80ed02a6373421f8c528bbf05ec4eb8b4d03ae10fc0fa80ed0b231c443b3441d85f202cc9b08787226a1074589817b0a061b9a20ec7890f521e1c89a86e7077e147c15042f981664d8433782f9276e) (q (ReplayFast.packedGroup 6 0xd7473b4f3f878e4752795c5490b424dcc0164f21876e0fe278fc34b06f50236046939c959715d42b8828c811b2b2c128808c95974e7416e8aca9b6316a434e4a0f933a1bd45074c15834a068c11b414f8476053c11b4acf81964c4a566c6750dc501e6531807904692b2e9ce808d0e0f0ccc3834abd86aa4cf2549c6c526b5298e11d82350b4a1c5251bc33f258d086610c8dc28ecb45743b248139e423cac06a80dd1f3d1d9627f8157259a4f142e580b2897b047c9d84219897a3712046d379011902464679275050d023610c80911026023496685e9067a17643eb84ff0eca08640ab8f3f133a32846238d5d1aa64f1427480a1168247b44cdd2eb082d204e10c8091102524e61b592d4919f0a1c2bf828a902708646b78f3f188e32849c38d528ecb08643b282190122086479f811b1942311c0eb870d1aa51d960488d708ec30a5c78f470d86b603042ff851308760ff43b844bd8dea35b208dd3690236328225dcc750dea31da20ec2890af64e42153c8270dc5095e93f80e88433064c046c08d149d046e1238245188d023608d8257011a0cfc10c87d70dae176415391f284af023419f82190fae1b5c36c85d90982046c15382570bbe184c7e842a7865a027412281d7157a07de71781f684af046c10c808d067e1b6426f86d70bb23cfc63b835b04ae1d140c68aca84af3cfc62e809f03cb1ea420b411b8432023419f86d909be1b5c2ec87d71e7e305465b809d12722af2046c08d083a02345668f3f14c60cbc53b81d7048a07945678365031a28dc08d8df10ec24c8455a41e5811a29dc1ad8f3f14c6075c122818d146e07ec3a4876d054d0236955815104323cfc0f28d6f1942311c35c832f257a027412281d70e6e1cf43b281f503520a3412b828905fa35b495e87370ed2075c122899f133604ec04682a71a2a35c4249c6810589095e12b825f0efe0d4c68a42fb8a1a46248bc842f097a124a0f2c333043207942ef8241031a0bec9db81d7276612ea17dc2191e7e333c60a82fb277a2c4c39b825f226a1c34179933c8543171435a41e58666204c150818d03c912ee04e832d1e7e1cdc3b092f31525079610c8f3f27ba12ec196824503ae1c3412b825f03c91c3604e832d1e7e0a2414581a91b624bca25dcf3f18e50a86409833304323cfc0c693d305424f7412b825f0e1a0cb40eb81e5919e371c0f28b7109761cda467c32d02a21aec3bf8737257a2ff2386d3dd18ea1c3463b8acb06621d14393913090273cfc0c688ce85430a241458115246e1ad210cc219054210760488aa2854310743308219102647cc196809d048a075c55e873d0eca07dc2ec8091067e45fc26f82451aa6030415051f39e7e024462348138122328220ec2191e7e09ac0488d6f1942311c27992bd048a1cdc3b491f310263524060841ca3e7311c650824503ae0a9e1ad80c125d904de290813703090a562d386988433063415386611e7e4f7c10c8295274537c61ac91350ed205ec110850327190a56122866d019e02bc14a8a3716be2d5c27682a18876202214ac245052a2ad48f6843b014217ea14ac35902a6075c122832d013a2af46f88737052a1dfc89a936f04ae47cc15053a3a7be08643308a4f27ba2af439b913515ce07ec5ff44bba26a12ec0fd8d3c957b0cb47618abc84334f7c330833314ee32fc04e8ec30e7a1c9410c83650702090433693a3196d086653b8ec30e6e44d45898cd106ba08629efcf3f0caa31ca9edc5a90d314ede79f8b869b6338bc0fa48d38e824eda2efc36507010a9e0c68db111a60ccc153825f050e04641af8f3f27a6051409d866d27720b146ea868b0d02198c2be857107ee177a6d8cf3f27b64f745fe8b87149e2ffc5738db125794f761ac835b16e14f6e79f88cea7b315dc2b88622a77b333c6488b1305f60d549a648d3831a3cfc2bf81bd0026004402480c90cda234a9c2c4d5098e11f2469cf71170e027452748cf99a22c4c1ae93bc854f3cfc3368b9d119e34ec1538b310e6e0d6428a9384919f2ff446788d3170e023452753d78e6e0d6c89a81fa8bbf177c5fe53d5813a3d9a9decccf19a22c4c9de82faa7a72e741228b86a7a3148c8a953cf88764f3606080eca7971144751c5111d454f2689480f0a78f1ffc3fa427d861e09f410353c58d8249ec05985230b424d429a1d34317914a7694e8380a7870d841268380a7130d949c453718676197c2fa86d69e7f4dc479f53c18be618920b1c09f02c51d5e255806f0ead4d2e1988e369e7f4d2c9558f3f06c22f229a5d2ab1e7e4d2c1b28bc8a6974d2c9ce5149866245229dfc5bb0d654ef639b913504314eee22d86790c964e4a9a5cf3f06c60d245fe8b9d15ce2ffc0fd87450e4e064c527833126953d361e58f4ca773097c1604f3fa5563cfc5e4534180da4d0279fc2dd1e7d4ede40e86cea75f02ac1024f3fa5562f249d7833b07013cae7958f6701c63fea790cf2b1e42036479f53b58cc60a229d7c25327394ea622f84dca74f39c489480e8a73b4aac5e4539784be1a04161538d8bf20bd29c4c2530701486e037921aa70308ec11a85a526bf01bc38a52ef9f423d0406a8ffc8b6b0f1c2da52ab86ea0242701c68124f502460488e0320a619545fd515586f63a163c38db3a26a4cf2565caff03f63052048d38126f64e046d9809106a23a1416682e122aa) (ReplayFast.packedGroup 6 0x11de1968476a9cb0d5c64454e386a20d341a58c96a9c352aca4590b99e920f547ab421b84363fac80d82151ff9086e85c821b2131537e1968166a38f04cc8e354dd85fa0b12a5cc32d2971536e2d386a08d7b0b8435e426182120982a6cc4e709c6292aa6bc5090a1614145b554d58afa0ebaa69cc7d269629a2792c81301b6035c06f8f24a9a308240da85c6a99f039c0728f1aa99b006c00880a8a99716ac2ac52efa5de5316a628f3101c23dc2a64c4e309c22f7a0f1c1e30bad51a6a3494c901ce3cc2a64d4692029531ea5594ad9e9252b47ab54c581ae036c79354c3848a3132a60c2470492306aa5fc30705fa0a22410c05b1041008e011801501594eb619d8207275a082aa5ec4ff0db952ee27284e317cd52e61988c4aa96f111c2248aaaa54302ac0d992a11f4d52d61ec90eaa3ab17cc8ea54b389ce2022a58c8bf048e22daa57c32302cd52aea5590ef079a4402a56c3cb1e9d52ae1e983d921d152a627184e11a9d32ce27184e1196551c6a388adea94f15ec2fb426188ba0982607c247181d295ea538a5b048e295aa53c249048a29baa52c133277105b600583a70e0615f4146410d82da454c08654a38ae215d41444d6189ca13846b054a18cea359aa4fd06321ca0a7c84d549d89ce138c2708ab084fb0cec13e549b9162092445e4e4b8a7e392aa4cc5ef075d525e04f8a28932b4b7c4ca523b8a8615442fb426184c248ea47ec53b11f9525627284e709c62ae2a49c30720b552462238d44a69f0cec9a7548f8f7e11a2a46c45b0d1212a2560c4e509ce13845604d699a324b7c6b4548ba1f6442c1e98f50a91315e41d353458af24d12a43c30705fa0a3aa42c31109b9520e1918321064a299aa40c07128ff010c044547d820a05e2a3dc0a1013a28c2a3cc0430249480e361825f240551de2be8662a8cf5184a335475861e0c041474e73867606d42b882071ce60c3c0a3828ea8e704bc253418383063e62a38c24915ad51be04f8a5aa8bf091464f50cfa8be433aa36c4e509c6355aa35c4491b0151a606d80df1ea1519e57a82451611433e5c9824516f942e610b82132171086e10d90cea8cb151c29d8662a76b06840d393b480e701cc035814ca8c72b7c1238ad8a76b15542a193b4a8c309241238aeea73f3e840f9907e995311242238ca89b33139427184e11b31233e467939ea8bf09241238b789f5314142474f45a0063d1406a8fa8a51317841979288a8bb154c2a4869ca8b74dbca2cd1ab25bd515e00e801102394bce32492f2a8ab154c2a08668a7bf13ec9ef545386a20d3c5b840fb82b203ec0c2545189f63f6c36c544f84b250729e9c2cf27a62af2a26c157289909a61158268a89b13fc9a8544b8afe1992117c22f2369034ea0680d30ab103ee07d831aa8932ee45d582cf17914ffe9ff8d048ecb13f423e42b986e2055c36183450ec903ee15c80fa8f170d2c3c5426d802609b2a23c0130022032a31bd1530c6e137234fc69f0dd5034e0698027019117d62fa94458ca21b5aa21c27104de40baa20c2d7070103ee07d82698c7209a2a1fc66f287b0964151c3550545506e28980c1283550ee27d917e82d30ca42768168a87313ec23d54378aee19aaa1ac65b249550ce1b0824d281150c60a586b2959b0d5c56641fb86b607eaa17c7b727f150b619c93fb86be4feaa15c259262550a619c8df884ef0c7c13b54278cde1aaaa12c67908b61292a11c6790d064b0a807c5a7201d50865ab8aff0e1b075c122870ca83f0d541ae8d3ca83b075c1938704a83717fc9fc541986561b3aa0bc14502e1149629284dca6af4d5c99e4eab86863aaaa0ac2cf268d2b3e012801f159d504e1a1831aa82344a49e7478b859e1e2a989c3292625503e2be80f6a6274c4c9b7540d804a007c064540b812e10123afc75f10014b9e33f918ca52f0d4c94b46938d2646328b6c32926de45b4973463b8c761174134540985c60e02a03c5f325da1b5a9facd6d27ea34e2a02c26705852dbe37a8b6e841f1acc10786b4959b143c56654038bb218fc36754018cde12aa9ffc2cf1a754ff634386b2941f283c5045369a6d234129fdc2d9070137e627d8df8a7f30ff421d842ea627040c98953f7819a06129fac2cf1a054fce1a583511a794f4e89a93d2a7df4fbc37153f18602053a9f7c5f9047d4fb60968dfea7d718cc34c53e989e2105a9f3c3390db14f9632886d4a7c716742ac53e18ca61ad29efc6530da909b600880cc826f0da409b41f584da07d289bd13725bd4f4e3c38eeaa78b17e431253bd859e34f23bfc34b1dd507a60f4877ea76f07648ad93b3840e4e8e024939d8aea06fa9c8c64920b50bce89a8e76844746ac73b421f84460bcc10f47118d0e04cc388538d8c3a1aca3c9c63f0d5d1e2e3c58792a5cf040c97353798b3e4d9a3c5c78b06f54dce32b86b4a6df0ca4276810302c94b7e1aa92dea57714ec332523180a248c2151c1210a220a8c95d8178a6d3341c37a8ce6a6b7027c4695313a2da09da979c6570ab1234e279833111a639c2976c20b040e4b560249242a003009400b80aa9f4f012402382869f1b46ac7e74f439f4e3d0c06a90009eff40547dd80d51ea1060e7c682971efd03160c19153018902460b58090a557006c00880aca4eb009c00c80a8a3e7145c1ae8178a3ab0cfc33084fb0db944c68d58ec29cef))))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc5e64e5597822f3422586f3179138d676785610b26084c7288f090b5e1fcc3f887970f3e3e1c3ec8e611c6704f47354e278ac23b3a6f9c04d24a512be78082b5895e15d41d886c70d8a133c18684c70d860c4c26a81a1056a19bc25285c5176e11ec7678f091be6398492a8c0317ea236433a85591776167c1614df388ce2fb215ac4af0b8a13542ba862107621b1c18b86c5060a133c18686c303423c2c2cd86990d2e3fb42ac931f0c2a0ad411b838129623a925dbc6c50d820a149c2866291d3103c75344af8aea084c36386c503420b2e46085590b762f62109c3c71f5e084c0058a5c84273ebc0218213273a48c416588e91dc90b2e7d782132462010c9ce82cb07963c02165c8e91da1084e7d783c70426002c7dc4213861a3f2403584cf00da061403780211f5e1b1c18b86c5062606842578e3f1d06399c5db8ee50aea18842ac82351d3e166c10982cb1de20a7c05f8b06976f3f240368faf1cce01bc741806b1c7e133c1868313176e0614166829705821d6605f8adc895f3f24135806d00de12bc5db8e8b1cd60a5c3ac4bb79f5e0f1c26384d511d23af49328e511d0112be25786211e0112be7e4830d00d6133c036806f1f5e0c5c26a8235224a37cc2cd8599095e052c5db8eb1085238ca5dbc30d06260b2c5db8e6f0852389a5dbce6d1c5a38d45db8e549cdb39b473e8e971d26123414d8217191d39b62148ec11e322ede2468bb69be70c3418b82351c923aa47468213029639b4746830d062637cc75f51259f92008436386c5034215642ba8f009f930f1ca3f4fb99d9e3b841e48ef69f5f3ebc1e3800b1d9d3ebe7d183d9078e52046f24fa39e023e760d085751ee93e0630c8f8080b301647064f97886a16ac03e91de9f2b00d49024f918d8e1b141c794ca9f1f039c7544f8b8ffa4abc2f14f898d8a1b0c2d48696852b1b1436182949f0f0f2c2b44f858d8a1b047c24f138b16016c7898e9a88c3158436286c1050215fc3358461074645940404f858502512a7c0c6c7062e0c3436185a324f208d43064f758d8e1b141c793e29ee701240fe90949edb1b1c26c8319099e131c76d8ec5071e403a7b5cf6b22d13c4e78991689ed7016c789c7f70e363832708c40f074138361ec91da989f1bd46934a5d9bca3b841e68ece91d33b841e58ece8e5b1b1c36185a30c19156e36386c503420e342c0855883230e3c36386c5034206442ac85850b4645a43968ed683573c4c8e78ed4832315ec2bf81910b16449474a4191a336484478a40618b12162c7414057a282015a02ec61500ba02bc7df405d80ba02bc79380af0c22112c8f28a5d00c201ac91681910ab63ee47cb8fb10b1215842d981ab0fe1156e2ae80af03223e4c2c585b30fe23ed40d5d13f236e0844a84419180d623a2031c1ef0359018652e844b23ca02bc0c8861100c23dc42b18045075606ac2ad8fb91f2e162403145639f6a0f2c7d641ab8aba47940d58f910b16018a0d5c5891f26018e3fc917480c302bc225843500c6158c627858b00c216cc7ba87f303de1d440d54c4f8ac63e5c7c881ef0b12488c0d540638896018c7cb8f751f16018400585611f61018e2ae80631f223db4030c061189d018e7b8855d00c63e4c627c2130389297622591e5015e064430886bf1c1a38447c38589015e10d42b185b30fe61d440d581ef1f8106ae6278a5d035606b402b83fd09e20ca401c92910825384635f8fb91f0a07bc5bf4e0d80de23a67da83cb245a3eb23f3c1ef1f0d1afe037947e832318647d0405d815e18647d086bf015e1854308844b0322383402e80af11d22dfc12287e71f2e3e3c0f7800b1f011f9e8db913f0fe21f9a02ec44b0c22185405781911c1a017435f8fc91f2a2dfc12281ef236e3e243ae800b0e36476c7d74e0d87a63efa0c8c0af0c2a112c0c88fb50b46478c1de801b0022200c7df83d90a323eb47088e0d07520eac23988f98afa53da0c8c6bf015e1854308844b01b606447dc92791ee9064603f819124f253120c8c0db1f223edc7b6805b0aba07141088245048e033c0c88c3e8d7f02bc30c844b080e1afc7ce80db1ff23db235fc619015e3e8422586190c2218540578f7307a616241c384350bf2036c47c855d0b661fc43cf8e1f0d7e09240f782451f463d94474800b1ed53e8e2258233019e064464c48f99ff23dd235fc50d0b661fc447c8c4f14ba1afc1fe84f127f205443d987270f521c7c0b1841308a246127b9cfa301b63dcc1199508aa1f0b7c7eb50a38ac20f2c851550d8d464272a85c27f037107162c581c4854f145c1ad91ed0bfe1d2c15352c7867e13dc96352d585024b523acc759235154260c780ceaa0f07f48ac51d3a3a61252827c597209d437684590dd206309d48184d1f9a3e1a1c3408d8a9a3f347c33f8d26aa0b0bf417f881107860b02841c3cd2105540e28c92acaa0313d48ff847aa99b533440754ff87861a1c8e4529d866a4a72a7ecf590d963d72a7dd1770a5153e619c86d6a9ef13d489c54f585c60a82a79d14929e346ac0bc54ef84be0b4c92554ed86de1ba2a75c59d077953a606192a6a9cf149c8ec47438652059203ac0750e854e5e16a9396a783094c9e0416389e2058a9c5c2d5271552e619194b88beb0d0c2fa41af807206ba60ac315005e1764181820a811f3054047448b86ba122a5dbc11f176d) (ReplayFast.packedGroup 6 0xdc77b80310aba024478386c70d86168c30682110842084c74581b980b60712048c0371dee024430c8f06812300dc77b8305061a1b043618f07036e112c5e94037806e3a9477b80370372024423085870062379413f8797056200c42ae804d0426068475e85b30fe244fc2578ed90afe3e447b690551cfd12be109803526763c242bf88e885633bdc0188037037218fc2d686c10d961ad4600427f8b0e1574109921e8373024423085870062157410981b90fe61fc43cb913f04fe0ac421084af1bb637b440b85691ba6164c6eb44af85621e5c018855d042612bc3188e7f1d2a205c2b48df71cae164e0fe950a895f00c42fc87970ce60ac42ae82130b261adc25787b08d6f39fc716881700ee46bc6fb46738aba084c18b830d042208fc3d88e7f102e3dcc6fb45938aba3a542c982110f610ac636286c10561164e76c8e53102e01dc8d78e20895f1b0436186cb0bfe301213fc2131bb210847898e7a837300c42ae8e348123161c018855d009a084c7628e9f0122459c10988171c0a07f496a81b91dde09fc2b48e5a8123161c2ae8213060a0c4c8b487f30f2e205c70281fd015e02440dc4461809a06ac7704421899e13542d591c900fa42cc1598e12806f3bdc01885ad0bb209049e24031809a00dc7628ee9265e381430f8e9f006237742bd8043037e0c1418686c10d86035c71f94790896397c71340318c363b941098031239e18447764031a65e38141098030806f3e7401b8f0d265e187c70a8ea901c206ac6f34037871e1b1c36281a1006e168c2ac857b1e0906de2038f80806f00dc30f8f0483570f94a404037835600dc15a8f048357084c18b830d03423b5476b8e9b0af63e4473f8237042a1fbc5ca805b07ca376a01bc213034200dc0d5857b1f22064201bcf9d071e084c36384d90632133c26386c3034206dc7588ead265e15ec6fd8f91201e00dc73d8eb50dc2300c35584610d6506de783838f0d8a06840db85a725863c120dbc7f50ee6079c18b830d0d821b0c0db823708423a5c10a8ba317421bd412541b7871e0c5c3628305099e0c3426a81a11baa16ac8e4807d1f224b0c0db918b0416023c09a84a888430c5c18682371d161b0c8de42b58d8e1b04a5341ff937217144f041b580d6010c82f818720b1016636386c10af607fc2fb404d80b20ad476381b51cb201347008421230638e2026c2b5036a39641428ed9009a016476386c1095e3a6c96c8ed5081a3842257c2b500b2039476341b580b20ad476386c70d8206d476a932f0af617dc70081ff0907039474d41b581fe016415a8ec704261b1c36286c10d8606842ec82cb1da216242ae85b30fe2164c4608bdb17a217842068b7f1c0207f431381b51cda202c76d84af1cfd06d610984c70d8213542bf81b509062ed476c459385961f62257c79f227e0e1c0cf91a9209e19cc33a913d180a176c5f442cb842606842ba82ca856b084c36386c503420ad42c985751b9e10242578bd08b270ad435b803b01fe016410984c709aa1f2c2bf84831c12162471985931df938ce90291652645382677c8f0f0812119c5ef4bd38702389a3e5c2b50bb21adc01d80590762084c31692290f963be420483f117a11f2e2b285890b661fcc3cb9205102e382215ac059056a3bda165c6c70d8a0b2c2e285bd11b2156215ac21303421f2c2bf82b517a61b1c3628f010b761714460855897a7136426784c709aa425c464cf05265e3a9a3e5c6b701fe4e1402c83b104261f2c2d683f117a6119c78447cb8d6e03fc9c282130f9638cc2338bd311923c1436386c503424cbc2bd8e511c291f2e2058bdf08ce3c543e5860f1e1d1ade26384d51cc20a1423d86b69ca316f42ac4e339e2a4cbc7104e118d962f9a257c8c5095d37a62ed91328d6f1adc6e7c0591ded2ede2e283f0902f00dc70846b79cc21adc204840b102e3c14997860f083e387240bc40b0812084c3ec8bd307320e6c0a288171c2a3f848514817a65e3c3440b8de88fb301641d883f08f97107c78b46b780b223141098bd107621b1c36281a107e215d4257c5590b7e2f9215ac57f176d0ac62bf828505024e143354059856a084c15887d90f9612bc7678ebd1e16373c2af85890c7e0ec436286b7099e1b0c26a92110fe61fc43fb8797227e1e7c38d8f8700b239846f28e331d161ad47f64e33a10238ca713d0a91ccd387e8bd85288f970ad47808e270fb239443f987971ca901662c48035235a016470f83a108a214341fe84e90f9539b689f86c70d8a1b0c4608bdd0ab216a42d08e7f1dae17fc8db4e5584260c1418686c10d863b3c75e8f090afe0a14730803b074223a4752838106f239545e748e989b2133c26384d50c3e23a2728c5891c6b084c2d747d985620ad41d88f011e1616247288f091d9e3c0410987d90b2638d47304e518d4a3e1271ac213098e1b0426a828504fe11ec7848bb597b62f4c3228ba68293052473045938ac2164a3eccecf1e02158410983f71ca23c240a48e610b27459c2b442b1856a0ec473682b11e0238d41fb42b18b260ad41098f011d9e15841588e6b23261f62158cecf056a3c047368213099e0ec433784d5094a164c361916917ba2f543f88675227e46a45da82b11d1523a6782922911d139b62c982b50762084c7678f010ac216bc3f8879f0fb239ac9d5866f0d662f62733cbcf1792)) (q (ReplayFast.packedGroup 6 0x39d419d8319079a42ac165910486330e3484f90f30597085446f88d5116e1be4a8788be80af0e3c1c690e92156440c882805b03de015c256427f807a0e3c1c690832109024601e838f071a018e86183cd218d00f618c86c9071e0e341408a5d00420064013827f1e923d3c165861b0c4218549668f591e823d6c2e4803d1e7248d479d80910ff647340558f26807b159401e81ef0bca20043778062856b194c15a431985620e3c1c88a07083e284c0e2831913f1107e1588391140e283414082cb0c361854a7e8f5b0d461b847af439191b2237c1c8839d8de623921c8c39106ca0a04165861b0c2a53f435186e887230e3c37986f9136607144cc831987663d3a165c38f071a52b215ac38d072650e20e2c51f03890ac61c6838f14ba09fc140823787220e4c11b4281871e0e341408f491e9e0f247a84281871e0e3414083d107ae43a2140c38f071a43ac1e690fa84ff0e3c1c68e911bc108de296852b09b908a61ec8f4c842f0b4ca524213849e48f2100c3332a1d07fe232878083fb02fc73b41c5871e0e4c5c141b9871e0e4c44d8b83115d06d604f9294835702344ae41918d86146c8a94149a1a6123483040758422085c10a900500ea427a048d13f00d212b2030d34508f205c202cc66129dd013623e92b708fd00d627b93e6800f169c3ed4005800e3bdc0268005246200d493586c10d86196c5fd805198061bcc600404d800a112c0054035800a160426384d5006a37cc23f926a806b0014935800524620c14189924a800f00140038f0502924cc40728ea4800f176400381c5000a176400384350ab616643144007806a00142ad800b000e0fb47ce85991bba107c6f54007886a00142ec855b000e16843114031894e1a6a003c005086a49ac01895072462136426784c709aa001c297804d081a3a9a026c4411b4500d62ec8435000a156c2c0838d04261b1c26c8319099e131c0d0807f006a002ca8385bd24d60fe40188f91201e038c70a8df71c4a20846fe4035800a156c10981c50b32167c2de8317061a08dc3618b9517ba039c2ff8eb0806300142c08051098e13547f44005806a01347ce800500fe3e5c018404d80b200d47ce80050062084c0268f8f0aba018474d8e7f00b606e440382110e5a3b5a030c03100b2084c00280351f3a01347c78f950f2e1fcc0c8404d809a00d47ce8005006203740718e491ee63852026c059000a00c410986c70d8615740308e7f249e06e43f88211227e01342068e0124523dcc29d8e390c62183476b40618426001402c80310f8e3e5202cc0050062013402c8ed5081638640738ead1ee603747264059809a00d47ce838f000a00c410986c503424cbc2bd8059056a4b0c7c885a300c2102c70a8e1d1bf637dc2b0842680c3068401a857b1f2201647ce800504263b441008e9b1cfe016c3f7404d800a01fc01a8f9d006210d41fd821317a100d6002807f006210d402682131d8a00d41fa80611dd24cbc702840b17a101860268ec5006a00c421a800500fe0fd4109840917a100d6002804d1d8a00d40188213034215d40488ee90aca10241d087990ffe01840f385e703fa3bb2030c04d1d8a00c40488ee90812001401a82130aca0e843ca913f0aea0e1436386c503424a0491b80190ab2166c2cf81ab1de23a0c777905505023ada002c031009a084c18b8305034200142ba8f9d1d8a377493e806101223ba4105840903fa3bb40da822883fb1b1c362859903fe1562048c04d1f3a3b142ba803104261b1c36286c303424cbc3078e051dda102c0ff85590b3616f44808ef080c300140268f9d1bba49f40f38ec50aea00c4109805924523ba470285650812205c3cc87ff0bce185c7764005806210d402680051bba3b9402180911c0a4cb4037806104fd02460488043006210d40fe92ab265909fe018804d23a23b12114c4231c7d024602680311dca02440e2c4350c5902460268ec50062084c99780591c0a3a7c8a287970fe6035c71f80911ff2473c776409180c24742002c005012207141008f05071e00c436386c503424cbc2bd85590b0a168c8e88e1c84030e3c36386c503423b5476b857b0b4615620e2c031038a3b549978059090638020e2c5870062084c2b085af0fe61e5c8a2814989b2133c26384d51191024600280311e1a4cbc02c8e1501ca3aa2002c0051bca3c047678071012205241148f06829306840488f910afe00c40a48eb31e2e3fe406f8e52829306840488f910afe1354263847b006210245ef8467028a3982048c21301223a4c09f814b1cde08047604091806210242ae8e8b03421b14363838f0b4615642bf858b01220b3435a8be4812300c4109809122ce4032048c03b02923af2002cde51e02157401885c9042607142bf827f000a3b642b587f30ffa108c71c8f731c02103436585e2800b07142bf8f01006210242c3855d04263c24002839d0f2e0242002c409070a161c2ae85c9042615ac3f987971f160014902427f8bf2176421a8626838b3c0402180310bf2176421a81bd24c2010c0de81e70aba00c410981c51c0210342b593c70bcd071602181bd03ce161c2ae8031042610242f387fd01231fcc8cd40318062013404882cb1dc906ae2c285990b36167c7768ef11d061724317819f227902467d180319dee00c40268ee10356379201bcbef0de62fc2018c04d1dc2) (q (ReplayFast.packedGroup 6 0xe341a7810d004e0084065850506ea149c0cd8393035617742b589f308824cf427085e68bbb149c2b38441017e0e3e2269014871b031408683750a4e066c1c68033111d0e361c7838d035617141fb856b11510e0e42983230bba26fc4de89b90a0a10e429487df0e4e059c9b7838310c6253a35bc5290c831eac3f14423876610aa086c641021a4b342f9834509fe006401380ad02e20444211410d821a0312249c36f092519ce1a1858d0be650eca2a4641818a0dd4293819b24f61904097812d28b919861b8823c8c87179c8f6462f871e0e340198bb7130d031606288bf10e618bc1298251116e22cc8f687450e4e4c0c0c988348c5f008401380cb0042190c1c7838d032600cc41a88b7118247b43a28727260622cc19a85df05c6052c16b8e1707e61854317464386ca182c7188493047207442c9c3010bbd03160ac8593031a0312320c021004e148c1b88eaf27ed18c601989868c5f0d947e886e90a3e5172300c0c127f1179e08285288bcb0b7c1c045e3a3da0ff40618439254d177627384e310b1176e89a8fdc8b67001491945af86d204b437845938d864f421c9c113072516361a185f30dad16061a192a88847414ca2a8113084515ae00c802709fe0d1496685f3015a505a2b4d36f0f8a11b22b3c5c51c2d156e121855783ae154e06192d689b313ec257c5f325c5124e305823a891717cc931448386ca08f21c9c38d07261d92232c34502e1118e19f828a88c3097c1b5849288a7123483b44278a4251ca211c38d072613ec23e44218b8a18b21c1c8531372028c47d42ed8f0a0fda0d5c03305da0e0c4c380c5071e0e341c985c507ee06ac0a2847c83570e3c01982ed0706261c1c685c507ee06ac13586c90a82154c335839d82960a821c1c39d0a8200640d5826b070606fc171802b071e0e342e294f507e218fc21a89db03260ff4433809f11a64a242ec890b04a64a721f4c61901650e760c98835031a06e41ce8383035609ac3648541071e154c1c6839308421714a7a83f70cd605141f4847d0182130497a887c884306340dc839d017e0fa220fc09f1edd0fa61b28541035609ac1c186c9071e154c1c683930b8a53d41fb866b028a11f426082f50bf223149a58391a7f2462439b4383832600ac01989c109ca0b8c010802710a61bcc4e68383066a23ec0c680cb24ea223c05f809d1ee10e0e0c685df1fae223c1208253125a030c1c888fa83570bb40158033035627044c3894f09ca0b8c199838310a61bcc4e685df2a1e0904129892d11f603041c8c44110110e0e01982ed0356064c4c341ab85da1ae40158549071e00841c683930356139437985c507e210d41c180c5131a25344d9921907fa0b840e2938b0a0e264c35989990e2a25b4228866f0a521f748bc8781229e3a1c14b8eb8870700ac0d586f3071a0e3c2e283f1086a0fdc03f82e3070610847eb818d07d206e41c8841e88430cdc1998844883f064c4184391817a0e421f4c19310810e4617183591d4209040c985df14a90e0e17183911fae06341c187dd0fbe44d4393934b112a47b44974391866a0ccc47789550bc2482a1c1c4e5037214a218cc65b259d0bb601586f911a906e628185090a1614140dc428186d64e5a086c6f91431031601589a1131a111c1408033130e031442784fd09fe263401589a1135a141c4d385c507fa1ae44c9882b09be14a43ee87df0f521efc40a810d0632103c36786f305da26cc3c081c508a2266218cc033071e0e0c1c690ef082211a487485890bba176c229858c821b137c01589a10066261c062884f09fe26b428385290fbe1ea43ee85c5131a0ff435c84fd132620ac1c78383071a190c3228641129a0434877841121d216246f485ae821b137c26484c70982155c010802708c6119c3c0810d1cb90a064d3838d0066261c1c785c526ca263401589a10a0e111c26f828101d61c943f1852885030314427802b134213fc14089ac818b00ac4d08033130e0e3c00c838d004e05440af89a70b8a0fdc1f8807f086a263405583fd013e031427d89ad26961cf439280eb0503030405f892b0de6222c75789b2818b00ac4d0850709be264c1c685291c1e3eb43ee81451b1a1e02015c02b018a171446c424b8e823a6211bc3fd0876122a0c8c24d22e10316125802b806600ac0cc8986805700cc140852d005603140ac83e8805700cc140802b1c8a14b4062c191046d00ae29685570056008400c8027019a1c4c06580c50323064436089cd0dea2722165c51909490a060198281139a0d4437a89c9138a13dc96382b50a5e253c4de851d111e0ac40ca885285634d349b742818066146c29789b909be13dc27c84f507fa27248a68853137a1ae40a889c5038a26fc28684510f021cdc71b427f89ee47c2125c38f071a112c1f841498292431a0f7c519094d07b637989ac837b0d8480941ad89ee024628c852e80eb1fe4840403380660f1c01080190111015e1e590c2807b07b47e04033871e0e3452e82b1050200f474894ab0c2a186c3108091037a09fc01988d500ae0f3487890f30ace07bc2c785c900ea06b43a787530fd61dcc30086f70495015e3108549071e008400c80272206015c0f787151fce22cc8a593b704120d0405541bd85020e341c7803d29560f1c2a085490c42024430d86150b8e3a441588a5d004200640df81bd2466) (ReplayFast.packedGroup 6 0x1c9c3c4837b059e063c4414891a696063c4484917a69a4d2c461490b8162258c0ca8199031e210c4a4890b26962542485c87f069e4d32480c44b26c523ee12c916c91df230446d48df8766274a058c1950161216e225852e8163063c43888df031e02c442d8017004a02ac1a788ef11ee3bac45848f7869e3a12477c34f063e06940d08343040a09048aa485b8332063c425832910b60b6c474c96906aa23969ab898890b7212c00b801f004a032c05f80ab1312027c7b44237a1224212058c87111be08dc0cc80b10ffe08f442d8dcd11ed216e13f87ff03320b343a2872711de21569ef861b27c102c611b88df257206640d181a510aa216c28b835d11ca212c4798969065202740588737226a207c8f98e7703f60a6c05a93ef124d239642d831f059e23c4423809d0162217e39b913503f902c6166801711de058407f80b090b726bc167898090ab005c0cc82cd0346069c160811f027602c441988bd11c222c4463834f0a2e53c4761423791be0bf46fc88e50692066447d827f046e4d34474423785fa37e41a488df063e0b3c4808367121621b442d883d10aa217c274823692174d5c15889ce9203211c9ab896e91f70bf46fc85550052239422f84f706161b042a880250a564a2a47bc99512d1239617e8df9059a068c0cc848511de1cdc89a88e491df23a4167884726de25c2474c84b26de263a472c34926791216099848491bf06544218199031e252443f834f269a42bc4a848d98ca644e2058c4f727be194c24086b508fe02c48ff48d59d0a3baa466c51f25cd122e127848a9193055c360834522b90b4613782d10ef5231628d92f491831bd447048bf85fa0b0245bc67d0cee1bc49ef48b3859e50f2457c5e9115e0bd426084cd22fe0c042eb48af85fa0c248bf88a9898a175a44dc78501a12256347882a911f0b3ca15488b8c160022409c8131e4a533c79780e11edd21f6050809f14d121ce00d801101550c6618c800b0d79219e35c84eb0e3d0e461c88e36902f205c39b4859a67a11049ba4853848e4f32427c3fd08761c943d587b501d6104c216807f072a4caa0bac11f02e921162b89186846f054c11b48418d1e1a242ac48358a163f720fbc09d03ee4c0a418c4510a524774236482b8a3e1b9a410c4f70a3214bc9ef865329ee4a7c956804f266d205e89a91ec9017146c27b86eb10020bd2403d4e923d915a627681030ad11c7604380850059020636c84c109921bac8ae876480b7158402d8e0d0e3a02022f6c3431d5617d48bf85ed0ab120062d0917f0b9618ba3ffc6811de51ff603b901e8ff7172c2d185588ff3402423a866a8fe703a489481668fe3171435546ff9bf24f7c17f82fd0dfe1ba430386f08fdf14648f447eb8a1651f429446978d3a480c34b46dd80964d141d7857d0db91f662e680930809006600c934e8f970064a2847c780324bca3e2c01928451e7e00c908884630064118478580324cd2047c019011d1d9600c8e288e9f0064961472d8032497a342c0190d091c5600c91968e27006498c46f180324c2a36dc019261119ce00c90568ccb00647ed463180321b6a317c0191cc5156600c8558805b006401645e58f361514202456b8a3e19fc3734567808606fa2a7c045075115262c5875a8063133c36184d5052a00c2263c6c5098e1b0426a86650cce15f423e45418b3e4d7a207c58b244910362cd8696856b14ec34b41ed861e0c04143402b9b561bdc6aa4021804200ac7dd84091f5900ae206840f21d500868868fc1081643c200cc02b11aa008401588d50f0a00620d5c369025a0b4c3784019803207b4318874f003200840d587150ad6159a0f6c01903da26cc010874e83db07b400c884f132613b436f802b11aa06ac38a879f0a1214a43ef872726de1794431894c83db00ac46a801903da0ad40d543938bb24b320dcc51b0dcd06ae010876480670dac17a402786ca0e4a00cc03304a60cd401381ab032617cc00c867305ba4a842a44019835600cc2f9819304a60cd42a0801910c606fc83541ab8066094c0cc88d50e2606e40c682e3004206ac3968a250cde1bcc4a182a7115115269178380837300cc19a93fb0c5e15241b0939a806723640cc88d500660ce4171818d1fae06e44598873118a3fc445b4033833223540c6803304a206e40d587c4806718bc2a785410bee189401981ab0b8a2722396c033251e1cb2389c0210e251e661b286e88287050c25547739f1a39da230c31708c118be317874f80562352317c7730f321d3c01086f70c5e1d923b9c7c70ee60ce47eb82e311b11f1e0c687990bf21bcc28489e711520d7405f942f26791f164a189e7122e3fc445447b187fa4a9a3cfc44713191e6601088e48e9f00843a788bf0f0b1bdc47247738042153c2a4860c8ecb269c37b8a1e8e9f00842a785490c1a1d3c30892e309f60ce4a7c8fd705c60b74a2a474f80421d3a3a9c2e31fad1d3e47286f311bd1cb64e486f313991c560f68a250df226ca0f6c6f703d91c4e50f86f314311bbe40286ea8bcb213c47b8fcf13191776283852888c30014103439386720e021c6c5fb02f506f612681bc87070ccc2f241c5a9f64dba086c121279503361e98f46818b0b6c2304021821a0714010838d1199008608681c5018a0dd42938021004e3abc066818713ae159c01981ab13920ad41c1438d818a)))) (q (q (ReplayFast.packedGroup 6 0x13d494f4059867e0162485c5712a191e7e184879e9207001491c45678aea159a230c30508c123c61f291e491df1b049a848eb8d825132473c5a91e5523862b78e728f170c7c3c548c9865e4c8212dc35304b5231e170943491870b6c9fe479f862e1e7a45cc51f10821baa45ac2670c7922c6a6494bb1162194c82994d89163138c5f248ab848a22920d3c1a5034e1b0c1b2831a91231b04a09487986de0c6a438c34f282a4b7a13bc2cf04b209da245c3430915211e16784769087030405f88789067027c45241a188824f32014c029068606940d085f3041a4b3480046d3848e2292014c017004a02b40144183828e11f2055c245018252ca014c6c10052060c055833911560df48ae84c925c6187c128940d1ba102ae01480ab04aa1b4c0cd8eaf11c11b4e0148255015623241b788e088cb142c7f841f3865238da0c1c029029601fc12080ab028a060c144883311a2230c45c84e70652111c4234029805205140a5818303d2526c0d088b1118622e40508f831ef209bc7cc4183834e06848e5402983d2526c0558017005206840c184ff09f6066c45888c710e20cfc369811d112207ca0c1c1e9293602ac0d181a50342060c232891d03363de47c188d1117a22c44618833088e52cc05a887105fa0cfc11a88b9116a09bc421487186c623820c1c8710305238646888bb917a1bdc470418383d2526c0d18147027622ec45888c30142060a438c1e90156068c0d388710336051c73c4871815623241b38369281a204c21a81e9219e22c44688871116a230c05088a4910f063c44348e581424be246bc45f251502ae05588d691bf4b6c85748c18c22187c11c40aba58e02aa455c1590d822302452c835017a17ea388c2db0e21228635e8a08913b4b8429746bd91ae1af405582e10342152c00f81a711de19fc11e86b305fa1714143879b027612aa441c20d0c3e0812423c8472792059a423c09d1d1d1af635e88ef10660c8c4628847031e22849ab89dc908f0d3c1a6818f10f11af64778833113a0c2c17e851b0156211c27986c3064615442a58543002e007c0d381a1004a462c20288a505c21af4a5f8287075e18fc07f814522920fcc3a0881d0d9e176444148a5815600a42aa81a10a5a1af49d4489d91de2314014801f0a36063c1ba80ab0d8615442aa81a1004a0bd480084050d7a117c44e852d0c32521244ec543002e007c01280c90156152c2aa81a70a5e132400c923b04aa18b42e280891025220e2a18017075e400400f854b231600844da88df087e43ea43fc4510ad1211e42380ab1429211e4fe88ef1066068c43f833b06c622941a7851111061cdc89a92df02f225f408f8281108d220e85789e290ff23bc48989fd106628543ff897d13c63f3c39b913525be063c45245db8bb61cda423c1a3034e068416993b905fa0a1c08c93b486c705641b14843869a11da41ed02320ee09d482348378de626a22eec6f90dee28821b1c6c306e245720f9d0251ef207cc816431188821772144c4ff08c907a618881e911ae0bf40d381a105be0a2432a836511c2236c0cc890a83d3249c188836511c202ac485831106c607a41b0887910ea21fc0eb832706be220c1a4825906ca22ac35d81990326227441681510e7e4c0a0f4c31106ca23841888361003e00941b180c902a60d7c1a481e9106e064c421897903f6096435d8745283a243241bc15303d20c441b0801f004a0d8c064835f002e064c0548843106e23c441e88469087005c01280a911d6210c41ec245017a4f5241bc6bb02a60964472831106be0d24481941d285220da0f4c31106c2009435d835f0692005c01481a111ce24fc48f8923064e096448c9429032624c408e883d01523b0c04e810303d124661b0893a920725f4489944f12c507a639b8f7703d23de241bc31106c20d941b1891911d621d44738903106e4f5c9b74927921a0c441b2835f06c20d8c1a4895f143622844bc893b0d76054c12c941d11cb1d140fd43118332239418886c31256249c501492b862223943608a14924f1bcc50d48e58622239405586c10d86236c48bc8e112171bcc46848e586220c1472f4311802e069400f81a7004a239419c88c906220c6a472c8e51162066419b883311b6234427990ed0e6e44d40c688710a163f7456788b491cb06940d388e5063523a61ea924691cb005c00f802502ae0c46054831091830d8c19c915c912322e4081883281630cd400b81a50342009412993ae8157239405880ab05b622441248247116222d43b588c09123063c47280b111d221fc49686f5112123a605588e501620c94166834f22a902c605888da91cb02c44728199135123960cc80ab12920cac0ca818f05b6212c47488868157066445e80ab0162239446d40ab8162236c05880ab01fe06640ca818f0276245c0d181a71352212c44391490e6e44d499e8abd06920b044b440ab833202c446d80ab117a239612388b5118a2302055c90b0656245c0ca818f1096221c05589af06ba2392151c675054502ae443884b002e0684012851b25ea249ca0680ab131202f404f8f651ec609bc7b449179216245c495892d831e0654416492b865624ac37a886d832a21b2495c34f0ffe24ac167915492570654423491792161bd4448834f122d2246495851b0ffe4bd4448834b069a248a495c18f1155224619587ff1122) (ReplayFast.packedGroup 6 0x25564e381b510d5253e1d483a7002248fa498c18f12620d444a78897012e26ec2228951817e21c24a7c931032a13a41c586bb0712253c0a985170e3e1d140fe494f812e20bc4a6c1b5111924c604b891d9396065448bc1b510dd21ee1a6834f10f523ce060877091df202c93741b5888a06d2475c6070371236e29e840491770e9ca44857d0da922e6922846a8e27030c438469386160c0c38940978896025c34988bb012e22e434988db114e062c43548e78c7e15a246dc4f7242d23463939394917322e4349c693012e063c44988bd887606d245cc8bd0d26025c45c818b0dea22b245cc8bd117221ba45ec0970a3614bc27c818f105d22ee0ca882e91731bd4349489b90161f2424848758f561062349c199012e0f760c78888812f112c04b869310ea09fc1ee4875812e21d413f8435110f02fc1a78870836b0e141c490af09e206d2438c387071214544384875869e145434980bf267a1d243da886713d121c67e6933c8d27145c1c3838910e210d405f869290e321c428b835d0d76054c43a933d0e8a202c0ca84ed10ad21d604b887109ee27444ef865312760a82438c0bf0a2e39dc3a487b510cf0e1c1c4843b08591a4e21687bb0e9a39da2a1d25708250f7e0a9838b071212fc3a6817887bb06644d843b986464d5a04bc38510e21a4c4ff851910ce13d422a887507720f747658ecf261e13742a18097017e40121eec51502a60e2c1c483dd07be27940ca886b017e10ec04f84f11dea213c3c148758a3213d422a8385070e3b849568edd21d213740988129074a48ac04b886d817e402a433c69311361a4c4f8834f110e054c28a819511762342349c8710d2621b443a834f02a60e2c1c4819510ba4cf428a88670e8921b6436819510c11a4e43888b9117a1a4a45cc871117a22e2468c745267922f6279815307160e2435c8515097e0d3c3a6933c9173054c1c58387071222e40cc89a5132202fc28a88670e8a1ecc8f681fd086624a44d885f9209122e60cc89968d2714540cc86b902a60e2c1c4899710ea13cc25f874d03fa2af44d8869312d522de941878290e322dc2888153032a066445c8727117622f427984ef10e122f643589ab215e279245dc727070a0e2c1c383890e3e1ae41778edf1d9a21ac0b383dd07c23bd40718de291730664288838b070e1d143e492df0922123c08f866f117237344b548b98e8a1ffc45c8195117a13cc45d48bd8e8a22f245cc7ff117222f60fe8a2291730b6c3ff819502a60e2c1c486b9097e1d0435988b9029a03fc8a488bb90ea1bd443748b9810e0e141c383ed244e43a245bc51102a60e2c1c48a170d7222dc25f8741032a21a49a589de916f285c279819510d122861c583870f9f048424887cf0e9a4b7a44dc1991355221e276819510d521d60ca8199109921c60ca88568fa34a6c3e8486d88960242425c33f0caa4d22421c5070f0e1e3c8c487d3085e12d429442198432210c37c86f71b91210e10c8d730de635d2420d46b1b49118e12f8462905b076412792ec90170e241c5871e90030ff40bd87450e921ea439287b5082603ac1e6842c8ff7306c37b8c0a8fb7340c6d786451b851f2e27888088f8f077c04c475f860e457a256c4ad0ebe473200bc01712611bfe00b86fe8f8b005c45c4785802e22da3b2c01711351c7600b871c8e9f005c3fd472d802e210238ac017100117b600b85ec8e27005c4054007802e001a378c0171ee918de00b86368db7005c3e546bd802e23aa342c0170f8d199600b87c48c63005c4734231802e08c2317c0170f09177600b88ee8ab3005c3b24555802e1d3a2a8c0170e59152e00b86848a87005c38a44d1802e1c4a1bfc0170de10cde00b86da83d3005c3ed41a7802e19920d2c0170c61068e00b862e832f005c2ac402d802e00b2058c2ff0da218f2014c5ff0aad005e0148017066e22f200bc8db002e07a40cb80b081a70cfc3344025863e21c200fc0a326a63f3a00bc1a3003e009400b82510052034c37a86bd02be21b20d1c01f004a005c127825111e626bc0d1899d10964af439b913503fa221a0d1c01704a222ec00fc01f002d009600b81a7003f06940d1860b06de08fc00f80251d5e032a0d3c017005209444d485dd034e034a1b1ce030335005e0148017066f236c37c894d11a1005e00b82531179069e0ca88a081a717745074017802e00a446d89170332095200bc25506fe15442a58543002e15540128337034e0d8c05480d309a24ca442144d184aa0dfc0d384d11fa215542a185510a960d8c0698017004a0cdc0548241105a21d405e891d1bdd20b62fc81d7129e154c416494f813a210e4218dee90b713d442d494d832a1af2425c1951095065e0cb8917066f055c19b81a6906f0db444845dd8bba20dc4d749499c6e4c0c63045cb8c56172c31645b380de010c2bf85b292870994972493f8cf6099c162493b8a5e051c825493189f6194c9ef85ef0bd21b6435582ff0b76416c2ac492f8b824dca401c4ef07fa12fa049c093100524b6127915a92570d14a5e49278ae215bc36a492381e60a6c09146938a3e1a4a48fc65b05420c6245bd0a505b61a0430186070f8e1aba37fc8b70ca61bfa055c441015508a61ea82288d2704cc3494717800a1c5a48cc0052469024627a8090890b0b6c24248d989f62362489c3352785222e1b7888a921b)) (q (ReplayFast.packedGroup 6 0x11ba2adc2e10d5d12563db843283b707740ed928a8823048496f8e6509290f762bb866882570f7420886f3025506d61c2838b09c211aa095c3dd082214242ad812b0fa2064c4cb89ab134a1f0c4c58147088e06d23e8c4110dee0f72208c3dd0822156a3e1c4d10d064efa208c0970326267c20887d1068a1f0a3e8c0970326267c0c3889f0a2e054c35d838507160e244f686f51416414c31f89810fa11f0e04b8df91409104637a8a0a87bb0f74208855b07ba1f0c3f08a17143a147c42b89ef09c20ae4451850b13be4b342f485ef0e5a1b9c2fc882e90af156c96690530bd2069c426c60711291f86095855b07ba1f0c50089ff0ab604ac15c889902a6110445b84e313a91f0e20886f903262692208c09714090f762ad812b012e10443e187e110920f744fb8483133d0f7635c84e5109a0e2c1c4850708820f7429489350fba3abc3c081531131213627286b907160e1c1c4851f0cfe120c97a856b24f624a42fc88890a0e030c0a99277086521264ff848313551f863f089ff107f19fc28f809714160e1c1c492f50ad649ec4a0887b0bf2229c28380c308661edc0bd48398a0e20be21c895e8fc31be4192809713ee023428f895b0cc2227c1a78fef25ea25dc49b82cf048e45523e1c12b0ab6104451180971422064c37c89b08b73142c2dc8834882310444f4841113aa0d146fc9053259a1b743238577070a0e1c2b5874f21d1104604b838507160e24966930120a613442ec89810c7e1f8423487c30f56104421c89f70f9a28423f0c9eb13ea1f36303856a8ab704ac04b886510c2156c42686f710de21a428f92f50cfe20fc93d882f10ae17b621c891c8ab704ac430855b10de120c434455b812e2194283838507160e2435d86f310d221aca14833910ba527442b84390ab611a431f858d0dae20e405785d90142382c92c455b812e4694432439386e23fca095c12b0ab621341c9818d105d0e4e095855b109a0e4c04b88650a0a054c2f6886f0d7621a444d88ef10160b8c08f81210cde1d14424835f058a0bfc9fd8251270620fa2f6c12b0726025c432850507160e1c2f6866f1f520bc43f087cd0a5117b6095855b109a0d941c9809710ca141444386e88ab7025c09588650a0a219c37c88a110d6212437b886f10d2429434085f90c0e182c853883f0bda156c41c4867825620bc4338393012e04ac43285050166221e2fc844112bd219e0958097125621921c9c12b012e219427188568257025c0958887072626049808a048727025c4ec83932312143443380bf12d90e4e27f838507121e9c3de889312f20e4c20c4893812e0e141c580ff022611ac4f648879262061c44981931316110444349318a0a04ac22384e3036a044c36e838507160e242948ecd1d9248820dac4e3070a0e244988288825704ac0c981b50a0a261435c86f91316111c1c58389030e14a444487dd02a61e020dac1b50256261404b89d9012e061c4c4808d113e25e40a9851109fa25ba4c4c0970d720e141c58389030e227c0a985110f061eac4c3c43b082525e604b809b014205c41a0890892d30b8c94741b58256064c0888113012e25a44cf86f5142206d444f81530a2225ba4b4c113022203fc4c2850512f225a41c2838b070e11ac3de91791f5219bc37c86f3111249ec4d8412b812e0e141c589e51416111c28284e3025603fc08991b913e104ae04b8a0b09c61414223838507160e1c1c489870a521f743ef91790f523ea424884130cde028448a834102e213f40c389f1114e04ac090897e930f025c50584e30a0a111c1c283891261261604b84e509de27624c0c097130227b427489d89303138427189d092df025c4f6896f12b525e60a986f912f104ae27081530a0a04ac17b897d1b661f724bec4410a5104ae2708505070a0e2c1c4871f0f021f7c3de852908d2112431f89c7142e0b6c0954979932225bc4a54971849200924b7c6b9070a0e2c1c484eb0c8a1f4245cc38507160e2427088b892db061c44f4969830e225a4b1c63f291d257e1c38389231e10aa4a8c6f90dee288a495c6f710dd1b761a284ff0dba0a240278479075e15e4495494d87da4402231c2d508c524c604d86b708251f3621c88568a8745e43378fa887bb0e1c1c48441018246420dac0b30bf249ec337809707160e1c1c48eaf126e143424787cd0f6a03042194097836a06641ee81b50332150c4d88097130a10fc48e88c5125123be1c5838711dd226e35d850f113524761ac8712916f0e2c1c3838912a202fc28a82f7116d150e0da8097033226144c58445033206d44c58543109a062c48e88888a871aec28984f1070a0e2c1c48151013e150a48ec35d12a1245e0c688ac91370e2c1c3889a91d714648c647cf8a221f3a45ec6470aa106d604b81b5136e063c449843f110d22361de901f0a7600441d541b5831e06540da4871875624320dac8710a364bd404b81b490a30ef495288ea836b21ec42881b5088a25444174851917a2142438c097123a22344a688711262025c4ae89c3114610dc48b495d89ea14bc265865327be5404942847e929b24c427a9216911b063c21a88711262025c446891786a22542446c94d105e4c044514871922e025c4ae89cb111a0d4405f843b10e12576222895d06a21bd44a888a692bb221c45649558b4e0a4248bc0970316255437a89171395) (q (ReplayFast.packedGroup 6 0x1e043de93110fbe0e1429484690c7e163423190ed11fd118e223801e818f0f7c063812b003e139c0a8838b071226c435d85090de61e044d58737092a265c299899108c623bc33a896a8a6704ac27d858113163f3c47a44638256007c2738389071605443c087bd0e6e0e1445c936f08d203fc4a5863f08c51256095801f09ce0e241c581510f021cdc24a812b003e139c3eb88d9129603fc3a1449593224dbc208894a892304ac00f84e707160e1c70f8fa887bf007c283849507be0bdc35c80c7090e120c42486ff092226421efc0c707be14cc24a86b90ab6228444488a72852020444b81b51101156e09589970b6227fc3a2942901021c9c2ad44958256054400f84e707120e2c24a45b1957a2262299c6df0256007c2738151070e0e24330927b016608c433e85f90b82154c299880b0f66110421545358256054400f84e724f619bc47745338a6a14cc1c386b90dfa20a43fa85b11dc5154e8c583c500ee37fa1efc3df0a870b6c34090a506d638c430386030aa6150c0cb455b93d64dbc4ac45538b821aca2a1c93f274a50121efc0c707be25ac24189750256007c273838907161ae40a88505092b1e043ee897c87bf0f7c4b5897f285202044b981b5128d0f7e1c383890d0224e470190a5214e140c2fc83df08de38c44a091ed01861252237c6811272132c21990a7214a181c301837f27ca065a219c2671dcd0f7e44488a725c6184ca1640c7803e1be437b83df069e0d2c0638951114e380c4bf40c786960d341a782f7018e0d2c1a6834f0866221475789248867380c3408e3110f5031e095801f09ce05441c2838b071222b44a28983018e280420c850509f64f7c3c085810bb227a43d3846f1235031e09b80c7118646fc8e343df803e1bdc1ef88e288234eec73a865505c20dfc34186ae87bf1044219801f0df21bdc1ef8491847a0dbc3308081036a007c440892112a610e43894433803e1be441f89508823007c37c812b09ce10cc208895113e227fc0da850512ca0b84248897f1142229c05982310bf219644af843d0542271a248c12b003e139c852938b0bf2271c21e895e882310cc00f86f708321044040801f092214142a181b511da16042fa84c1046224e444088a1128d150e00f8505120a16042fa84c1046224e444b88a112e512464f581b512b11046040854309222564040801f0a0a10442ad927b1c62220449088a103ae090c4a392c50aa5156e095801f09ce0e141c583870cde19dc33e8fa906fe1f244b186d48823007c282812b07160e1c260893912a6251c7e788a10e6e104444040818d8228dc73a833f0caa130c26085ef0bd202042ac83070c7a1b9c303837e892304ac24889ea8a87232c09581b50923124439b8fcf13a1124600f838b070e44d48bc8fa90cde49ec718889723da24ca0dac01f02564dbc081873b0f8206d220cc9f50922246c20c89e8892304ac1c5858d10c618fc2b48966883304ac00f84e7070a0e240518fcf0e7a1cec3d587c1083206d42ec81031cea259a219c01f0dee1be409584e7070a0e242488a2309f64f7c2c085d913d2246c05184331f9d124637f801f0df22372247c2e1123d10ce43a873c8823150c93d43df803e0f7c11e866105fa0dbc41f8df9112e24cc2f689d087bf27d451193df002e17bc2f480978d0619e40cb401f87be025c5028411133e007c50886bb025605441c2838b07121bd450589d909e21e0439b87a70f7a10cc4ad8e7510c61764484846f81461062219c12b09e2025c21989090b02163427d863f08de27b2219c12b09e2025c1c2838901464a4c20c89ed0bb24f7a208c0970256104427889d88823025c1c4838b003e284435d812b02a20f7c25f874d031a07f444f43df812e007c2898a10803f025c046809707be25dc24789ed003e27dc095895b26de516c39b8433113d0f7e04b8a0507be282c208899f0672123c4f6812b0716212c9a488e712b5104604b8a05012e124444f834f003e27dc288848f13da0f7c505812b082225dc425895b26de1cdc89a817923da1f4449b44118822025c1ef8a0b003e27dc248889f091e27b4095945b12b619542ad4411812e007c4fb8491113e14441c583870cde1a0420889768923025c1ef8a0b02562814701927b12ee19dc33e834b13b23abc118837f126e17d473a890912b6090c423448f812e0f7c50586ff140910ce286838b070e0e248c491790922047c6ff848f016a19bc99c8432803f1edc28f80970dd620ac17e836506de267c49b801f0c0620ba00fc09707be282c4ec86d70256025c1ef8a0b0bb2007c2c68908905f025c41789ed02561edc28f86eb06ca267c7f7897710560f7c505863f111e256c3038336905f025c3db851f0dd60c2c17e882b07be282c22a84fb262e181c36d47e18b9a45fa3dbc0970cfe2812334c603115d0f7e04b83df06e2148c37582f5140a19bc33f85f90cd227da1efc097113e025c3db899f069e04ac27986b902a20e2c1c485150e3e0f7c3a291ed126e28143e8c36f012e08f44fb8121259225da3dbc12b09e61ae40a8809707160e24502848313ee1edc44f85110e3e1d1496f91ed12ee4b2449b47b7812e281424189f7016649ec2fc866f0cd304ac27986b902a20e2c1c383890a1a1e0c33487b5023e4ec42194669825613cc35c815107160e1c1c491d288df04ac1c2838b0206) (ReplayFast.packedGroup 6 0x17e43b248b98ab253b20fac763063e0d340eb81f52839228e053802c913f0c8c18f8a84912f0ca41c8488981e6003e0918733001d1f0627384e3156508be757822e8ab7156c5fb47078b521a822f6c5ed1171156e2ad81990e0e156c3e088c50dea2fe23e0c55b0e0e23144444707913e2f1c1238b9a8d0335ac1238cca8ab7225c6dd8897113e090434087070ab631b40c98ac50f8206346df92bd10be2d9a44bcbf5113e1a04383855b04821bcc5fc87c18ea60c04171860b1c62225c249470797e61bcc3408335113e09045fa82e30bbe2fe2340c7070336227c3408bc704921be463646818f82055c38381d906821a0446486f51b7e1b0c1b788a291931be434048b7a36a18e46d846818d021f0645b889e8e0f227c45b88c91d5e1f0438348c98f82359245ccc13048e311245bcbc7048e1be466348ad813e1cf43928852914f0ca40b34833888e20ca451c14f063522868bb90ae913f16c45fb471384621704170938e8b6316c40cc871290d321cc82c47138b621c4c46288890dea36840ca8ac9215e1cdc89a818f10ce21a2444cd6b031e2cfc1ae8d51032a2224550489b859a1ad2389c5b11136063c41d871317c1226e2d88195149922661cb84128f931c949e74713887621ba2d8c5b117e51c1e37a8dbe8b730d343e445b18df216c42dc87070e2631b40c98ac5257a1cdc89a8dbb031a2d9c05f8e77092236fa389c707066a1d4c6dd47078e0e064c22088990e262b1c6378eaf296602fc5b44899831a1bcc2488ac916d631c404e80bf1015225e8528e9d0cfa4d9a383c3350ea6063411787128bcf093416e87068a731c2429c45b99ace359427285b10f822cfc28585b90c1642942208d130bce2af2340c6811ac9225639393029097082c42581fa907702fc41d48819fba20be8d593028b6322042d8818d032620bc6638d9d158a2d9c1ac888986624d5a417cd9f088e3324563883316d11ede6648c6f16d211946cf45b185c606340c988890b62331c6ce8ac518da1edc717882e8b63221c2d880bf088222944058a7491130cd412985df1112331c6ce8ac516ce36fc449d3d72695222644486f31b41222622386f316d62b24665809f017a202a443c8870142027c530488798b6027455948819aca327c6a884e5088e220459f88858a16190a440cd65193e2204223809f0182202a440c187154121ee16686b28bf710ec05f85fa90eb030421d824710df027c405486b96d20d3c99e8b6890d34cf45b54801817e10ec400486786a20d3c5b546e9869e1ba200fc62f24f5003e00f800e8a73007c29c47ed803e1fb2384c01f0e111c0600f870090cb42bc39e8725013e218612393ce90bb112c8f84857869e0d34588484b91a21d12424c2cd1225211e2ec841687bf0cd41ef483fa79e2c4241cc515017e0e42275c4eb0c8a5062210c44b084120be12281d71191202e8958e708bf717ec73b47f5848a00a23e8c3f10b4e4cfa3e4c34b191d1a0634085b88f833abc2dc42eb869a1f743f487690f220bac11047b7a57a4d2c62d47838cce434234bca930d2d1d0e0558c6e8e271bcc6e046fd84a60e0a340c36f0c16093c8b181d91c62359c2d4868126ed1ba61a58b2e8cbb111c29445ed8492517a2dcc6f30df235aa2d8ca35162202ac57e455b973609145c2455395fa0914588453589fe12ba299c67d037112fe1299408892b142421c83fd23da030c2ff92a689230d9430582511c624294a04867d08330c049bb414f83b20dbc305824f1c62458c0a786390b521554496422f8c16381c1b7824f22c64d7471886c3066a08bc3b543df84a64fea1c5c2e30bbd0e262d38552870f116c0cb4385816a314a0dac51f05fa0c0c17a93170f8904ae28f845509f61b0436a917f0cba0bf418187c5262a0bd2063c57d074d007e0da85f9018e04ac00f84e71072277a0dac1b507be031c00f812b070a3f4426084af25c617644ef920b121d0e16063812b003e139c0a8838b0712287435d85090a661e043a087bd07be06d406389df0256007c273838507163f3c48784af0b1a13ec31f846913dd06d61c3801f0a0e0f7c063812b09ce05440da86031fa21e6428f866f08321ae447789fa8833031c50b41b5803e11040da8387818e285c063801f0de628720dac01f0a0e06d41ef80c70256139c0a8838b070e0e241b287c5142e1ae43c184bf13f61ed43a685350856228c2fc92df0eca25ea0dac0c70256007c273815107160e2420c81b50a0e285c35c91a6836b14f429d83df0672124436d8337018e27bc0da8960892317bca7c43df818e0f7c4d2446389f6069c36a43df803e031c1ef86f7143a141c09584e70832257c2fc82f50dd2147c337849113f51066063801f0872277a1efc0c7003e0f7c37b8a1d06e20dbc4ef88a30bda24f21efc9a5018f0f7c0638419092a288c35c812b003e139c0a8838b07120b8c2ad891b257a118c39b455b8256007c273815107160e240c68913115a16e44a244958832007c063812b07160e2437993110a661d143a082e3260624540c68913114e20d44a04463892a1e0220cc0c728520f7c2318741083214ce095801f09ce05441c583890d76142425f4463818e50a4095846313a23f3c482886303e6255a231c3df02564dbc23189671cea27a47e785f312351256285891688c704ac00f84e707120e2c28481510d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c9c643896515191ee647385f50b1a191c4b18581098a1304261863f10c616e42f9867726d61bdc09790b12636129c04b83b103ba175c2fc896b063e141c3dc896d111e34c441f8c9692db366c41f8cc48f730c7ca718a7d15762a6412380c1059e0dec3dc81fe92d733fc6438a8d0a0e0304191839092c71f34334819692c30d3c4b148e7a15a1be447348cd8d0a2332473c56b0c0617e411e83490cfe19843e68fef0a3e4bd447393bb032e170432c86aa91cf25844b58b25162e239c18f850701820e4451d496b888e0ff405f8e2a92c7091c4b148e7888e2c9459a88e7063e0b3c28383fd0182091c1bd87b9085d25866978cbb16b633f46e6824712c1259e1fe80c31c552596123883292c74d1c41a4961863e50524afc5510365256e8bb934a92b3344468783971a19255e05f80c1161123461f8804507f1084e28f92f48367093c0ec833b0426081c9d6862510e606cc46849538c5618a42dd855492a3169c2cd83f892971cb4415494788aa129403d918c919b19fc35585c511991f861a8834b166d0bbe51e883514f907fe28383fd087210b20b1c4e702a2141c71b809f07fa058c17781ff0fa917763f085dc928b02d47f949398a3e24e2492c4e509ce2a9a466c4550a3e19fc46689251055250627384e1153d24f62548925894a04c48f148f59ac633b49b78aa889170d0c1b6848b11ea24947f949379a1636dc9b78ad2926b49941044467a056119c86149338f3624c6a2b814c9257351c54d936f19bd1486097852121622554253483783b220da335c66b0d5524a66aa809f15492496024905e914718d42524879859e23ea119ccf3155e040c6c3418183ba082a087c6c303b221e2041c341005a02940878170801319fc37285c5001205043594009830e19fc28f86c30682055c48c84a921fa228c22d845d014a05c4087802d0ce602640c080cf00120c6c1198485010517462e8940a91bb23745b04921817e2c5a48fcce91ae619146af491d8c06175a48dd1c7080e1212451c3410222098445149198986490248bc5d7032d24569ce923107ed08a604c90fd0806025a066cf5304520334873490f86b65392484c449088e360a482c45b095123fe224949080830104144463d88b618f245cc1311171228e0b880a5814a228a47ac5f3125923b627088ec91e710142a685450d3108160ec824f040923be27084e316a523b62718d9a91cf4dac58b48e3968e1bcc5a248dd8c8a2c8a45cc129005922be5ba86f316e5227e129889b86be5102435cbf50ab6163411882530be60ce4431940906124bb2433c3550fb30ca49ab4799832608c2292c7d90a491dce3378e308e8718bc71846ed8c223fea340c5590c0e1e622f6cfbb2192035c80a43c3a26207f2118c55b04624ae434085ed0e860f0c376824910ce316c53083b915f91bb659f80bf0dd90f0e3a185ed0ab608c495c8681110e02bc45788671136227c19083c316aa2acc28b933d017e1d1489a838d0e4e1e1c21f8ec306f635ec6c982cd1b3e194c15043c3a572221c44f88b9215e11dc39b913510d642bc39e87ab059a4ae444383c30ee6171415093e10d6619443e883af26fe021c2d383f88ee713dc4ae93e90bb21b5432883a700410f0e857873d0e4a4ae444384f7086a112c02e87cb01e202d441d87730daa45fc9ef865105fa0c041d3823f04760f0c31094ab17a922e62fd8a34915f354459f85fb1ad51dce30f8fa08ddb35446228aa1167e1dcc6b545ed8ab608c495c8681110e02bc46285ed0e8620ec0678f6704fe4ae427b805d0c3e1bb48bf489f98b617ec57e489b9b422dac63880a108764df242bc0a10bf51d0e0c782308d0306541184677868637e2118c23117e516e61a185f3105a163213bc24910b108c613b82310335164630588af25ea1304718867d0cee22e41bf93e48463164437b82311d5e2fe2118c44110ae164437b82770bda16e41188da1159231c466580c10f9516e65638743199108c605985f90ab609dc2c886f70d02215c2f68441110e1f04040846f0462227c2dc85c1113652bc46e8ab291371c9c3c4889b06f523765308a7503ae141c1fe88f290af164437b82770ab6215c0cd48d1923208e2465c5f50ab1215e2c68581099217cc1a18681049e07641b6889104fa20b2340c8571b422b243408ccb1193027ca0890ae90af49ec05986330bf2181c3018197066e194444f8d9f158e3324283883f81820e422c8c2770336354413b8aa1088e1f042ad85911ad64c1c6b3883f188a53ec981483f868617cc2c6886319ca20b40f98c9f0f6f1cdc374d1892835164675780b3193e17e430386030a0e02ac0608c4507221634194833719c909de2ad84ff259a16042f785e911921bdc46582770b2209243748da110ce1dd45b546e9849238c431785590dd2367c5b48775814221622c8cc7118de1564718427788824b342ec84ff0b0217b441d88570f6e4a8c468859104ee142c1c680a11b4109de95184d120a618fc96685e90bde156423786070dce140c0bd838d0e8a026c0508775051233dc69480ff04ed16465aa8b11014220fc2c892f891a3215c6388c1315fa309423791ed063e505461a441589c60e5c29486410829232e2ad82b917f123262ad92cd0bd217bc2ec84ff0b02354462280a1030e2cfc28591e1017e1e9c89a918903fa2af49fc8d6b1a26) (ReplayFast.packedGroup 6 0x2534062480d866a4e22321c4471109164e21c864289270ce497a84c10e851076249880d0b250b5619f86551cea0b5412f841c904f2b443798ad28e971d2c4138acc93431c9c40a89a08e8719a43a185ef22fd274e32386e70c0e065a3b5c60b214a1daa0a7c14f021d0b9e1738e3693a34b3427f93e70aee1a0426849cf8b1a19a493d80b30b420cda4e6c58d095e19a419b84c10c0e3f42145c30f06020a2a4e5cc131f9e29d24e4d4a11a2d271e9ce8208938b4f7c00b85ef0bd2152a161c6b3058a0b0c2dd93a49387191c35549c186a20d3c5ae49bfa4162aa24dec4fb263a04aa4dcc5f90c0a26e24ddc9bb189a1be463e49bb8dee1bcc62549b98dc61a14a13441b872a0fca0dec35d226a207c8f98e77023e02d420d81bd0bf24724a0086e2936f116c77349b5935e1be456a49b398f61bdc62449b181422962339c6090ce5238e47186f70df22dda4d7caa70de62aa24d6d1771321196622385070cb126ae2328a68935339c47e78c7c934f026c4d2d2eb23c1268619894f31ce203fc04d828b2806082a4cfc43929f5178e28585e28e7f054439f90ec933b0544876832d0e7d266651d80ab1605265e1ad86bb289d2656a4a94292939264e0509496929b16949d242df8672195473a886307060b7c183841c8ce716f431543e384a60f8a245c67309151f2e12487ca90071ae440141078076041a418c50510611a062a2868090d70f844a64601863e18023f0c34f0fc116e643185b88cf7002443544338cf610ca422c6a310891fe62be87f891d31584474483189c220c20fbc32d03ed264627385288d7b0d1435e498fa3aa2a0a4c4c34d069e2c524b9c669067e197c19b84c30dae17bc1bf872d2725233637c8da8916b0c941918ab887370e6c2b5465f867e0cdc36c45399a9a1bcc6a5439b8f9a180c466439987360e6429c46598a521ca42f34403880632922f3c0a1048a4f3a201c6f3194d09ee19f865f0dad093660580a11935078ea618ca683234eec32c81968127100c0f14041807e010202dc3d900b500be01788b5182901560058f11040d0026004827b049a024c4a189730322084c4898361049a076419a841b037a182402a889b239212ac01891bb27b506460c9944710d2179c0c8497b8c06065a1f1c3350296177a0e6c1cd256a167c312427b92f6002413d92dd01260cd444d898f00a212bc2f9858d2782130c26086290b7a0f8c4c4498f8a4e113431485f300a126269f584a4912f027c453470999aa1bcc669453d8a7a12aa230c0c1017e2c5213dc009066a25ec049818d04f6177c6018ae9173e12545f2427b80120b740048193012606342fc850715d229445f28bad017e225a05dc461066a09ec1c040b7817602dc38448b989460532029c13b027e014c45c497fa2fe1b5c27d930492ef09c48184943805e21dc45ac5d926490ede1db859b095503f618780fd0ce5209629f91608f731a54163453d88b61a62280c5a727d501b603680712559058e22d816285df101c94682c6826b04d44a141638d1a22d2049c009066a50cc004833512f6024c4bf83810612218ca03409392f6002419a897f07020c1c18480930b8216ec0b188c712ee17ac94e93a30415058e3dc8ac10012063424184411311024e004833512f625fc1c08349061a0c2c18483070f72063424186b30cca1a0c94e86250416026c049898f02c6231c29e41638d66199431285f90c5a10d433785270a0249ac24e83f700fe058c28486e3104a1c9407580bf12c9058e4c680eb0e421c8c89a87270f520bbc7388db902c636b24c7c52712f625fc3598665089a18b24c6c0bf01822c624c4c965110a24da29ec9890c4a082c103860d009214f40df498ba766082a4c4c5eb0cca261634286aa930725e435a49819ea23eec07090c892ff0b8c004446788ce43424bdc253001125e61f8897507f125de04b86850d5d25d602294d492e70634004496fa4a212920c8c24d03b20cd4959819082870edc359814307ed259657686f315d524de5d186f31741243e353862c915b2c643798b168f9332c43798cae8f73064c004448b805a029404c442789ca138c65d400980122f2c21380090dee1ee43e4858d26e2193c220882d00562b4c857809f0e6e1cf489a87251b9a214c5ba848b19a920b6334872d032e181c41547c98f721be429382191b522b4428f92f5215e027c669873d048e1f223dcd36b08631be4600442788620d0c2f9858d105a1ee421880090882109c2f992cd0b0213ec4564427801210c42c6858109f649a426185f3259a0d0c2938426915b33a45528d5f1aea14244b547b9886216342f98343105a002422086f7086216342c084fb24d2130c2f992cd0686149c213802b15a624dc4568cd4884f066c93d83930e5a15fc8498077084d18061958329154d10c6293800904323fbc28f92f517961be469f8da91a12334c1a582cf063e091c4b0837b16e61e1c05991890bf2141c30040098a4e00249b5819b00121ee422089650a12160426284c10986218c2dc85f50be604bc858931b094e19bc04b890f076207742eb85f90dc620943da8431085603041fe8c9a801300244b6c5271c4d25ae27381c492cb00243dc8bce91cf230c2e2891a871f355c3798d58801319843dc85270882066c28f92f50cc2033c4ab8009071d1ee629388e726d61ee40cd496399fe)) (q (ReplayFast.packedGroup 6 0x105210ec101091e0254293819b012a040438492a3194a087422087128f7f19fc94747138a1614a471d87dc8e132c2458b86f701022c62080c1010e26025458a82dd0d921efc40687088f7f0b7419986c9182e064c53c809d0e12177c12080bf0882202a389c09502022c5438982dd06661c2417dc5df101a064c1208c19017e110417d47138326142c19987d70bfa32e422385290fba1f7c89a87270e251dc660480bf088252ca389c4a1113e19ec96f8c92820302543898b1502021f5c6598ca3199232e41a786f719aa09ec649812108721faa3b7c9cb19691c4e08086910443088465145fd89ce138453945af85a604cc34a82c70b5612aa201c8a1080512d60bb8105820a0c4210ec4e509c2330a080c21d194502560808095096a063463f44b5831a12d46538ca30b5e1bcc4318ca48b5f328c17084b5194e326c605824d030e29bc3798fcf194a1cf432a8e750fae1eac2ec8c9d0542404464c44b58e26328a250ca792606305a234d1772605108e2a392ba8203040404a818d1749100604f809d18450ffe5d886f3175d04060c6809502021c4c5e543998fba0c42174c24503ae141c060844121421dc43b784b503571f4c1884101812a108c0c68d75141a139c0a885270d7614241ad84a1001219ec0d582190b1a47544d1863f0056357c2238451132220c43ee87df0202207c8bc87810e4e1efc371914f1f5210041ff8e3708d217f403382e902aa0e620d5c66f03562722250ca0d015626ca211c18d012a2f3c04a8a0d06b614243798a0f0462108c2d788631a3219d42ff84410dc612844c84423941e08c437982e10bfe02ac625865505aa0a846208c2f084630fa507c009082202ac4dd4a0d831a28340c38aa4941b0b840c389af0caa1f5c73a82a1153a2a7c4318a9b02da52dc52d80af14ae0e5c0508f9b0c3e3eaa4e7c5e103ed1126224852891431bdc37c8cd684431bdc66a421d8df2334a04ac221043a3214110821d06ea149c37b86f919aa334c4e782b90129088610e822111421bdc68582b901662a242fc850701820c8c1c88cfa9143088410e86978df23422110c221043a0dd434b867b0a0a1bdc0c389cf15a600ac22088a113211a5e110821d06ea149c0c386f7141a025693d80b306e202bc19f81590cd21a443038697066e025436b89d7140e18444094a0d936602ac569499f8dee2b0a175c4e709c22afa110c187048e0d3410e837502b2149c10c86f9043e02cc93d837109ce17e430384410a0e03040558c7900120cec34b81d504421dbc3e98528843f1be4568421d843a0bac10f88631196283a10fc67b10c6267c37b821e933f139c28288cb0dee33fc22394fb215d1abe4cf8fce843b0bac10e86af180e283453582b9141f1bdc6434a0d89ce282e98188c78e4e1f7c18846af830e1abc04086f714f91abe1ba84110462141432a82e106ea020415087d71cea32a42ec86f70ff632f46588cc5013a105210ec2eb06ea087437b86af141608c410fc8c70572380c37f80b324f629fc2fc866f293a087a505c661118f061c54646af85d6087437b8375118e08c427386af1c0602cc93d85f90cde02ac10f8c1c918f1984357c0ab185908761ba82e1030e195437b87d71cea176446384110462141410e8ac315761abc15084470142105455748c7830e39d42ec87d70dee1954170824706ea1044118850503ee1abc10ec21d01651abe6318c6b0542111c43e841518ad07de0eb81f68b5f0cec170815906d2097c2d7829d077e152a17dd4b314f50bae35786f9175d087e0608441048e0c443ee82eb0ed20bec14b821e8d5f1c4c856465b85c2196c46394ef0d5e1ad413185bb0d41282616d814c82730bfc9064015802a004409c4a078c2602ca502d0b91ea1280e02783aa94034dfca6a49dba09a422a4b9c57725fa17da45fc5a1032d1a7e104820b0afe0c2434f484d824219d49e5471f9c62182c23585a9047111664f2879a84cb0bfc45f410b84ca042c22c464da7b21d92231c66924f602cc2d08462896f17a42f7837f012e26da0d3c6690d16069a0facbab04b22ee20b0c72729be058425b81f489634b4c8504423959a12c4211446b8cd238c497a84c1034510be1fe889882d30ff435d84f102a2040c22888990e3e1cdc3de87b302d210bc205846a8c5f19a44de882d0f8a1cb43269492834f19a423181a70bde18bc1bf4691909a25ca13dc66913b6429c348827a822b12ac48c874f22fd04260848115005926f622a89bc93ff4ef4683462f8c5e41f24fece1b0dc2388a44cc50d25ed10de27483fd086e22624fdc5bb0aaa262a4fcc60b1c6219f49bb44238a1a0ff421b8422849705449498451049527de27a847e8e971d2c96f49f58b8217c431645698c8a15a24f3c9e707790a8e12c82a293e70dfc8bf49f187fa030421d850d0ee114ce303853293df19d445940bb83b20d841298335095e17cc2c684c901764bb24d0c9a10e89205e40b8fce8487090c01449ed89e252ba4f5c27d25d927a61d58013002217924f3c7fd13cb168c4f1c407047127860ab8341021d277e33f81b8919b23346aa49dd888222124edc6690cbe1a2e29d89da84f71a2c317837f04f5276e3038764883b0944305841c93b3365c62f8ec3156d275643182d493a70274619494da1da3182465c6690b0216342fa88cb0982274a140d0a50502) (ReplayFast.packedGroup 6 0x14141528eaf292a18043c884410a521f7c3938a471c6e2f0a3c8d4950c021be421c85290fbe1fa43938791146e0d2c1678a3506f528de54b8e371a5d28d61238ba08187156c0618eaf088228d45de86f9176510be89a8d9914ae37342174427863e3c7a061c55b030e11042828a5d084e28dc294817b069e1f7437c91350185297652e8a57110a138c2728d2e94bb0d4ca5d87131449295e59486f9166928de58b86f9161128d628294bb0a521f7489a92df144b2b7c37c8aea944742dc84f83d91e7528862ec897e936f30ec3798c3c887b08f418389b705fa19fc2b581151232194436c44379b36360c283843d12d5028e0518fcf0e7a2fc45ee87ab086d20b69b788a718ca028c6c944b78f9a08f418382fd136e12dca22882c8163132c05846af89ce1aba50fc2ff29b9276651e86f314751d9654c86f3152d1a5e52a86f314a519364ec8d748b271a5c674456988a215a21b5c36b0cd20bd43268765098217bc36a4389871249ea0bdc5050a521f7489a92df1a1e164c64440c3a5be05ec0618c94943b1bdc6014a1b8a0a34b4649859389c6164a217d135090e054c6b492df0d72343c2178d1094330b34a1f46ef86ca0ce425785f30b1a13044bf86ee887310e45f3441b8762106a50bc355069e345a50ac3430be625fc2354a13831a2cd2508c3fd0859263e6a78d111ab60ff492d493d8cfe24f42b545bf89c652544c7949c828716fc0a14a0f89c21122506c36723d527ae18789ea843f087c55249d9890e2722403c515100d078ea6081e28bbb13342ee48b79f1222da49dc4f51275049e1a7812693af0ce47eb42d5890e0b52345c5450d1520de0ac8836936f19e44db46818a761a024e9c0c5190507de13581f692c702544b149cf8686501a2eec4c50bb922de18788b69363139c2718a5e8fcf2c0c0fe8c7c83e326c4548403d807a4e7c0f887e6807b423c01e90cc9397427c877908120c926d605a85f92531050e3418142935f051c1444113822623624d6c2fd27e1049e1ae8359194d042e093810a9357139c2718a3082cb0594621936f183d05967e781651a9e040c670411d8dee366a07cc11d02b603e2420c527087221024d4c9d710251dbe393876e9347111c63149a1888e2aea4cccabb086e2aba4c9c79f0bad22b6951819a85bf39d432a86b50c3a0b7a450cc790df23122440c881158120be41793828e3f0d2c59a46fd85121bf438f48818326358242fc87d18c5207619f881c909b0ccc40ec2dd1fad202e27284e714cd1f261248a3e8f83264ca3d8af88edf1dbc5c44771a946171a3b7d30314a11b5e30f86d68eaf027c4e946fda88e42522ffcd4325f634da2fed1c90ead14e629c86f90dee3642234c4691321178e4da86f7135d176e1e891008aa73d7c79b848d1e9d14f6837848d21f512d6a7090b522163d447b590ea82cb0cb4273816485d314f4253421d8a7e14ec35041f78cf60b5410e80c5012a156c0c987c1110e0ba4a6b81f71fba1d1489a87270fba12d4981844918a231bc32a94f4896b29842328ab283ef2bf451a855303ee176473a8b6885d30b7419985df088209044528ae485ab087416a8095018a0ba425a85db032600242858fdd0e8a1c9c24a887d135226aa2edc51f1fa217e42f144b585d2104434884950012119463d42e9801212d417481930bb61bcc4cc45db947a2ddc5828245139d0ba6004819308220ba225ac00909061a440c98999270e2c0216ac2d50a1608740628009096a176c0c994950b621bcc55c8fdd235625322d8c5b11575176e004850b03261f5c20885db13b116c6285888118c512d600482dd06b2142c19984830a3e3f442ef85f904823f7405e87490eda428462f4443958227721adcd410de634fa17dc24521410b5610e80c5012a002416a42e9960202ac51c42d595f2064c0558a3085030d6c2ff82e8843b08c40628095043a0a04384841111c6002423289ba85031c2420882810df21bdc6d642818e1210441c7421d818a087417d82810df219ec16a846518f10b5634882d485f7087406282810012119462442d588ca26ca140c8cd0d2200aa10ec095043a1bdc080869116e9087604a8b4282032d0c37c8b72818b2e3c08082e1012a0314199821d0502218c1ef82530dfa002433d8193060e0c241a494d70cb617f416a86f31632325c53e92df0242268216acb1719ae32544268cc285030a0416a86f318350b5614086f305020b5417d850b09ca1b2495e87270e821f7c40e84490f9253d431f917319790bee0c986f314f90b5636488ac85030a0417d84e705aa306466b885f21d90b5617d81930a1639d432a942908220b542ec94f508860d74273850b19521fac4c887df0e4e4c0c3b7812118110bee0c98a7b2546104416a8a7d05f629d4536835d10990a0658b8aef16324a8c73a86552852142451585d9161e2c34051841529ea2c2a10ec0c502020d9437e80c502020d941c182410326120c04a821d09ca16c425a8281114216c43b884e510152286536880b88821f4e1aa871382421faa25ac50515de28ac95e8441135908760628101012a08740408b1685f729eca148a72843b0ccc170808105f503160808095043a139437c86f31612329c3848c9f018a2c2428589570969031608f8121018a3222384c2e10f9a391c2b586030321110e60d8cc5197a32c405184158886))) (q (q (ReplayFast.packedGroup 6 0xae6a4e82b908820bdc3e98a6c85ef527444242b985720bdc9818737226a4b7c3578c8c85ef3044a2d8c0885733f748d581d4841b0834135801f018607fc0048193144e1f044d588c7114d083600f8193018607fc15c820d0a16007c17b8441149a084c96e8a6d14e217e405f87b115790bde15c820d04d6007c004832905ee1cdc89a82fb04264b7465c85f910710bee55e8d348573083400f82b914f22a547188a1913ad0ae6106826b003e002419c84e7224e229c39b913525be324c61c8d2d08d62884905420d803e064c135801f05720026004820c8573142c7ee87490eda1d143938359017a007c15c82f708820e2496e85f905f629921c4c8871156298217bc4e7114e07cc981936f110e18bc62c42b985720bae220849f1156299215cc50b1fba1d14393882f03e6317a106c6ef101907fe00f80c30926141c0d3846f06720b5c0c9889b101a527412081ff162a1f0410688a714521964518420d8e7a1c940d041ff803e0ce444d8241034e0b5c0c9880d092607fc520846f1972111c60b80bf296507fe7ee91350fba52744be41d5865238dc4178165a6de3162082c25107160c044fc40d1866a12fa061c01f018603440828fef0ab6141c0ac816504a2107405a889b063a2ba452884e71416139c0a98c5f26ae0ff40f982f70e6e44d48c4878102ee12240ff4165803e030c068810502b206ac0ea8165173d07560ac81ab0a0e29e47ee91350fba22c418841ab94722c540558b0082b30cd444f4105820a0344061801f02b2084c117855b17764b7c3b7874482b3007c082850b01a2030c0ac81d50ab64b742fc81ab1fba0d6405e8749226a1db43ee82fb01dd06ae64981ab15790756528816519264b7c0d5c7450e4e12820b2c4e713b9056600f80cf020a0344061825307c629445cf832909ce142c7ee87450e4e059c04d92ee820b2ba4068c543003e1a041b280d10c16094420c838a81a3007c17180d1003e2034241855b018604145bc8b9125be1d143939303148104162838fdd0e8a0d640a9880d020a20bc52986b9283a096452241059fba44d43ee80ef90160c42068c0c3003e203456c8ad70156289a066c44108d2289a061c193003f09ac06180d101de3abc15c81ab194609ac06180d101de007c11882b9072619ec75780b5035611046248aa5048a52ca00fceaf057206ac059927b0a4e121c00f81a709f64d542c080af02b1007e75782b90356328c15c801f0882059200fc2b9090e3abc0d58389016649ec2d08669068616342f98441020a07a400f93ed0ae215fc136909320d64d041f480cd07e22f020d5c8cb0dfe141c220816514de302c0bdc6af193505964a085070a521f7c3f187270e4a059452d85e7153903be0688bcb01a2030c25b859111961bfc237823101de1104a54817b161103be2208231295205eca548b3b0cb22bd2068c0c301de034475782b90356069c28381d514f23304220896a83ab034406182b903564fb405a8669003e03bc0d382eb1fde0e2411880b30bf20d3412383911d5e09b42f780b30bf249ec2d082b90a4619a413583430b1a110482f81e90ae215fc34f820d21260fa40ea9341019a27c41fa8d7e83570344059927b0b42030c15c8eaf01de06ac118867b0d120e4c1bf80b502560bac2188a79182e11041248808886303bc06180d1057206ac11880b324f61684344837f02560bac1c9867b016a17e41a682470723110424f80ed0e421c8c3b4872705f6229c53241ab81a202cc2fc927b0b4219bc06182b91d5e03bc243869d0c66163422083911926305c12481aa82b3168429181590cd21b0c27d84630c6e281c30885d1135104162c685f30c6625fc34e40d181de0344118867b04263fbc4c481051926305c9e98b14820b03441188213019e03bc061826b048e030422085270c5e066c28f866920a64b3498286bd0aae20aa068c0ef0186149c218868b034e0344082877d08d5180e1a78858820b2c544c48cc1267a138408240d1818610c42938211048e0304067844103361a2c33484ff068a4b340d180d10aaf184c376443181de030c13584310882155c5998c93069e4cf405f8a150e9230e4392824901da02846964557859e0d2c077831f018609ac2ab86031c6219bc4598b591602138c12480a108ee1dfc51c8789259a1ea44234603962a25c460b4557942a4dac58a8a7926ae32e225ec773116510c607782110862286c5994431848e03bc06182cf084e00943c4878d16b21c9c39290af0bce28e49b58b0081df030c25b82310a0a11bc465859101de49ec05982b90cde17e41c88441219e06ac6048c8d0d5e29b20d5c78b097a06aa1c8c505063e0d341238441018206ac1c880ab03ae27c4548439198660e4452c41ab859e210c21340ef818612dc118846f0dfe232c2c880ef196606ac5838c09191a0d3c1248774835711041a58713059e518421381ab0f1d03be0618591019e12dc118846f0dfe232c18f8527088203bc0cd84d10cfa16ec218887b12c110c64778af30cb22cb20f8c75703e103be0608247059e0094213878d0e4a214c077809b0f8201fc4d792cd1e86187c7fa40c3818610c45e543878cfe1aca061c0c300124bec330856b0cfe17e415286b3059a433c51283871726155c5be43878df20c7c4b08ba0854b15ac30187cd0a3e17142e083871279030e2a180c30ab6) (ReplayFast.packedGroup 6 0x1424220846881470e3ca4e801f00f211040b2803703c616e405783570492028c5618abb0a0e02841fe835b0b8a0e4c11888c315320c9c1a5878d10b2213c1c28a3c872711441888e0b1c1e48821adc50713322abc3d4835a8147007c03c81e308820e3c1ab824926061c9c3c48327049a08c405185c511862efa051c0a3086d0e3e00f80790882078c01b93df138a1764283838f0dee291c9058bc2871f0e3c124846915762a6427180a1082e4b2c193438f937e35621abcaa90a0e11a217bc4e323c219041884223941610c20f1c079003e0bda0e2cabd1b9a346a0bdc45f0a4901e60b280370176064c19c87530882141c5288469171100de244817b02ca09441b081e3003e09ac0c9875305c62b041ab82ff0602063401b855b234601e405a869712ca07141118392838b007c1fa86f307d101e6531938100f224c201bc19303c62b0400f84410d2e071401b435b8fbe283a0f1c01f12da064c0f142ed98aa315a0f1c1e3003e42b20f1c01f03c60d5c2f189250a4e007c10c867b0a0a059412781d9071e111c0f9809f0e6e1cf439391890f561f7c1f185390b8a0ff48f087d5109e17641ca80b5017e189447185f90c0a18241b6842b0d0a261411a83b105da0a821abc16512260b3419a824f0cf6007c0c68753113622bc413835b05464b7c6e487450e4e4d2c6d541e3803e25b40f1855b02ca007c0c6949506ae209c4ec84490a16246c3b2835508c61bcc55c8a6708722ab2231ca6915762abc21cc0a110010d5e00f81650ab65254057818d06c2149c194817b0ea60bfc8d183930de610e44a48737226a112422683570fcd11261b0875305fe468c18082e304a225a449786790d0615449bb4357813a09447cf86bb065207f45098b5b04b20d5c90581eb0e7d0e4e2ad816506c21d4c17f91a3031a007c1c98b0518c6219c61e4393a6061cdc39e91350f560e4c9938d31157a2d721c9cb77157a17fa0f1c1e30de6294c0b28251292a0ca43798949072606343a9830105c61cdc89a801f08921714497912d0aa24a6405a8e7712c90e4e19486f312921cdc89a801f03fa0e4a224c7370e4e44d43ef83e303fa2d3a0f1c01f292a078c5348ad513422aec201c5050d6e4c9a0f1d495003e078a110c43526c60bea0f1c505088211a42948c7d12b6318a0bdc01f00a1059600f816502f619ec0f1822108064dac33b858d0c7e112437b8cc510fe29f2224ca6f10fe32720f1c17b0cf6007c0f186f7092616342f985810c7e4b3426f84fb14aa091c43f84631b35078e0bd867b0a0a059400f84930b1a17cc2c0863f259a137c27d81e3089221fc54e865d0dd21f72224ca9f1a9e1edc0f941e3955221fc6b1417b803e078c0bd86f717450c9e1678426849b1414234417b803e05940f184030892329c284817b2602414c96684d10dba32741268c9b0ca217642f485bb088e105464c8143072208c464486750186061c584417b803e05940f187fb14de329c284817a83c711240f1801f02ca0c9c4dd930108d61bdc47689a3030e2214582446b803e059419389bb03c611249808c41088e52a4442818715e90c9e0f18449003e11ac37b84932602414c96684d10ca217a42dd8327030e23b432c8b5c864f0c9c2328961059e0e44698449382ca122600f896c88d7078c2248165003e11ac96684d10bd216ec2448493030e1c3459d449382be45ba244d0530ca2054c41a84650e8a35644cb83911a1d11ae0f18165003e11ac0c388e288d71fd40f1815f02ca007c6ac846522dd0a06418823083c7078c37b81650502296c62090cf09ce118e223846a85030a040f1c01f02ca078c2318a6909ce318c4d1846b813e03040ff44638156007c52a444982ca007c110801f02ca26cc224802b08ca118c37b81871685118e00f818716e9112600f8165136602ac218caa50dee2b4a17bca1d1795075612980d10612273a0b2c193031a059400f8b97148207cc39b9135174607f456c416588620ce4135816504a6136425785350b1a273c26f863f06120e0433d850505c6075422394fb03e629420eacab710fe365a0b2c1930892265400f818d03aa05943e08a27114e1cdc56b832902a2075c5768add0d764a5a0b2c1d5089210c4a14801f106a1d1439382f703e6059217bc2f708ca28fa17bc1530b62297c4cb8a9082cb4c0c0b241d5889210c40c689952852007ca1687110482535c0ea87c1144e229c39387df0cba2b8a0eac995003e0754231844705ed118e41a91350fba1d1c17885b114be2ac4559820d141e114417b86e115563ea421a85c529ea0ec44bc41d5906a1d1439381d5105911260c9818d15d2294441a87450e4e139c24f88a685d70bac417883318bd10c600f8937031a007c0c98965106a1d1439384310de6294c0f98be6886320d43a28727292a007c34b889717d1107641a87450e4e534c2d841a183421ca418843f5a1da4dbc63443e9a1da4dbc63543e38a0a11221c9c18d115d0e4616d83898a961aca17dc9090de6210215cc4fd1c79083641a80bd06b212c2061c3550242030a0bbc0bf01da49fc0bb41ffa256229a0e2c5050389030e75184b30fd5007e061818d003d030e00f80c3067207fc10684832852164446589d1293a0e2c12082b90f82033417d88a6819b141c0668a2885f7527446342b98a0e0ae44438441107622941c68355191d)) (q (ReplayFast.packedGroup 6 0x2400f8b1b03ee04042828b4509ca2cec294848f167a1ae43ee80cf12ae0ff472188988057093411840238882008a013c0090055008e0b980090a4e028c01188ad0146008c0138009003e00ac2718051136616342f9858126e2193c96684c9110a257c0624051804e002401580a100a20d3c13b4051814602ec96685d9004e002401580a1017e47843d382f31ae9008e05180270012007c06180510b7202b401186f7069e09243ba8cfe8047028c05d92cd0bb2007c01380090186414c323863f068a4c0427f806109a2055c02885b9015a1b0428581730a4e338467180a1082a03fc66f802302f502b6004801f01590336004801f15021bdc5464051803e028c062805103ce4dac0774051804e007c06280090186028c02886f70da6258c08e8c2c818733a437b8d0a815b30b437b8c1e8147009c020c00912d9009e22080411c6219bc01392c90012028c3848231091e02046cc850b02e600240618529085e1f72020c441003e03140518027091e020402086d30136221426f9273158101060518027091e020402040a3804e007c05185910dfe031422088850157138c2708cf48147009c004801f0146156c33d92fb0ad603142fc80cd18561be460f40a38882009c285801f01460314964876b01561be46158cfd19ba0924050812102ed02ae004801f19c2307c675946d0805028e00f80a30df202b467e40a3801251b444240518012007c6708465183d01060048d611109009e00f80510cd2009c2c0858d0be6130426f92f5018a010419b86070dce166c3118435110901063218104804f110405192f509820144055833f22fe38c4334865f0b4e166c2d48585042609ec3eb866f06de05cc01386dd02220a2437e80232556187c82c8631008212d2013c0090462527401340ab8012028c97a84c100a2007c0b28105014202ec1a2874319d2285c13b40a380a2002400f80c5106a1d143b1814f0fae07dc0518111259a0a242ec809b0156111c6aa92f918bd053e00f80c502ca1194082c01f19f50336122820c80a305cc004801f0b26014419d80cd0c16381c0a740cd803e03142208009119a02b6271888480a3007c00485930d8605cc0288e310c164bd4109836f1c0e132c26080bb02220cf40b892ab20b2033418d81df015a3e9c025804905a6060ca3a94651009033645b875e81770024a7340518882002400f80c5106a44d43ee85930a16014410f8111067a02ec04d817109be14a205dc009015722ac3698c4880a3002400f80c50b2607dc41788a0804f142c29480c30fbe2a5444a8c388013009c00482dd05be0144004801f109a025457440098156009c0ea8051003e063457880ab004e0634028801f163e002459383390ea61c3406240ab80a2007c0c68b2280a3009c02887d7109a064ca4e801f13ba0312051d49d05d609143218c5e80a3009c05181d50326007c013833901461d4c062800900a2308c24a8c2c80a320d43a2872708ca4c0c5414027803e009c4268009012a25940c980ab0012014405d8a690de6299a028c0270666007c16e8fd701560314077825300a20f7c013801f06660b747eb82d50012088417d896929ea192c0e140bb803e009c19982dd1fae031441a91350fba07dc1ba82d50012014432d888107c602ac3a382f105da25a433780bb136e04848a78c6b0de631a205dc02700a2002400f833305ba3f5c062837505aa196c44080ab27f6090441988350e8a1c9c20e86f31299014600480508157007c013833305ba3f5c06281f7001220bc0c98696804f002400f83fe8013064c03c80ab003e00243eb89cd05ba2074a4e8027018a09044ee87c1034100260558079003e033405d8af11196002205dc0cd0156007c08280c501762dea082c01f088203be41a91350fba142c44289910b7e26c2066c0ab003e110403c80a30b2203140d58245017a1194a598a82815701e41b2801f01de034408282010706123c0628241158202ac4ee8ad681572b0400f80c500f2075c05580cc83af075c1b280bd1be20e62082c0ef00f20d94068801f09220314082880b13ba2bc2082c01f01de12440628079020a06ae0558a2c820b007c0778491018a110c07784830ab60d9400f87850356041406241ab906a20bc89a8a8b0fba139418840ef80f2007c051833305ba21342ef880d018a06ac120883506b244d43ee885901de02745284165803e30a2051c01f175900260ac800880f3007c7578094806f138453e88851479007e03c803702ca007c0f185b901460e140c392cd0bb2414c31f930108820e3c37b8c6318d62c1407f89a71b990e3e96685d920a618fc9808c41188603fc04d82f6870b059401b81e30b72007c03c80a313620e1437b8a6918c6231c85743859362310452d88c703e50d5e14086f710bd0a06a378c408147007c0b2803700f2078c05185b9030e4b342ec90530c8e18fc98086dd09a213fc0ab86c10a4e1104283811d05021bdc1248357070a03fc20a802302f6180c5a843858c062d921abc9c110b22d72140c01f006e01e40f180a302ca16e40c38441023a141c96685d920a6191c31f93010dba134427f81570d82149c1408bc306ae03fc20a802302f62f021abcb3d134a07f2140c2f71ab10476829863f2602026c05080ff023a353a0bdc14302f503fe14489af01fe1f0c14040a380f2028c37b8a470146) (q (ReplayFast.packedGroup 6 0x1f60e28b7080e700245ff406b8522278a020c00917ad00ae0c9808d0f32043c1a08195030e010409481d900561994127892d040e029c0b5905900ee01ac039891500f900ae0948041049e061c0468799014a0d04a23822b20b200ac9588204825301040c380ce814b04c403b84aa80fb1134487404180824dac0be404182ca02343cc810f0682147c33f807d008204ec09480a502e2130c25287cd0f3501f6004808d0f32043c03e867f0a3e4dac0c38195026212a431d89e1054a1bac1c38349059a4d0c0d581c382422b9a0d5c0091942354c5a0843b12cd068600493fe80fb19fc28f8133090a471c03e8040830705049474165a6d605940bec1951c4d05ee5b78b7082ef17143354165811a1e64087851f0cfe1b9402081410f7d010625490fd12321174020414fa5d2065a087c195021d044646e8b72821f4dac10c8111030e0d04046879902ae043c28f8fef049e182c445826926b90446004936b030e02343cc82191fde4fd4088939901560474123812182420c948aa41218012341469d88f7084d04760048ccc822300247f793f50a3e32846738d6f1aa62d0468a80bd0d720cac0a9835904b20ff421d933d1c56201c3a287470cde1c143bc825a815700245b6408d801202ac0ca808c81df351c05f898e815706540048051015604440778cdb0326339c0908d070dea34149b58187023904860048ce719b61dac757811d984e2c84a2491370efd03be00480ef2592064c9b441118012340c055c19300120144055808102221bd408e812124ce00247578ae6824300241a781211c625124337943d11aa30da090c0091a7a25c463b411d8156028c36480510ed6389a088c051014602ac96481058d92389a080c0091b9a2cc207fd17310321eac99340ab815603360048bfc8157002406680ab030e2b9c0048bb90012512415140ab815603be82992cd09a219442f485bb0721033600480ab00a203340778dc726b2002496484bd1a7503be02880090b222ffa066c0091ade16446b840ab830e02ac061800926d60d1428786bb01022db46398249019a0ae404d85fb1b45033600481531b5e11446e6874d1d32368a061c0091b8502ae0c380091b8a02ac00493f500a22b9c0048e310cde50f45dc40ab8012370c1a284ff0e8601460ca805080c31bd46854051801201440778193030e002402880ab011a002466d8b2119ce0d4c0908511017a05f43a4872501860c94a248060818700240618c270bce33e2055c193030e033402880bb0012339c05586f50a86341a055c0091642339c9c187450ec6091c682936b259a33e40558c2681df02344e940cd80a202ec062c0091a05030e004936b1a0902ee004808c80a3061c0ca8051010700245734051832a00245ce808300a21b24854826b00a2020c1ba80ad065601840048543289102b60ca80a380122fea041c195010502561228c408107064c040c009179101e60048d6c80a306540048b9d032a0142030c247069a4d1c9c1405180122ff4004805100c201e49b5942080f313fc9c18745259a16043b185d900122f8c4728b8680c30024030936b15fe2d5c96680a10bb24be43b387ad16da4c045af84e9082d0186004824709fe4e0c01287450e924b342c087630e4a17640308bff001211bc69585e7186d01860048da311ca31ca028c193001201440ca8d6e80a300240ca8b411aa632848f6874926d61c942f38c468083020c009848a806f04b42db402b868202948ad4027818228aa011c34f0e3d007e060892080130024028804100c21f5c00f8023006e01e401586f7004e195473a82e10822176415082310a0a02041ab8c6318d6105462b408180a201e401586f700820184013865505c20a844848009082208c43eb824d1576267c050835a804f018403c802b0082007c011803706da01440048027086202044d94079830e008a015c04100c2007c011803700a21f5c004802b0caa39d42ec807906ae31046268c4305c214241508415187d01e60208061005639d42ec865500a21f5c0048079153a2aa454f80a10a120b841508415153501e602080610caa014400482e108220a8498388ff08d100ae0208061003e008c01b8051001200ac4d940378b1a17cc41b824f04f900ae0288009008201843eb94a90445008e028804100c2008c00480370dee2dd45ae8863254610442238b05005628f201bc023001201040308b431676218c9518411088e2bd40158a2e803f010403087d700a2008c00f809503ee141403c86f716ea2d745b288632546111c01b8469160901e603081f70a0a007c04a8041004600245a18b3b10c64a8c2238af508d228ba030c05100c2061c02880790199020622387cb016a3fcc015407980a2007c00480c30082018404a85b9015a01e4124836d08820934a598945046101e600f8009174901860118009003e2c9c37b8b1a80830104028c023003e01e4030805125ea16442608b230b020cfc5808b5922fe02842ec82f680a3014400f802300f201840628247014602043eb81f716b223bc28284470a5253ec3ef90af0ec628e49b592cd160202ae2ec83211df5028e00f802300f2018459188cb0dfe2bc40558659163d018602880230df201e45754051803e002403c8023163601440408b4280a301e40118009020201443b58af5168a2cec2f080a105ed014622080790046) (ReplayFast.packedGroup 6 0x94c44d83850ea60d6a0d4c0a3031a0344184830705c606a405d802b04a60cd40418073054e05e433781c083530cd4129838b014500ae05d802b042505e619a82531136087c0c680bb03f605e406282f10ea603440d489d283f7063419a82531136087c18d83410ea6034419981a986120ae44254179866a094c44d821f066206349b781790206191439b873b0bb244d43bb832905c61d4c94e81a904f2096417981fb07090ca69b78737226a0d6c055825903f64c4c424811c85730cd4129889b043e06342ec80bb057205e41a0889306890ae6178889305710706359939113f504160c68105043d05e69b7912f09d5047e18082ff06c2145c1ae9135103e05e473b811f016a0b140e092988563084c13487d9041908ae05f808280c30ca4030891f069e08ac32280ad05622b42133c50d107d08ae20a822b031e0442115cd970652247c1a780ad157e01846da832b26ad018620a8493015a2a2468486cd082a018428d822b04ce04449ab8cfa8927066448f432983321052133c18f082908ae1a8834d1a164bd4642417182661a34133918d02e1087e06680bb0a120d0c2f9802b0456094c26c94f9139e0c241c0863f059a084c13480092626087a115c0cd017614240158221092609041f481d9139d0886115828906460882115c31f065208aa249c0bb0a1200ac126c41104d2093410682130102124c71b45098176096c106824b0326084c1268269031a219c0414507832601f2282cdcd01051256208849489ff02fc060839889fb08c4046819a85db0bb4144822b28b60cda11ac113046913ee4fa855112a5043e0878080814312d4050827a82c3054418f809d02c113be127919489db0ff44c344e780fa066a244c9e523cd0f6ea4583db09123d3a23bc47718010ad629f82b488ef2fb43228bac849701f411180810426092423b834f06a20d3404180731d5e0972111c08109ce02ec03e82130822088c05192c900e61bd406689c5043e1aec4738513049608c2273c0bb04d1088e05d807d0822028c0cd8e0300e61c3412e40a181420274111431383ce0c4a272c44b0b8a0fc4359912d29b5138e2e2844b0b4616844bc87f089c3111425a8fba899712fc4384281896a0a0404e8a9c897f243402794f6897740dc25d903e897b158c7df4057a196015c86344bb879640d225ac09f014228fa259c24504b508064e9820126de0cca258c4ed1af112be022919e89431c0c1d480450299126e86b90db07aa437a24ac081049a084c134821f07d24dbc249c739084d1246109809f041911961a68464891713342974489879e3d5a1edc3db0bb511ae17e92d088d349ac14783ed8af20fb2232c34f15b10c561698ed283b70c540ed4463904204ec46c444980964822031c0631e81111e7a090c707a6432a221c9c90c9a35aa220c49b11e6137221cd489126910de4cd8dcc8863094412e431390fa027455d428786260014143442f81820972215c19b083b02ec03e44178ae615e431643ed809e0eba1d6c665120a155217cc26305c20be20fac3ed008a0eb20e7c5ab039d04ae22a84f70d821464349812b137a13742e681b50e5a1b6c0dc85a323d1002600481f4882b00243ed441180125122201c00928a50ffe004941e87eb00249f943e980124d0a1f1c00927b90f7e00493608733002458943938012333a1c7c0091b450e1e00486fa870b002464843838012336a1b6c0091a410d960048d1486b7002469c4357801236121a2c0091b290d060048b5e867b0024699433780123572199c009197d0c6e0048dae862300246c442fb801236ea17bc0091b790bce0048b3085e3002459042ed80122d02175c0091add0b7e0048d5285bb00246a442d58012309a15cc00919f10a960048d0085130024673427d801231d213dc00918b909de0048c4684d70024633426980122eaa12ec0091739096e0048b86849b00245dc422b80122a8a111c009156908860048a86843f00245f542138012293a106c00917c5081e0048cb68403002453b41f78012369a0f1c0091b89075e0048cd083ab002463b41c38012363a0d5c0091af906860048cf0830f0024656417d954e027c6ab417b8dea2b4a0b8c6670c7905ae439880e82cb15443cf823a82af1b143638196828751649a5411b823604a651f80a11495046e04e809f170100de2a5803682270bf491740ff82961ad203ec187032a02b4015808d0f3201f412e8113001218fc08d8c471ade03fc6a9411b80120e6ca2981210a2a046c0a186f50252369c2e280a109de20046c7411b801231d46e38da50492215a03ec00902ca046c0ca802b00fa311c6738d5d1a9235bc6a98645014217848b9881b20210486004817a80fb00240468799005602b40ca8187023605940ab891b089a4db403e86c30a3e19fc97d82a5127a1aac35980a50986134c166814b02421fe40538b4c80fb00249b6807c82cb046c0c38195015a00ac0468799001205946238ce71aba35bc6a9864501fd059600485c5025219fc97d89390d6602949b082cd038504a60049453118601f609481431dd61e1c89a807d1b9a2dba0a1c009097504a600481a10dea27fa08dc0090dba046c0ca808d0f3202b482987c30d52052c22680a717ad046e0468799015a050c268410f80124dea053ca05014e442c1eb90ee814f0f6ca5a407d801201f2052c0090235))))) (q (q (q (ReplayFast.packedGroup 6 0x6540c792b9258e001c0a280af006e12ec24d89db04de13845d4400787b600da000c6c9006a087c27b92b90052112c2e2885d035a188c2f785e900024f8435a86b31306001c2724001832a02bc0d6818f0d92052c1fd8001075e194c49d400187f20f1c9bf94470b4e037409680010e321c6c41487f7070e14c488b86e1223504b67a880d91e6103767938fbb01ba3dc208ac4b51562027462c40fba07e3cd41ec90348167407c00d801d11ad02963648035043e13dc014861b0b7618848bf82fd083100de0598bc117ba2e9c4f78ae0806b00d42f485ef072200dc27b80350c3616ec1bf91ff086500de01b82d9006a17bc2f4854b271a50b201bc03713aa01f201bc19b006a17cc16d85e90bde0da40968037127e0dfc0e48255014900d616d8029006a17d408a8581098a4ba40cb85bb071100d601a81610ca203ec1c84161805203ec0b08622806b00a407d8623006a05a436b86d5060222a20b4c02902d24b3427b84c30126151407d8623006a4f7c4ea846f02ea10c40c6817f87c60ac404141698052024c2a280fb0c464b349ef89d522fe4b8c18085d709a605a40bac44d02ea066c0a2812d23fa1c720bac44d02ea05fc0cd812d141105fea2b88c3231505d61fb94d503360b6c09684ae82d300a48bf92e301f6188c01a92cd089605a20b3ca491256059c4f684b082d30c042eb84cd01260b6c12a830105fa0bfc35986872a0a08c40b4822702fe0b020b4c23f057e061405781691fb21f041d9886c82d33dc47da84291f8503ee08a8035259a00a42e086210b76065c0b4825501f61e7c27b848b0bad05a62e085bb022a065c01a802925c653e4128837d05b2131435182c3061e175a08ac6470866130c36a40fb84aa0d9c0f085d7098a1b548bf86a90d460bfc3564035a59a00a4a1686290c4a171401a80a5005218942dd85c109ee48548bf86470d521a8c17f82fd0602065c16282c30476024c0bf40a5815e043c05082db1f32096c111820c806b4ae422640298d92029401a821f08de275401485c50b76183c30b84d127be50b407d85b9139e174c30640fb821e072c05780a11f363e7c7d28409041900a63648035043e00a42f785e9072100a608a86c9006a087c4e289d508de02942fc86c1259a230c16d86b50d6619440ba92a50a9605a42e983db005200ac1a185810982066c1b480fb04da0492014c0a5006a1b2410f89d5138a045431692cd05b61ad446186b3254a17e4237824102ea05a41ed8255299a10c40c684e1010607dc014827a82d306840e1835714920c440c38513018205a40d541158d9200d410f89c5014a045416d8982822b00d4364821f022a194416d86b4822b168c3648035043e271405281a50c5a06fc3238175032e070435982d904aa0d0c2c084c903ae045415682a9077d075e500933e83831a1c50087d0837f029431686c9006a087c2c686ab29f2152c3028254834b1b2401a821f0bd21d3c2a589c2806b06fc30985e90bde069405281ad257217e40e0895d23de075c01a817509ee14bc28e80cf032a06a201ac3db09ee14bc28e827f035a4b1c82980350d561ad40578fd90462152c0a380b303c608cc3a58ae083c740ac78e80e71ef5075e0df81a503ae1b4407f41d7834a13dc38a9430838306fc0e0839d0ca6191c271837e838306fc2f781a5014a06b41fc83fb23861d3c0088647225a24eca4c41bfa42a05d482e81a5014a18b495c8254834b029427b852f0a3a06b495c85c50b76183c30b91ef09a2485482e81750d4608c406781a9027e06920d4c0af102506968678148814b184496686c9014a087c95c844b00ba3f6427b917f05fa4f7c0d28651074e41740ba86150c32015c8f7927923c6146425b807b030a12d45f48b9717022f0c1218ae2814b069432881750c224b349ef86150c3250b405292b9089601741d38fd90352015e867805683531c448f740a5834a194430c8611259a50b40ba8e750c2a0e442e989cf014a02840578fa0834b18443649215043e058616d82a102c105d632888bc82c348542264143832a2922095ca4906461ffc07791470256050c5a488751615050e5e887ff228e0ee2095cd8126ae2d3a077ca49258e06943ff80b3031e03bc4628c9919022c2c095824925723032095c1a519320c9c012878904621c9c095936f195503be0c7827f086a4b1c0d287ff016612dc37f82310286337c59c945b01dd050e95c818f258e0584123814282c32c74610881719dd050e3ff80b3059e109c3c4872726de1e1c89a8353031e06940b08175004a02f40a1823082eb2d2c9608af6828705d421e411d87fa201a059c0b31a1a06641b640b39a4604746928d1d06da313c36f8325118a322c0d48b2b016649ec0c585f91a3e099c547411d837e2cac08e81431a4d04760df8b2b069e0db469192c719b20c7c2998d1d09a204720dfc18f06d906f6328921483530db40ca8a8f064605e61a7935682870db41a892b918620c8468e836d032a04769ab8a8e81a30eac47c83a881570ce444d4049a566044a015c1a9005608bc12e402b835207ec05d802b066a094c44d821f031a02ac171875301a2075c1cc8307061205e40e0892f023a4a740898049037d04763648665040e050c2ad40ab817600ac19a82531136063405580c5023a078c4898517059a0a8c17d81bd0e6e07cc1c741fb866a) (ReplayFast.packedGroup 6 0xc9e10c8082863f0bec01584b285ab09f4122839313ae0332135c2d504d609f42b48a3e862f02343cc4313a88e204a077c0ef04610c4623b8bcb257209245c44307974a092495c8b7a85ff4ae462442fb843210aa173c8c5219d0a9617882a5070611443e740a983be076405442dd978a091c5cc4219831e06341f4818f04310b665dd8675180503be221824901dd086616c818d0176090408781d91d5e273c10c42d99d5e0b3e0c680011c4d0b1600b81ee8587233c2a387708563418c86c848d21c9099e133910684a7112c0d641d78d661f440eb897512a109460f1880882ff06341298193015e0b0c128817f019e0b147ea84310176020c1ac82b0858b19b425a861908763dba0bfc193033210c405d817e8587066410642c188762e5a15cc6b50d6609e431542ad855a0b0459e42ad855a2d8c0008b60855b0d040ca8a3316a60d041568249048e2bec58782b9118a2d92156d0af0e7a1c9404f86c906820ab45b288c5279e2c3a160c19906810ae61a092b9055b1bd45b142a986620cbc51f42a7a0da47c2151c24f022613ba143c5eb072109e631988be816702cc601426d80fe08bc5f2426788a6448a12ccadb175208bc5214243945e027c59d415b82ba056c38e423d808a0342019c03326a908ce2618919251a07ba117c09f017e10ec07587210e4644d4393822385ce4cf2103c0450752013627a804c80f7146403d92ac80930c2417e804883f70f1c1d141f7878e0e820fac3c7076900a61ec802883e3111401441e3887e00a20f0c3d70051076e1ea802883a70f4c01441cd87a200a20e4c3cf005107161e6802883870f2c01441c1879200a20dfc1fd038904b60969100825321f409440758b1601d20dec24f09f506ee18b81da835749b421c41a985fe27aa0d2c4db0bb90146108805083430c1414341878ae607d20c2c6091371060e1b789f88033055c00c417582ae18da0b7cdab0dea36a20b4d1f529d6029a0b3c573140501ee27a88eb08aa53dc2d3847d0f36004495b40638052018c0e5844680af059c0ca816713be147c03d852f0c2a19fc359814102d200a4384839b02ce19fc355851f00f614bc11e830b06120bf497d89df0ffe1b0c21e8143095643f43fc943703a623c48f1861910e64bb408d805682d3059c42e807b82ce277c28f867f09862464252807b0306478a0b3c6610906066c384848300f905968c6845512dd034e8bf80d30da9058611892e30ab5050e33c8904825b41c4246911a825705bc05741298626318a04bc401012d04561248c0e821b2e041248bc2820711548e284dc814f029c1fd802881f70ecc01440ef98f619d461c40dd98062f2c059c6f51801016e1fc83db0051014e49f81648083531c0144035872e00a601480411a8a0104014805b1a9a390416e851b05ea17e40298a49006a352c19888390165016e014804100b600d46a5405b808200a40298e4f14920b747388737226a063c02d40b3831e2ce2058c09f27d101060cc8040814b0d549ab405b805207f459c402997b200a40298041014a063c0954029814a016c0208cb1048e00046c88d83005210d4060886f028500a602d8041005214646c180a51962091c29784f911922922052c0a500b62f72052c8c50081016e01a86f517b5014e0ca8040806b00045ec40298386063c0148d4d1b1602345248b5106460d3c9ab8d82805306640e14017898647fa003c519113900063648035043e13dc0008007002e16ec353916b242a1b6430d837f016214ba00bc00700021b2401a821f25724b1c0ca814b028e02bc00b846300a600a407d94c7080e015c08a805b0251025e25a8a8280b7040c20040579e4e3efc7d6805b144500a63648035043e000400b846300a600a44ef92b9032a02bc003814702964b1c7ec8f7d1e4e3f0c7df8fad0466016c3708f931f8e16a43528679006f0dfc90a4017806a1b2410f92c7000e0b8c118818f0002065400b80ef006d005e3648035043e13dc00382e3257206540578057028e052c000818f012e25743298df927be005c24082fd0602187c9529067088e0044a238a63219d025e27b86c100a6029ca63852b077a151c2a280b280af0c0c6ef917e80a70e9ca4481bc800f00043648035043e063c95c92c7005206640ca80070b824a04057805710aa186c31080a5074e073402990cf019e02bc861821b007a37d486640578d9200d410f8195257202bc00385bb0b82066400084f7031e00a4297895d099a0e9c02b837f0c3a191c36c82fd06024ddc06790cf035205147d084670229015e27b921522fe191c180891680a71b2401a821f2572188405290cf1f41001e3648035043e06540cc8001031e4ae4963802927c21ad43598651015e0e9c06e8007102204fca6380370462025c2f480930376014a003c6c9006a087c35986b50ca2037400093e1000e0e9c2958195257202bc21a866f225a06640c792c7005204b411892a50e0e05840a6807f021a187c01b805722ae08e2086c6c9043e13dc95c917f0c4a0c74120816702d212f408a81f106aa04320b4c7c10979059e7ec93c902cd05860a294c7006d04b600086c9006a087c27b92c70052025c34185e922fe0c042eb84d3094e479c49940dd8cd21562003c6c9006a087c35a865125724b1c0dd80010d9200d410f86b50ca24f841d386b3035a4a9413f81990462)) (q (ReplayFast.packedGroup 6 0x4de3438133123102b67f784c3015a04dc0cd84f701b904de2908136842b430c86481e11e81083e1b180a2840b380c05141ff81424d8a0eec17f015503960bf80e4836f02741c641939e820714861414fa196430c0e190c681cb063401580bb01ca064c00080cd0106096c10980bf09e60942072c00101c90436050844c81db028c00085431c4d039e0bf80e7043e02ac06640e782fe00ac36480bb0146039605085c505c653d431685cb057224bc4b940a1821a112c015817f014202ac28440a1821a112c01580e5032606340508435045603b439187a901cd0436225841d0896124422580bb021a0834125825a821f09dc12582de821b112c07280bb044210d4126820d04d202041098e3709e21cdc0ff9135016a10bc28281d9049e4fb44e78e2681df17243f640eb8aaa053a073c25b041a4c9c06640e588960022054c47528ed021e0438059043251c408782e701522f3c1ae8195148e4d3495e40a9843251c40878087032a28fc02c82a905ce31341ae93570219021e02c8249021e0b9c072405980b20924043405981520864a38810f05ce00d45e28bcf179a06541ae8059148e2e943ec810c81530864a38810f05ce2df45e781950786291a043cb8b00022e2203bc53d2225015680e8fdf091a402a01ac0eb00690126137903c806b002400e844b001200741209469029600d486780e70ce100d61208055003a51a40428009118a052c03b869b04a6021c01a81950152298c1a4821900910156004801d089603bc075805528d103be004801d0896171407586b3029651a2075c009032a0864434803481cf171448082a10d6627d42e5827881cb1bd45c640df972e2f9c46286f517d1035e9248615047101de00088c512021714150867308421814107912d03221a14a1b4049814a012418f405584322ba4004819504da294201ac2190012047c0ca801d089600d486792b90cda033c052824705822e5c20f8a40806b0864004811f032a231401a87e1009251c457692b905f50126124804914aa28fc95c833280930ee40868be925720cba01ac0090432047c0ca801d118a112c0528bc3148e000412992b90876027c077869b1f79007600e80df01ca00d402a821922ae3dc200ec035003a015410c824122ae17b201ac01d00aa09044c080e701ca3c9a00ec01d0432002408f819500aa08d402480770c2a186c07080eb01ae00d4a6293791e9e3d2479d8f5b1eb201a425640358482472492482391e663cb47948215006903ae79380e181c253147d6924903b901de11a8077036e03aa03bc235040a47241208877298a379479d852b0a5a033c93c807705221ff497a8f5b2276169c26e8f5f09321b8479b829f177d08160758f4903863d3a0eec1c51f6906de07080291f5903ae7df80e11ead007610c91570012047c0ca8055046a090400e90cf01d612242a0811b03a90076004821922ae047c0ca8055046a012495c801d0c22077410281b683bb186c8ab94810d7e230433682d4803b002495c821922ae052c12082092902010c35f8089022e0074336852b0a5a051416a82090ace0cec105830f03ba0a2c0dd82c30c6a117c2dd8190846b0b648ab823485b30b64173832b09ee0c1c45d42d9801609041049067288e4bba102c20505fa13ba11ac241122248b403780eb00160822075c241219e08e408d805c80930cd402a94c501d6012419a8055023e00240a5902126be15042d285a90fde04fc11892f10d6604b40c180d705b24072075c335001213d402a811f032a086407582e7118a16040dbc66d1ee202941238b97013e2902075c335086a0154004811f032a0864120830701d6035c3368239022e0172075c009023e065410c80ea822f23040ec823480930cd421a80550012047c0ca8219036e433c33692b9009211541a140498012047c02a8335036e433c95c82190cda13d421a8195048211f423d811702320a1402482090aee17ac1a0834390a203aa1a0c1950f8a03aa0dbd1c909ea090443b845913ce08e400d851908aa251c0db93170673101424e4335816a10d4004811f032a086406788c5060e03ae05280eb14aa0cce37a8a5281d71f840758be9065f1bd45f340eb864642bc04f84f10e6e1cf48c487250f5603ac9ab8aed07fa13b428981c5085902965238adf179a2ecc5e1833101490caea38832b148e2ecc5e194b901490cae12487e10f92520c9ab8b80860f1f5c95c9471060e0cac12487e10f921f645c0432b948e2ecc4338bc280ab00240ca821910d20152194c6a505c90156004819502d60152193c0bf16850c7e57682fb8dea2baa16ec1e320290b56802900b0386405a01ac2dd006a2e5a02ac2d50012065410c8873048219b422c80db28d2250c05781d900aa298c17e8f491e9e070c7ab86150c3606cc9db42d58012065479880e7202a21cc12ec25d04f7401401481c5202e1c2c805425da4ba470429d879b03d7405c0e9900a80ab076402a887305fa298a0eacfbf03073eb40e18fb4823f0664004c0a3063e0c9c17d802b04820b8c00081930012150c9fd82d5063a0974109818303aa047c39b8e3704f5060e12092bd00e6047c39b4009863e097410f82fb0482064c171832700561d4c18081830426096c27983ff0d7202ec120809d257a00240398727133a0ca40f5866f0f26234a194c51710461d1437189b51ced) (q (ReplayFast.packedGroup 6 0x216c0044111918a0022087c7ef0011043613f800880bb01740044109a9ee0022082d2b900110406836800881f3146400440ed89ea0022072c51b001103360cc8008818b063c00440bb8a5e0022056c52d0011028e2958008812313e4004408d89ee0022041d0c300523d02040c091001101ae2ce806a80e70b2c004404187ee0102004c0a300e6002407240738146020405d807302e6139a039c0ed00e60004082812080e701cc3c2808d0176087c01a8411064a0dec3c487270106045410990af0419020e00080570ab600d410f8325011a02ec208837b0f0e44d408092df01050236046834f069a0d2c0628eaf25920bca046c403011a0fd204ac2571ced01f622e81ee80f341fc86a902f05a242fa023c16f1aa900de01b807d021a3fbc03e8095123604cca8184bf121a066499b80cc806f04cc04a807d021a011c0a582ef09561a540cc8fef02c600dc48d80dc808f02b403e852d03320a7c04a891b02660424023807901f21c3c31081cb00c60c4413c40f99fde03e43cd869502724afc06e40f99fde0104a4480cc80f30acc48340478a3204cc0a6804701f207bc02084d309aa01e207cc4070f721e6a023c133029a14640c7807d0e1e07bc26984d501f218840239447298a018a084c0ad00fa14b40cc851902660b4c18a85af02121e6c0ae81ef095605b426980410c2a188430d809300c605d44708086815b06647f7807d012a058c48d80ad0c36033690a80dc815b00441d4819900820eec01b80dc80fb01f40668519015a14ba066c0ed00fb3fbc04a8163123604cc1af82d7033201f422a817f0702483c50f84071fda130423d847f082e280a03ec1dd00f901860308110812b025448d80a2812b3fbc48d81330a3203348c692ad03321a3434a84070f3600440878265012a0372087c455028e0132066c0cd123604cc08782d324d24c148b5811d095607a4020411d8cce13dc98292690a32101c08e84a90272116c1ee917e823b1e6c00d84f70d82068c1818338821f03347f7891b026605340ca819923ee043c02080a7080e14b416386950f36515c14193b906160c3424e81a501b9043e08e810f0c360b12087c4070e16167416394570d1a043c422411d8a320474203870b058e515c8c08844823b15c425584a70d1a211426180d2819b146448d8133046614bc0a582ef0956540c34680cd023a249c30d80d2823b0334099814b05de540c0ca891b09424ae4057849f03a90336099851902960bbc25384d709aa134c255868d2a0606640ca8145031e246c42280a90cce097c46782fd0676085c0579157010e053c8fd849f019a3dc2087c33f0129039e2e582b8819b101c9008045019a060c7db40cd88523ecc0e18fca80a34ae4000849e805706640864025804a23140864025804a06540158173004a033c050805110a208c405f80fb2015014602b8be5004a01446e687490f6a1d143d487270e9a02fc28a805702e6033c28d8153086a0ff485793f9085a17e41d882f505fa0c240669327100628fc22784a7026229e46e687490e4a0d3c05f8515014210d4123838d2666026c13d800b11050336012851b017e10d41fe8e2b0d1e1a246e687490f6a14549fc85f905ea0bf404a87450e4e42bc529409589ee27ca028cfef005603340288c9b14de322465283550d221f6463f4051817e14540158025086a0d640288d5725720254140838c80a347b43a487b50e8a1ea405f85150056009428d80a1086a0ff408e8967085a17e434782f505fa039c27b805081cf0ff4553817d09e208bc0e28412819b3fbc01586c902e60292028c669034500ae0cc8025801202ec28384350426476401580bf004a454412d4025817e02840128435043e069c7f7827d07260bdc28a824506b201440db8212818b0e6404683848187186c14340ab867630541058625061e16ec00c408d840a0b3c0514079895e03e200cc29d003101ce03c80730102023400080a2811b1bd4066407980f2039c012c07901561b24012807d82fe002405d84150f0501e603c807d09f90096004807d017602ac36480790ab6023418b85430426030c06280250ad20cf2062c07d017602ac36480790ab603ec15240c3855a15a4178408d8a8602ac36480790ab601f40618365011a0bb2061c0ab0d9201e42ad817f0d020ef407d90c6815702ac10f80c326d6077410740c3843e0314055815905d502ae10f8543021a087c06280c301760dac0c4818b0c2602ac087418b8c5a4b340bf820e8313185c30792cd0156083a0afc667220d031610f807906ea083c046823080f301e47f7821e80f302ec364807900ae147c97a817f0cce105403e80cf001213fc7ff40799fde015c2838079042501f605d818d00fa057c109820f00ae087c03cc07906b60c6c43c80c482bf063405d807d041e10440c680bb00fa083c10f821302be0cdc1b288fb0511057e0c680bb0462002403e820f043e3abc364822104260f7c1bd87890e4e080495e826b0056057c10782110176125208ac18b0176062403e4095822a025214fc1950176141a13cd0f5220e07147ae4277a1d63d440e290fa8327064c863426d940611cc134c53b11b6006c3cd42519eb20734881424d8052401406a8fac8497445488181d31eb109267ac8235a1e200a488a422b9eb243c40e2910284330784878419b86460c8451f40ad815a) (ReplayFast.packedGroup 6 0x471c337921b0b520aec15b868d089e134c26a80d9001a000c86c903300ce163c07ac0f301df45f40fa40d983be1f1c11d81f9015d00360ef822720c2021c9388891034a199c83b400383be022c037800300be019c8058227218e021c9388891034a057a001c293011e40dc2c781f50f421e8c3cb87510e66048c006800301ea0364813856d1e7e07ec2748107208a11b407b87bd0aee05540779040820f409c31f8271051a06c40f380af012e3df206cc90302e1023e01d80f302461cc4399872b0e021e8c0838537033a07d484285b3220d00fe09f814b028a121c86b9065206a03cc04780d90bfa00dc01f90e90256019c87981230b1e1ccc3d181f4825703647fc812a807f04fc06c85fd006e00fc1f383e51ff2073c04e862681b304fc0a590d7011e051481a906501e6121c84f806502461cd43ae89cb0782419424391f921d1023e8328293052e17f484f403f9d9e051481a813f20ca052c86b8ecb090e00fc05683e5006e02a48e4849d213e165487b403f825604fc832900500be052c86b8145053e0274875803f01b23eb201fd0f321e201c4767903520ca3b2c243803f015e489c04490ef0aba161c0ee90f7092e03f4047875b213d023e6ea91c905760adc09a81f9011d07760f68922825704fc83290050296435c14f80c5019a079401f81dd013a43c40f4922721de1574095813283db1cd409bc7f70b6904ae03f8075213e47248fd90c3026e04aa0f4c13f031d077601f8145206a04fc832814b21ae121c3ce90e903ba01bc050808883cb3eb406c90eb014223c48748145206a04fc832814b21ae121c01b85fd03bb47e484f41c58dea2ef20bac1cf0c4d05c605083f082c7004c00d8088826703e405d412b86f2037e06f8b42821334b40848d548153134c0544109956e365c6d4887919f503c658f82ad16762cb44478a3081d303a42ce85c701e2052c0a28aca81e300dc0788825021205040034109959604ec00340f18ae215cc0e280e90b3a056404e8111018a118414890190d963002074c0f101d22b2c0a0818e81d303c4040809d01f2056407480bb002e063c26284a502822114396828b123903a607880e901020424095859b0b8d04ae07c812a8213056407c85bd05d2050409f83f3021204ae00b84a482132114935828c81e304ec0c740e98266063a071c0b10f4e1ebc89a87410445037e6aa822f154902a607c928d0849027606f814502c6372c054861d02121ad4071815702b204fc07c8143286e07b413085770c7e02ec003818f0b4e0eb409584df048201fc06280cd0bb20a7c078809d096a03a40f28722813b2ae45ad8d5718c20c8c04e80bf0fe503c602b82a90d9e206439280e901e204a646981290dea0a02078ca9d0dea2aea074c07f096a03c407481f1016a08a438e410982c6037c09f80071b960514071815702b202a406285d9053e05d4146810900c233ec684935b1511042614f8159019a180406f814502c6372c05480e302ae04fc0038175051a063c2d380f90176137c262861d048201fc062810903ba05c409a85550e3a04ac12a87c7016a127c3f98a5083bb18045748be514a2285c9ab410980c204220b1c0df027e058c0edc3c1031d058e06f80a902c604fc0ac80cd000e172c0ed872d01b9076e0ac80df028a038c0ab80a902c604fc003817500fe0314066829f0be215ec14681db0222433c85e907f288609620edc159019a02a40b180dc82eb15dc8c341638d6a15dc073415788aa05d2084d1112232076c87a40e381be03e40228579020202ea06fc0df0af20314071861d010207ba071c05b01c6037c2bc80a9018a033404083ed268a0ebc0a69447078a03e40ac88130c261b9c06e40e381be02a4040948907da17144c188b90d65037e06680a70c3a037c47385c5006a085206fc159019a029c307856f053e031406f85eb1296037206fc0a70c3a056408440a9818a033414f80f90296051c0a0815903ba06dc06f80a90ade187408a8007031e461c8d980e30aaa04260578813010e033c7d08111096a011a071c00702c6392c0dc863905ca0cec1478203006a011c7d081092182038c79e410988162602054c14b028207740db80a70af2055c02d80df02b2051c06280cd053e03e40f482d3239207fc0578e4b0bee45646ef874f0b9a173c0548109290e0ebca23823f04aa172a0ffc0f90aaa0cec22d81b904c612a49f5810908d107be9a28313075d07a60a5814103ba06dc053857902ae037c0ac80cd053e03e417281710aaa065c05783470b9e377c155800681bf052c0a081dd036e056406280cd0bb20a7c07c86b100ae0b6c0a185c5075a02ec05384df0af21d3c0ff82550422029408d80df086e0c7a0eec14b03ba0204a4480a683bb05042b79207000d072603081c5a2223d740f090f4837303e4a4641b7876e3c820d6c0f908e9069e86c90db0382435a03ec07d21d643a40e490ee80fb01f487d81c3221501f60e081db2201002603e8008834b0c44004405180a200220d1d1810011066611e8008832b540c004418f858a00220c6c2ff0011062e129800883130a9c004418383de0022026c04d001105f6103800882eb484c00440df81be002203dc07b001105ce4fb8008802f005c00440d181a200220aec4cb0011001e003800882b306b4004413983720022090c8510011047690a8008822b)))) (q (q (ReplayFast.packedGroup 6 0x93c104403d807a017c03781cd221901be037803d04a243fa02fc03d00de09447aa403d80de092c037822b00e2020c92e800b0c4200f4104805f18bd020e92e8fc080e349747e080830d46447c0b390410d4e4384139829f24ba188400581cb041201c2041c06f2206059c820925d1f824484056800b0396423c0878161091a41cc0a090e104de0a7c0388621041101c624f8319012d01be0378395049253ac07c859d05221c2c03780710106022631092ee81071c2c14f887280e3020c05d80711efd020e1ca82191eb1003e30b800f01d60952038c09110e501be037808901063c0c03890f90b3a1c2c1489007053e21cc06a8fb080e301c444640899e1a3b542b986f0810701bc7a58f610ae6167425c83aa80df01bc7ac40758afa031c1d58013002222342f281ac80e7169c95280750f360044068406f80e601ba03ac26d0e0501ce4468f051e0601c607c894f01da115426e826913d101be2d6823480db156c046816080d33eec7d681c11f69019e8658f4103a6431a00ec01d21b1019604190ca80bf0a7c25a404983960e9c2a783a90a7612e402d402184ee00847a481c11e9d00fe06682308077093c23040398b36188400b807302fe08c407d81e321f5008613b81cd03c243a200ed0df0386435a007c1970aa2264a004c977009100165df81c51765000e0a2813f000600840ca84ab0306002426a84d708b6001400e800f00761c749359085215640dc2fe921b057600e414991c703be4934a0791068077003c0028003027e008401b85fd2155003e00e8005000604fc0108195030e01140a58145018a003c814803b024a49948a1828d20a242dc7f5907b01e6067401c826f0ef61d5405b8ada801f007409f80030042060c22d84d709aa12ac0ca8187001201140a58145090e1c5c03785fd24360aec044802d0526471c0ef808b281e0a3401f9071207e423403380f3033a00e4007403f807e409c8228271175900fe2c4803f208e41dc01c924c807f019c07a401d827e000c010801d000a04fc0a580370bfa426a01dc13f0006008400ec3eb031d00160018021027e052c0a28005003a4362010c04500e20f84044401d808a03e4243801d011201b40388187228641a481b9101218a441a00ec3e110d641a42a49036800b000c022813f0296051424383b100d2165c0ca8187003a41c401083eb03ea02743d2800520e500861d8819524ca450c41e828d0d6a2eb200ec0030b2e01a40228145018a121c00e8297004207d401b812523f21d647e94021852e475a00ec003027e0ec40ca81870b2e01a40a58145090e437c0cc83eb03ea02743d290e1000b1fdc2ae85b4800704fc0a5803f000a017c14980750076000c0e18021052e437c310801d217900868388621003a4182001c03b029604fc001805f00ea0084002808f052e39ac734806520d1023e01d814b027e000c02f80750042001475e8ebb00ca436201dc07500be001401f813f0296051424383e507de002438e808b007641a414b90d88077067c034859703ea1e843d287f700760a5c8519070807740cc831803b01e61c0203ac005000600fc09f848720a201d41f283ef215642dc2c480670ac207d43d2813680eb000c02f814b213604fc828829b21763a2c7448293000a00fc03290ab038642dc310801d21310196056806480bf00140568003007e04fc0a58145053e0314243805f1d1240a48288e8b01e601d401b80d9216e070c85580a9093a3f9203ac3e507de42ac85b858900ce03ba02fc005027e121c02f807507ca41a4034859723ae07d203ac005027e017c734814b1cd602b4001803f053e031401b80d920e2070c5dd90690d660196054849c80bf067c0028003007e05140ab814b053e0314066848700ca023c01b807501e6017c09187350eba03648ab80b92006420480b40d980fe188430a91570472086c5838a6d045e323203ad03300ea18844ac8379205501d681f856100e9023e032819f000a00fc09f814b028a121c1f283ef00121c74045805f206640dc81f859703ea4674840405f80762222002c13f000a076c04e86228043527c14b829920f1001604e8003007e04fc0a58145053e031406680f902b2001402b8485031e02ec03884c503b6478c31686b5045a18fc02f8021011e007c049c98d0dea255a010c09d028a055c14f80c5019a468438e802104c202fc0784005800a056404e814502ae04fc14f80cd031e01c48f191a10e3a008409a82610211001604e8003007e051414f80c501f2001430b80bb098a08b402f8461011f1f1c12780ae80bf3fac7e990152032405c01d84090b1623a2002c13f00be058a001c13f0bfa00dc00191fb000a017e04e818f07ce18b2002c13f0bfa028401b4003828a04fc2fe8135006e1c74045815b052600fc0a584870006410c8719075007603cc00283e5095644142d48067011d0016243809d221e44742b2840903ee1e54397812300be019c80d910507ce05d2001c13f0bfa00dc00183e7118604fc2fe803700060f940038145027e17f409a80370e3a000c1f2809d012616ac1f3815702961a340cb80d90d8200140d086670b05036609f85fd056e000c01b83e5013a051409a871d1baa0d9c1f3815b053e03e40ba80d9001b131405d4003827e17f40a28135006e1c740ad829300de00fc0ab814b053e033424384ab0306) (ReplayFast.packedGroup 6 0x240068071000a000c7fb80690296069c2e085bb028a031418b811b000e003c8ab807f0ace09640e3826f03c640ea003d157049e001a007c33b05f2065c2aa8180801b0014004800d000653ac010800f0b76031400b8317009248240b3800b02e6511c32481e3202a046c336855500bd0036001800500b61ff40f18f7e8013000c004814b001a53ac44680a6801b00240a5802100b6003407280bb01da072a006c0090296016c0108003019a08c40e581e3001900260668008801f3eec7da81cd1e4d00260f180030012223400480c50036016c0a2800e8037000c90491b100260044257859b0b3e166401c8015141a03242309014801303140018231062e05a403e802100fe04fc0a280770b36171c2ba85711596422c0048258801f005c0be400d828e050403b8083081900160028003062e21cc40780210892016a003c66d05b90016001831710e6407a001c29f000a0034001849f001d000e076808108aa000c003800b000a00dc07c81bb003605cc0ae813b0a76129c8c680310f3601cc43983031105006e07c845501da06ec040800b23ee15f402691c10026220c1818305036a01d4081844100f5003e00680cd010210d40628005015e0174007801b0fae008c088802508c22dcca338a3910de2d62011c7d7019a001406e401b8006001c8fb8455000a00dc07c84c70036008c8f4807513fa300a011d1f7009a004c07693eb0a8a1014753401b8006001431782af1055003e066845501da000c0038005006e03e40b9815d250e059c09d853f0a7618948c6869902220952006c003000e002c00280c70e0649b4a44811d001a003c24f8fc500360dc4a4380608037003c1cf805d0091003ea44926d001606ac235839f0c320122006c003000e031ca44811d000a003424f81ab02fe0372006c00700060e9c29d83a900221e6c003803700060e9c00280c72912047429d926d01f20ba4097814102da01847e24003800e00dc0668035000e008c00d80030082101c007808d019a04140068005013a019436a917f0346186498282fd06020a4411f82548037000c0038023001e00f4032800502fe0a7c30c8029008210d401b80c5015a011c4aa82950b4e12743cd801b10e610142a68699022200942308f71125228e446f8b58808f04e406e403d800e00dc06680348047000c007861b001a001407c8047015a008c49386d501a618d431984a48047011c006800501f2008c2b888451146198a011c00f019a001c023861b007a001413c86cb1ae6001c002800d001e186c3108047007a09e436580c500c60a7c01b802306ee2dcc56893571b51011e003800f053e1c3c439859d0c42186c00280cd018a015c0d194d10e1e21cc30a862100d6492404b9467004a1c3c4399249008e12d405f80e11e35025e05480250f82025a054c047096a025e2308f6680af003c0668007053e1c3c928800d000a00dca2b82e50299003e0068005000e05640078003018a03a433381c8801f000c053400d82ae0464076845508f60014003803701f200340b2890b0c66166c3178698801b03b422a847b02ae0014003803701f2003c00680030d8218bc01484dd0276140487e400f82ae065409e8040801b055c08c800501da115423d8423000e00dc07c91e70f3600a400d8131128e00c484e88db0939001614f800100ae001c01b8005025e000c066813b006a003c928800d01da0c6422a810f121611fa006c0f9284a1704003809d001a018a007c141019a1acc35a83c50082003c06340058006001c01b80cd006a025c04e8004812f0334062829f0002015c0038037001f0c640484005812e0334062814d01f2050c14f8057000e00dc25080050b82003410a80630c2a16ec38591c9052221cca2b80d7001e0dcc055400f8cda046c7b3400d8b761884006800e800b000402b80f90d661ad4053806500821a0c24b94ff050a02b430c89550f3621cca2b819105061f942ea88830236001405480b7849a3efa054cf230ec23cda04bc0c5012d0276003809d2912186c30f8064812f001c01b82e305c2015c14f80010121023e5538b45045e355a045c0b512ae06f41278116800f0334050818b01160a7c0628141000e023c02b82e10d0e024605287e101221bd45d88aed14aa1f645f4409197ce294c57587d9175d023e04581410142063c1d88133098a03340408003036e031404e829f031602dc05480b90372024404785c3012d023e05080cd011d02e602380bf0a2a10ec1fe842d0f661eec393874d037e07f416988f4815302dc04581410142063c1d8818b019a02a41a78111008e4cf405f851508760ff47e640b7819a03140c58b43015204445b986f516e902a606680c5053e02a4a31846116b228e421d88de815303140458141019a02841668159053e11840c783b1015203747f7803481530d3c6e685150e9244d43da878706f622d421d8a108123028431686290b8625ea045c0a1019a02442e280c502b2027414f80dd0b8617140508133098a025c0458628812f044430b825525d2252a048c003018a028404e829f019a016c048814d09461acc04740918142000c053809108f20a82048c0a1019a031404e829f011f188c045c5f917962ba45288be5064620e2041c4570c6605ca038c0450a9e48241d5865701fd01be37a8b5c8013002486e40299bc23bfc0148eca80bf)) (q (ReplayFast.packedGroup 6 0x3e007800b001a0b84002814b0b8a0004050800326fe0e942a3895102ed003e005800d05c2001405082db00020314066829f03120242006c0050016171400080cd053e028400182a10d6644b42be80e7001e1ac4468815b0312040405d84cf001a486c1128707236a093c90e8346801b002c00280a1054215f42e2800f11a2040405d8503099a0624358813f028a021403f80e704821acc31f912d000e005c066829f075e004412a80fd001a0334062800701260a7c00993a70486027c0374013800e03140668093000a0334093800709e60cc40628009019e002c2e280a100064e9c986809b0e8a026440a802d0d9e042c2ec91990c4500461208007000a002c2e28001018a033414f80a10006093c2a886230bb223f4350879f06ce08fc05a8129002228f437a8a2e802300441a786f51d4210ec55d401195520a0404a400f801600142e282a10d660f841e284790299003652a86f5148d001e002800b0b8a000405080cd0006003c0098d57001a1d1439381f319d6123c1708006801b03340058001001a000c6b4854303fa0042009c00f001a002c000834f06464d5c5f3400f8016000414f8a52801b00140668009053e03140058001147605445a285c501422d6c04f89ed09e21cdc39e881f0f5600345bb86bb0a1e0d440078b1707fa02c444c85d9055a0614311400f8016000406280cd168a00345bb829f14762d6c04f87b713d90036066829f018a002c0008a3b168a2d6c04f89ed0e7a1c940888861162d002e0628005019a0a7c050800f02220434006800b14762c5c5ad88651689002e00680050142003c086829f00262b446d4800b02f1004e0048511001a001400780a1021a0444066829f194a2a9c6ab80bd002a3f72006c00f0222033414f8019001a2a944948ca31ce20d64009400d8012006428881530d72001400780e5022a044414f800d156e29e455f93a11fb90036192800d0033003c08880c5053e006451c8b5910ca2c5200cc0c5019a2d0a00ac7450e921c9c3d487b509e2002404f8511018a0014066829f01420054047843b07fa13b403f841b0859005671b831d011a45fc2ec80e2802303346ac8d7709e2041462680bf08760164404400f801e0314066829f168635d4552835d002235cc009934b1aa9004e06680c51686002439b9135064e4c32008c0cd053e2a940628b43031a0cb49ab8d54801f02cc14f8105033603145748a51001b0d3c9ab8be480170c8c1928ad08013000c01f400783ae0a82002c0050006001c30d806d000a001c00492090026031400880cb24ba3f8c04440098012000c18b80c5001a002c067800f02d619b4798400f818a0014006800b019e001c00194eb0c42185430d8317001e00540898209028a052c2b380ab06760be2007c0cd219e046c7d0400b800e17042dd80c5019a001400194eb0c42185430d83170016003c11c8015027e052c9af836700a50056a628192801f455ca238193010e082491e939c801b031406680090006001400394eb0c42185430d831701be0034005800f22ae511c0c98877010e06cc4e3400f800a000c18b80070c36185431094eb0012031406680df001a002c08882390546167c24f85c71e4e15d42b882b5027e05140a5826709020a340d28148801b033c230800d048e3ff2006ca79162a08bc65c40098006001400394eb0c420c5c03f8193001221cc062905901b60972005d325015e07640d989ad1315002603f8005000e188400194eb01c2064a003c003062e001c00491f5111a407c09087fd10e60334062800b016e014406e400b9e4e037c028816f013e05ec5684009800600fc004807f000e000c18b80c5001603340a5801d01be0de40a7816b22ae075416a803b093d002e00680c50012001c0018317008a002c1d5857d056a01fc09f8145029608dc133828d056209c45918a89045e33ea006c0c5000e00140888025001a03345a1824716290036062800d000e0444067846105a90036002802501ca031400480070006011400583ab0afa04fc0a2814b001a18640198138801b0a340a4902b20fe4d54149807904ea2c8a004c0c500060024118817f023e019a004c50d00820e540038003000a0c5c5f28a5115d2027c278802b017e13b45e592eb25fd001e0018005062e001c00486b30d6a4a9402091f70afa031c0a691c1075603b418c8471018a028c15f9447002a0af42a58f45001a4bbc30f86190fca175411f866d03d50036020800b1e6a09641378f388013001c0018001062e0b8c17082db0012010409080c50121002616d82e105c6001c00180050002156c18b8435111a0024355800d075608740628111004a518c56f8a2715c619b446f400d8d56002c17080110096013c0e880fb001a441c84290372156157c20781ae801b40e48438fb7221209d45d4809f1485002644683290afa47041d580c5288e005402a812d0012074c2a940099e9e03547da400782961ad40038045256d001e002800323ea0314066912d0d660c5c0b5915705aa001c004861f03aa0034151921b001e009c04f80c11619003e000801f004a263437a808a801b02fc3e04009800a000c18b91f5019a001c35a814f0c4a15dc04380c30069001e0b5912d0d6a1acc30886190b42053c04381a90412044c01780430032490a002c00300120034038814b000a01f416486b2800b) (q (ReplayFast.packedGroup 1 0x3140668009053e0284001800d059a0b6c007853f0a7615f42bc87f10c461a842fc8111006a0294336832508ca0dec2868787226a462498693f915c5) (ReplayFast.packedGroup 0 0x2800b0b8a0284001800107f61f44a184001800e001400585c50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33985 : (runProg 6 (evenMask 217) (s33985,get4 s33985 0) p33985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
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
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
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
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [12] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 43] [12] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h39 h44 h60 h64 h72 h76 h80 h84 h102 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,Z7120,(R u1 Z3 1)⟩,⟨Z1135,Z4691,Z1135,Z1135⟩,⟨(R u45 Z1880 45),(R (R (R Z5415 u20 20) u60 60) u84 84),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2809 u56 56),Z6064,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u8 Z148 8),Z4203,(R (R Z7515 u44 44) u108 108),(R u8 Z148 8)⟩,⟨Z1348,Z5116,Z1348,Z1348⟩,⟨(R Z2186 u108 108),Z5511,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3032,Z6414,Z3032,Z3032⟩⟩,⟨⟨Z466,(R Z4336 u102 102),(R (R Z7776 u44 44) u108 108),Z466⟩,⟨(R u93 Z1486 93),(R Z5219 u60 60),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2381 u102 102),Z5633,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3319,(R (R Z6632 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z758 80),Z4510,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1654 u128 128),(R (R (R Z5318 u20 20) u84 84) u102 102),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2558 113),(R Z5759 u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3591,Z6946,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,Z7176,(R u65 Z27 65)⟩,⟨Z1172,Z4730,Z1172,Z1172⟩,⟨(R u39 Z1984 39),Z5433,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2885 120),Z6092,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4242 u60 60),Z7591,(R u8 Z263 8)⟩,⟨Z1382,Z5142,Z1382,Z1382⟩,⟨Z2234,Z5537,Z2234,Z2234⟩,⟨Z3051,Z6462,Z3051,Z3051⟩⟩,⟨⟨Z531,Z4371,(R (R Z7825 u44 44) u108 108),Z531⟩,⟨(R u29 Z1502 29),Z5242,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),Z5667,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3392,Z6719,Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4536,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,(R (R Z5338 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u113 Z2612 113),(R Z5806 u102 102),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3644,(R (R Z6975 u44 44) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4136,(R (R Z7273 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z1201,(R (R Z5074 u20 20) u84 84),Z1201,Z1201⟩,⟨(R u39 (R u8 Z2039 8) 39),(R Z5455 u102 102),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z2952,Z6138,Z2952,Z2952⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R (R Z4276 u20 20) u84 84),Z7644,(R u39 (R u8 Z310 8) 39)⟩,⟨Z1407,Z5176,Z1407,Z1407⟩,⟨(R u109 Z2313 109),(R Z5569 u60 60),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6520,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4415,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1534 93),Z5263,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),(R Z5706 u60 60),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3458,(R (R Z6822 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z936,Z4572,Z936,Z936⟩,⟨(R Z1814 u103 103),(R (R Z5363 u20 20) u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2665 120),(R Z5861 u60 60),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3710,(R (R Z7017 u44 44) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4167,(R (R Z7336 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),Z5096,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,(R Z5479 u102 102),Z2136,Z2136⟩,⟨Z2991,(R (R Z6208 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4310 u20 20) u84 84),(R (R Z7713 u44 44) u108 108),(R u8 Z365 8)⟩,⟨(R u76 Z1455 76),(R (R Z5198 u20 20) u84 84),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2330 45),(R Z5599 u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3216 64),(R (R Z6576 u44 44) u108 108),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4459 u60 60),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1581 93),(R Z5295 u60 60),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),Z5736,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3527,Z6869,Z3527,Z3527⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4612 u60 60) u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,(R (R (R Z5384 u20 20) u84 84) u102 102),Z1848,Z1848⟩,⟨Z2754,(R (R Z6002 u44 44) u108 108),Z2754,Z2754⟩,⟨Z3760,(R (R Z7088 u44 44) u108 108),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3833,Z7137,(R u1 Z10 1)⟩,⟨Z1144,Z4702,Z1144,Z1144⟩,⟨Z1936,Z5419,Z1936,Z1936⟩,⟨(R u120 Z2820 120),Z6072,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4211,Z7535,(R (R Z190 u72 72) u84 84)⟩,⟨Z1355,(R Z5124 u60 60),Z1355,Z1355⟩,⟨Z2204,Z5521,Z2204,Z2204⟩,⟨Z3037,(R (R Z6422 u44 44) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z488 76),Z4351,Z7784,(R u76 Z488 76)⟩,⟨(R u93 Z1490 93),Z5224,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),(R Z5650 u60 60),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3325,(R (R Z6644 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z806 80),(R Z4518 u102 102),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5324 u20 20) u60 60) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),Z5774,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3615,Z6953,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3889,(R (R Z7220 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z1181,Z5058,Z1181,Z1181⟩,⟨(R u39 Z1996 39),(R Z5440 u60 60),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u120 Z2890 120) u128 128),Z6114,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R Z294 u72 72),Z4248,Z7597,(R Z294 u72 72)⟩,⟨Z1389,Z5147,Z1389,Z1389⟩,⟨(R Z2238 u108 108),(R Z5542 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3093,Z6472,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z542 76),Z4379,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1506 29),Z5247,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5674 u102 102),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3399,Z6735,Z3399,Z3399⟩⟩,⟨⟨Z883,Z4546,Z883,Z883⟩,⟨(R Z1760 u102 102),(R (R (R Z5343 u20 20) u84 84) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2616 113),(R (R Z5814 u60 60) u102 102),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3672,(R (R Z6985 u44 44) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4143,Z7320,(R u65 Z67 65)⟩,⟨(R u8 Z1215 8),(R (R Z5078 u20 20) u84 84),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2048 8),(R Z5461 u60 60),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2975,Z6148,Z2975,Z2975⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4288 u20 20) u84 84),(R (R Z7660 u44 44) u108 108),(R Z347 u72 72)⟩,⟨Z1411,Z5182,Z1411,Z1411⟩,⟨(R u109 Z2317 109),(R Z5574 u60 60),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,(R (R Z6541 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z605 76),Z4426,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1553,(R Z5268 u102 102),Z1553,Z1553⟩,⟨(R u113 Z2513 113),Z5712,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3464,(R (R Z6841 u44 44) u108 108),Z3464,Z3464⟩⟩,⟨⟨Z980,Z4584,Z980,Z980⟩,⟨Z1819,(R (R Z5368 u20 20) u84 84),Z1819,Z1819⟩,⟨(R u49 Z2682 49),(R Z5872 u60 60),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3718,Z7022,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4179 u60 60),(R (R Z7363 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z1304,Z5101,Z1304,Z1304⟩,⟨(R Z2157 u44 44),Z5492,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2996,(R (R Z6266 u44 44) u108 108),Z2996,Z2996⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4316,(R (R Z7734 u44 44) u108 108),(R (R u8 Z374 8) u16 16)⟩,⟨(R u29 Z1469 29),(R (R (R Z5205 u20 20) u60 60) u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2334 45),(R Z5605 u60 60),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3259 u128 128),Z6584,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z696,Z4470,Z696,Z696⟩,⟨(R u93 Z1591 93),(R Z5300 u60 60),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),Z5741,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3536,Z6890,Z3536,Z3536⟩⟩,⟨⟨Z1096,(R Z4619 u102 102),Z1096,Z1096⟩,⟨Z1856,(R (R (R Z5389 u20 20) u84 84) u102 102),Z1856,Z1856⟩,⟨(R u120 Z2762 120),Z6012,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3764,Z7099,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,Z7141,(R u65 Z19 65)⟩,⟨Z1148,Z4707,Z1148,Z1148⟩,⟨Z1945,Z5424,Z1945,Z1945⟩,⟨(R u120 Z2869 120),(R (R Z6076 u44 44) u108 108),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4218 u102 102),(R (R Z7550 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1359,(R Z5129 u102 102),Z1359,Z1359⟩,⟨(R Z2211 u44 44),Z5527,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3043,Z6434,Z3043,Z3043⟩⟩,⟨⟨(R u76 Z497 76),(R Z4360 u60 60),(R (R Z7800 u44 44) u108 108),(R u76 Z497 76)⟩,⟨(R u93 Z1494 93),Z5229,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),Z5656,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3337,Z6674,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z813 80),Z4527,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5328 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),Z5788,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3619,Z6962,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4124,Z7240,(R u1 Z36 1)⟩,⟨Z1187,(R Z5064 u102 102),Z1187,Z1187⟩,⟨(R u39 Z2002 39),Z5444,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2916,Z6122,Z2916,Z2916⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4254 u20 20) u84 84),Z7601,(R Z298 u102 102)⟩,⟨Z1394,(R Z5158 u102 102),Z1394,Z1394⟩,⟨(R u45 Z2297 45),Z5550,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3102 u108 108),Z6480,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u76 Z547 76),Z4394,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1510 29),Z5253,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2490 49),(R Z5679 u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3424,(R (R Z6741 u44 44) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z908,Z4551,Z908,Z908⟩,⟨Z1765,(R (R Z5351 u20 20) u84 84),Z1765,Z1765⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z5845,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3680,Z6996,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4151,(R (R Z7325 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u120 Z1236 120),(R (R (R Z5085 u20 20) u60 60) u84 84),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u45 Z2084 45),Z5467,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2983,Z6156,Z2983,Z2983⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4294 u20 20) u84 84),(R (R Z7670 u44 44) u108 108),(R (R Z351 u72 72) u103 103)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z5190 u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2321 109),Z5580,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3202,Z6548,Z3202,Z3202⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4434 u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1557 29),Z5276,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2517 113),(R Z5719 u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3489,(R (R Z6856 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R Z986 u84 84),(R Z4595 u102 102),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1825,(R (R (R Z5373 u20 20) u84 84) u102 102),Z1825,Z1825⟩,⟨(R u113 Z2719 113),Z5954,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3733,Z7044,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4190 u20 20) u84 84),(R (R Z7377 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1322,(R Z5106 u102 102),Z1322,Z1322⟩,⟨Z2170,Z5498,Z2170,Z2170⟩,⟨Z3012,Z6354,Z3012,Z3012⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4322,(R (R Z7749 u44 44) u108 108),(R (R u8 Z379 8) u16 16)⟩,⟨(R u29 Z1473 29),Z5209,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2338 45),Z5612,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3263,Z6596,Z3263,Z3263⟩⟩,⟨⟨Z722,Z4486,Z722,Z722⟩,⟨(R u93 Z1595 93),Z5306,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2550 113),Z5746,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3543,(R (R Z6894 u44 44) u108 108),Z3543,Z3543⟩⟩,⟨⟨Z1111,Z4667,Z1111,Z1111⟩,⟨(R Z1865 u108 108),(R (R Z5402 u20 20) u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2773 120),Z6031,(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3793,Z7103,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R (R Z7153 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z1161,(R Z4724 u60 60),Z1161,Z1161⟩,⟨Z1949,Z5429,Z1949,Z1949⟩,⟨(R u120 Z2876 120),Z6084,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z244,Z4231,(R (R Z7571 u44 44) u108 108),Z244⟩,⟨Z1369,Z5137,Z1369,Z1369⟩,⟨Z2230,Z5532,Z2230,Z2230⟩,⟨Z3047,Z6454,Z3047,Z3047⟩⟩,⟨⟨(R u76 Z501 76),Z4366,(R (R Z7820 u44 44) u108 108),(R u76 Z501 76)⟩,⟨(R u93 Z1498 93),Z5234,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z5661,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3353,Z6696,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4532,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1729,(R (R Z5333 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u113 Z2602 113),(R Z5800 u102 102),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3635,Z6971,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4131,Z7259,(R u1 Z43 1)⟩,⟨Z1197,(R Z5070 u60 60),Z1197,Z1197⟩,⟨(R u39 Z2032 39),(R Z5451 u60 60),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2934 113),Z6132,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u39 (R u8 Z304 8) 39),(R (R Z4262 u20 20) u84 84),(R (R Z7614 u44 44) u108 108),(R u39 (R u8 Z304 8) 39)⟩,⟨Z1402,(R Z5163 u102 102),Z1402,Z1402⟩,⟨(R u45 Z2303 45),(R (R Z5556 u60 60) u102 102),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6505 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z564,Z4404,Z564,Z564⟩,⟨(R u93 Z1530 93),Z5258,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),(R Z5699 u60 60),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3452,(R (R Z6799 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R Z930 u84 84),(R Z4556 u102 102),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1800,(R (R Z5358 u20 20) u84 84),Z1800,Z1800⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z5852,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3686,Z7004,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4156 u102 102),Z7330,(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),Z5090,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),(R Z5474 u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2987,Z6196,Z2987,Z2987⟩⟩,⟨⟨(R u8 Z357 8),(R (R (R Z4304 u20 20) u60 60) u84 84),(R (R Z7698 u44 44) u108 108),(R u8 Z357 8)⟩,⟨Z1446,(R (R Z5194 u20 20) u84 84),Z1446,Z1446⟩,⟨(R u109 Z2325 109),Z5588,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3207 u128 128),Z6560,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4447,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),(R (R Z5282 u60 60) u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R Z5724 u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3498,(R (R Z6864 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4603 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R (R (R Z5379 u20 20) u60 60) u84 84),Z1834,Z1834⟩,⟨Z2734,Z5984,Z2734,Z2734⟩,⟨Z3741,Z7058,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4198,(R (R Z7381 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z1332,(R Z5112 u60 60),Z1332,Z1332⟩,⟨Z2182,(R Z5506 u60 60),Z2182,Z2182⟩,⟨Z3028,Z6382,Z3028,Z3028⟩⟩,⟨⟨(R u65 Z441 65),Z4329,Z7754,(R u65 Z441 65)⟩,⟨(R u29 Z1477 29),(R Z5213 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2359 109),(R Z5620 u102 102),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3280 64),Z6608,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4502 u60 60),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u64 Z1624 64),(R (R Z5313 u20 20) u84 84),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2554 113),(R Z5754 u102 102),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3575,Z6905,Z3575,Z3575⟩⟩,⟨⟨Z1124,Z4676,Z1124,Z1124⟩,⟨(R Z1869 u108 108),(R (R Z5407 u20 20) u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2787,Z6054,Z2787,Z2787⟩,⟨Z3800,Z7109,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3818,(R (R Z7121 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z1140,(R Z4698 u60 60),Z1140,Z1140⟩,⟨(R u109 Z1917 109),(R (R (R Z5416 u20 20) u60 60) u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2815 120),Z6066,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z4206,(R (R Z7524 u44 44) u108 108),(R (R Z165 u12 12) u20 20)⟩,⟨Z1352,(R Z5118 u102 102),Z1352,Z1352⟩,⟨Z2187,Z5516,Z2187,Z2187⟩,⟨Z3033,Z6416,Z3033,Z3033⟩⟩,⟨⟨Z478,Z4342,(R (R Z7777 u44 44) u108 108),Z478⟩,⟨(R u93 Z1487 93),Z5220,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,(R Z5644 u60 60),Z2382,Z2382⟩,⟨Z3320,(R (R Z6634 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u80 Z759 80),Z4511,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1659,(R (R Z5320 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2574,(R Z5760 u102 102),Z2574,Z2574⟩,⟨Z3595,Z6947,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,(R (R Z7181 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z1173,Z4731,Z1173,Z1173⟩,⟨(R u39 Z1987 39),(R Z5434 u102 102),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6094,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z267,(R Z4243 u60 60),Z7592,Z267⟩,⟨Z1383,Z5143,Z1383,Z1383⟩,⟨Z2235,(R Z5539 u60 60),Z2235,Z2235⟩,⟨Z3080,(R (R Z6466 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R Z536 u12 12),Z4374,(R (R Z7830 u44 44) u108 108),(R Z536 u12 12)⟩,⟨(R u29 Z1503 29),(R Z5244 u60 60),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2424 109),(R Z5669 u60 60),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3393,Z6720,Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4541 u60 60),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R (R Z5339 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u113 Z2613 113),(R (R Z5808 u60 60) u102 102),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3647,Z6976,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4138,(R (R Z7274 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z1203,(R (R Z5075 u20 20) u84 84),Z1203,Z1203⟩,⟨Z2041,Z5457,Z2041,Z2041⟩,⟨Z2963,(R (R Z6141 u44 44) u108 108),Z2963,Z2963⟩⟩,⟨⟨(R u39 Z320 39),(R (R (R Z4278 u20 20) u84 84) u102 102),(R (R Z7645 u44 44) u108 108),(R u39 Z320 39)⟩,⟨Z1408,Z5177,Z1408,Z1408⟩,⟨(R u109 Z2314 109),Z5570,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6534,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z599 76),Z4416,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1535 93),(R Z5265 u60 60),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z5707,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3460,Z6831,Z3460,Z3460⟩⟩,⟨⟨Z953,(R Z4579 u60 60),Z953,Z953⟩,⟨Z1815,(R (R (R Z5364 u20 20) u84 84) u102 102),Z1815,Z1815⟩,⟨(R u120 Z2666 120),(R Z5866 u60 60),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3712,(R (R Z7018 u44 44) u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4170,(R (R Z7346 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u93 Z1287 93),Z5097,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2144,(R Z5480 u102 102),Z2144,Z2144⟩,⟨Z2993,Z6242,Z2993,Z2993⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4311 u20 20) u84 84),(R (R Z7714 u44 44) u108 108),(R u8 Z366 8)⟩,⟨(R u76 Z1458 76),(R (R (R Z5199 u20 20) u84 84) u102 102),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u45 Z2331 45),Z5601,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,Z6579,Z3237,Z3237⟩⟩,⟨⟨(R Z693 u16 16),Z4462,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1582 93),Z5296,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),Z5737,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3528,Z6884,Z3528,Z3528⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4614 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1850,(R (R (R Z5385 u20 20) u84 84) u102 102),Z1850,Z1850⟩,⟨(R Z2755 u56 56),(R (R Z6003 u44 44) u108 108),(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3761,Z7095,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R (R Z7138 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z1145,Z4703,Z1145,Z1145⟩,⟨Z1937,Z5420,Z1937,Z1937⟩,⟨(R u120 Z2822 120),(R (R Z6073 u44 44) u108 108),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z194,Z4212,(R (R Z7539 u44 44) u108 108),Z194⟩,⟨Z1356,Z5125,Z1356,Z1356⟩,⟨Z2205,Z5522,Z2205,Z2205⟩,⟨Z3038,(R (R Z6424 u44 44) u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z489 76),Z4352,(R (R Z7797 u44 44) u108 108),(R u76 Z489 76)⟩,⟨(R u93 Z1491 93),Z5225,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),(R Z5651 u60 60),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3328,(R (R Z6648 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u80 Z807 80),(R Z4519 u102 102),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5325 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),Z5778,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3616,Z6954,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3930,(R (R Z7231 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1182,Z5059,Z1182,Z1182⟩,⟨(R u39 Z1998 39),Z5441,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R u120 Z2891 120) u128 128),Z6118,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4250,(R (R Z7598 u44 44) u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨Z1390,(R Z5148 u102 102),Z1390,Z1390⟩,⟨(R Z2239 u108 108),Z5544,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6474,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z543 76),Z4380,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1507 29),Z5248,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2470 80),(R Z5675 u102 102),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3413,Z6736,Z3413,Z3413⟩⟩,⟨⟨(R Z905 u20 20),Z4547,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1761 u102 102),(R (R Z5347 u20 20) u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2617 113),(R (R Z5815 u60 60) u102 102),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3675,Z6993,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4146,Z7322,(R u65 Z68 65)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R (R Z5079 u20 20) u84 84) u102 102),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u120 Z2073 120),Z5462,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2976,Z6150,Z2976,Z2976⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4291 u20 20) u84 84),(R (R Z7667 u44 44) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨Z1412,(R Z5184 u60 60),Z1412,Z1412⟩,⟨(R u109 Z2318 109),Z5576,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3169 64),(R (R Z6542 u44 44) u108 108),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4427,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1554 29),Z5270,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),Z5715,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3465,Z6843,Z3465,Z3465⟩⟩,⟨⟨(R Z983 u84 84),Z4587,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1821,(R (R (R Z5370 u20 20) u60 60) u84 84),Z1821,Z1821⟩,⟨(R u113 Z2708 113),Z5883,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3719,Z7023,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4183,Z7366,(R u65 Z115 65)⟩,⟨Z1307,Z5102,Z1307,Z1307⟩,⟨(R Z2158 u44 44),Z5493,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2997,(R (R Z6268 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4318,(R (R Z7741 u44 44) u108 108),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5206 u20 20) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2335 45),Z5606,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3260 u128 128),Z6586,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 Z708 80),Z4471,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1592 93),Z5302,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),Z5742,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3538,Z6891,Z3538,Z3538⟩⟩,⟨⟨Z1099,Z4651,Z1099,Z1099⟩,⟨Z1857,(R (R Z5398 u20 20) u84 84),Z1857,Z1857⟩,⟨(R u120 Z2764 120),Z6016,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3765,(R (R Z7100 u44 44) u108 108),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,Z7143,(R u65 Z20 65)⟩,⟨Z1154,Z4708,Z1154,Z1154⟩,⟨Z1946,Z5425,Z1946,Z1946⟩,⟨(R u120 Z2870 120),Z6078,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4219 u102 102),Z7568,(R u65 Z227 65)⟩,⟨Z1360,Z5133,Z1360,Z1360⟩,⟨(R Z2212 u44 44),(R Z5529 u60 60),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3044,Z6436,Z3044,Z3044⟩⟩,⟨⟨(R u76 Z498 76),Z4362,(R (R Z7801 u44 44) u108 108),(R u76 Z498 76)⟩,⟨(R u93 Z1495 93),Z5230,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5657,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3339,Z6676,Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4528,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5329 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),(R Z5796 u102 102),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3620,(R (R Z6964 u44 44) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4126 u20 20) u84 84),(R (R Z7241 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z1193,Z5066,Z1193,Z1193⟩,⟨(R u39 Z2003 39),(R Z5445 u102 102),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2921 113),Z6124,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z4256 u20 20) u84 84),Z7603,(R (R Z299 u72 72) u102 102)⟩,⟨Z1395,(R Z5159 u102 102),Z1395,Z1395⟩,⟨(R u45 Z2298 45),(R Z5552 u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6484,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z548 76),Z4395,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1527 93),(R Z5255 u60 60),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2493 49),Z5688,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3427,Z6744,Z3427,Z3427⟩⟩,⟨⟨Z926,Z4552,Z926,Z926⟩,⟨(R u39 Z1770 39),(R (R Z5352 u20 20) u84 84),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2651 u20 20) u56 56),Z5846,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3682,Z6997,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z87,Z4152,Z7326,Z87⟩,⟨(R u120 Z1242 120),(R (R Z5086 u20 20) u84 84),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u45 Z2089 45),Z5468,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2984,Z6160,Z2984,Z2984⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4295 u20 20) u84 84),(R (R Z7671 u44 44) u108 108),(R Z352 u103 103)⟩,⟨(R u76 Z1442 76),(R Z5191 u60 60),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2322 109),(R Z5584 u60 60),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3204,Z6550,Z3204,Z3204⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4435 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),(R Z5278 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),(R Z5720 u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3491,Z6857,Z3491,Z3491⟩⟩,⟨⟨Z988,(R Z4598 u102 102),Z988,Z988⟩,⟨Z1828,(R (R Z5375 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2720 113),Z5956,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3735,(R (R Z7046 u44 44) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4192 u20 20) u84 84),(R (R Z7378 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z1323,Z5108,Z1323,Z1323⟩,⟨Z2171,(R Z5500 u60 60),Z2171,Z2171⟩,⟨Z3015,Z6362,Z3015,Z3015⟩⟩,⟨⟨(R u1 Z408 1),Z4326,(R (R Z7750 u44 44) u108 108),(R u1 Z408 1)⟩,⟨(R u29 Z1474 29),Z5210,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2339 45),Z5616,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3267 64),(R (R Z6602 u44 44) u108 108),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z724,Z4487,Z724,Z724⟩,⟨Z1604,(R Z5310 u60 60),Z1604,Z1604⟩,⟨(R u113 Z2551 113),(R Z5750 u60 60),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3547,Z6895,Z3547,Z3547⟩⟩,⟨⟨Z1114,Z4668,Z1114,Z1114⟩,⟨(R Z1866 u108 108),(R (R Z5403 u20 20) u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2775 120),Z6046,(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3794,Z7105,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R (R Z7154 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z1167,(R Z4726 u60 60),Z1167,Z1167⟩,⟨Z1950,Z5430,Z1950,Z1950⟩,⟨(R u120 Z2878 120),Z6086,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z247,Z4232,(R (R Z7581 u44 44) u108 108),Z247⟩,⟨Z1370,Z5138,Z1370,Z1370⟩,⟨Z2231,(R Z5533 u102 102),Z2231,Z2231⟩,⟨Z3048,Z6456,Z3048,Z3048⟩⟩,⟨⟨Z502,Z4367,(R (R Z7821 u44 44) u108 108),Z502⟩,⟨(R u93 Z1499 93),Z5236,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),Z5662,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3357,Z6713,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4533,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1730,(R (R Z5334 u20 20) u84 84),Z1730,Z1730⟩,⟨(R u113 Z2603 113),(R Z5801 u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3637,Z6972,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4132,(R (R Z7265 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1198,Z5071,Z1198,Z1198⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5452,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u113 Z2939 113),Z6133,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4266 u20 20) u84 84),(R (R Z7616 u44 44) u108 108),(R u8 Z305 8)⟩,⟨Z1404,(R Z5164 u102 102),Z1404,Z1404⟩,⟨(R u45 Z2304 45),(R Z5557 u102 102),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6506 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4410 u60 60),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1531 93),(R Z5259 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z5700,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,(R (R Z6811 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R Z931 u84 84),Z4563,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1811,(R (R (R Z5360 u20 20) u60 60) u84 84),Z1811,Z1811⟩,⟨(R u120 Z2659 120),(R Z5854 u60 60),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3688,(R (R Z7009 u44 44) u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4162,Z7333,(R u1 Z91 1)⟩,⟨(R u29 Z1266 29),Z5091,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2121 109),(R Z5475 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2988,Z6200,Z2988,Z2988⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4306 u20 20) u84 84),(R (R Z7705 u44 44) u108 108),(R u8 Z359 8)⟩,⟨(R u76 Z1449 76),(R (R Z5195 u20 20) u84 84),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2326 109),Z5593,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3208 u128 128),Z6564,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4451,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),(R Z5283 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,Z5732,Z2522,Z2522⟩,⟨Z3503,(R (R Z6865 u44 44) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4604 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,(R (R Z5380 u20 20) u84 84),Z1837,Z1837⟩,⟨Z2742,Z5992,Z2742,Z2742⟩,⟨Z3756,Z7059,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4199,(R (R Z7494 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z1335,Z5113,Z1335,Z1335⟩,⟨(R Z2183 u108 108),(R Z5507 u60 60),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3029,Z6404,Z3029,Z3029⟩⟩,⟨⟨(R u65 Z446 65),Z4332,(R (R Z7769 u44 44) u108 108),(R u65 Z446 65)⟩,⟨(R u29 Z1483 29),Z5215,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2361 109),(R (R Z5622 u60 60) u102 102),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),Z6614,(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4503 u60 60),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1627 u16 16),(R (R Z5314 u20 20) u84 84),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2555 113),(R Z5755 u102 102),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3581,Z6909,Z3581,Z3581⟩⟩,⟨⟨Z1127,(R Z4683 u60 60),Z1127,Z1127⟩,⟨(R Z1870 u108 108),(R (R (R Z5409 u20 20) u60 60) u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u39 Z2803 39),Z6056,(R u39 Z2803 39),(R u39 Z2803 39)⟩,⟨Z3810,Z7110,Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R (R Z7130 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z1142,(R Z4699 u60 60),Z1142,Z1142⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5417 u20 20) u84 84),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u120 Z2817 120),Z6068,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u76 Z176 76),Z4207,(R (R Z7532 u44 44) u108 108),(R u76 Z176 76)⟩,⟨Z1353,Z5121,Z1353,Z1353⟩,⟨(R Z2188 u108 108),(R Z5518 u60 60),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3034,Z6418,Z3034,Z3034⟩⟩,⟨⟨(R Z481 u12 12),Z4343,(R (R Z7778 u44 44) u108 108),(R Z481 u12 12)⟩,⟨(R u93 Z1488 93),Z5221,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),Z5645,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3323,(R (R Z6636 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z776,Z4515,Z776,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5321 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,Z5769,Z2575,Z2575⟩,⟨Z3613,Z6950,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,Z7203,(R u65 Z29 65)⟩,⟨Z1175,Z4732,Z1175,Z1175⟩,⟨(R u39 Z1989 39),Z5437,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R u120 Z2888 120) u128 128),Z6096,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z281,Z4246,Z7593,Z281⟩,⟨Z1384,(R Z5145 u60 60),Z1384,Z1384⟩,⟨(R Z2236 u108 108),Z5540,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3082,(R (R Z6468 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u76 Z539 76),Z4375,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1504 29),Z5245,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2433 u103 103),Z5670,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3395,Z6723,Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4543 u60 60),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1753,(R (R Z5341 u20 20) u84 84),Z1753,Z1753⟩,⟨(R u113 Z2614 113),(R Z5809 u102 102),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3649,Z6977,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4140,(R (R Z7275 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u8 Z1204 8),(R (R Z5076 u20 20) u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2043 8),Z5458,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2965,(R (R Z6142 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z340,(R (R (R Z4280 u20 20) u84 84) u102 102),Z7652,Z340⟩,⟨Z1409,Z5178,Z1409,Z1409⟩,⟨(R u109 Z2315 109),Z5571,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6536,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4419,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1536 93),Z5266,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2511 113),(R Z5708 u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,(R (R Z6832 u44 44) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R Z959 u20 20),(R Z4580 u60 60),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1817 u103 103),(R (R Z5366 u20 20) u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2671 120),(R Z5867 u60 60),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3715,(R (R Z7019 u44 44) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4171,(R (R Z7355 u44 44) u108 108),(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),(R Z5099 u60 60),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2145,Z5488,Z2145,Z2145⟩,⟨Z2994,Z6244,Z2994,Z2994⟩⟩,⟨⟨(R u8 Z369 8),(R (R Z4312 u20 20) u84 84),(R (R Z7716 u44 44) u108 108),(R u8 Z369 8)⟩,⟨(R Z1461 u84 84),(R (R Z5202 u20 20) u84 84),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u45 Z2332 45),Z5602,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3255,Z6580,Z3255,Z3255⟩⟩,⟨⟨(R Z694 u16 16),Z4463,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1583 93),Z5297,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2528 49),Z5738,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3531,Z6887,Z3531,Z3531⟩⟩,⟨⟨Z1091,(R Z4615 u102 102),Z1091,Z1091⟩,⟨Z1851,(R (R (R (R Z5387 u20 20) u60 60) u84 84) u102 102),Z1851,Z1851⟩,⟨(R Z2756 u56 56),(R (R Z6004 u44 44) u108 108),(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3762,Z7097,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,Z7139,(R u1 Z15 1)⟩,⟨Z1146,Z4704,Z1146,Z1146⟩,⟨Z1940,Z5421,Z1940,Z1940⟩,⟨(R Z2839 u103 103),(R (R Z6074 u44 44) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z218,Z4215,(R (R Z7546 u44 44) u108 108),Z218⟩,⟨Z1357,Z5126,Z1357,Z1357⟩,⟨Z2209,(R Z5523 u102 102),Z2209,Z2209⟩,⟨Z3041,Z6428,Z3041,Z3041⟩⟩,⟨⟨Z491,(R Z4358 u60 60),(R (R Z7798 u44 44) u108 108),Z491⟩,⟨(R u93 Z1492 93),(R Z5226 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5653,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3333,Z6656,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4520 u102 102),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5326 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),Z5781,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3617,Z6959,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4122,Z7233,(R u65 Z34 65)⟩,⟨Z1184,Z5060,Z1184,Z1184⟩,⟨(R u39 Z1999 39),Z5442,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R u120 Z2892 120) u128 128),Z6120,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4251,Z7599,(R (R Z296 u72 72) u102 102)⟩,⟨Z1392,Z5155,Z1392,Z1392⟩,⟨(R Z2240 u108 108),Z5546,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3100 u128 128),Z6476,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u76 Z544 76),Z4384,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1508 29),(R Z5249 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2476 80),(R (R Z5677 u60 60) u102 102),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3417,Z6738,Z3417,Z3417⟩⟩,⟨⟨(R Z906 u20 20),Z4548,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1762,(R (R (R Z5349 u20 20) u60 60) u84 84),Z1762,Z1762⟩,⟨Z2628,(R Z5816 u102 102),Z2628,Z2628⟩,⟨Z3677,(R (R Z6994 u44 44) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4147,Z7323,(R u65 Z69 65)⟩,⟨Z1229,(R (R Z5082 u20 20) u84 84),Z1229,Z1229⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5463,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z2978,Z6152,Z2978,Z2978⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4292 u20 20) u84 84),(R (R Z7668 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1413,Z5185,Z1413,Z1413⟩,⟨(R u109 Z2319 109),(R Z5578 u60 60),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3171 64),(R (R Z6543 u44 44) u108 108),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4428,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1555 29),Z5272,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),Z5716,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3467,Z6848,Z3467,Z3467⟩⟩,⟨⟨(R Z984 u84 84),Z4588,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1822,(R (R Z5371 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u113 Z2713 113),Z5907,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3721,Z7040,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4186,Z7368,(R u65 Z116 65)⟩,⟨Z1315,Z5103,Z1315,Z1315⟩,⟨(R Z2159 u44 44),Z5494,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2998,Z6272,Z2998,Z2998⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4319,Z7742,(R (R u8 Z377 8) u16 16)⟩,⟨(R u29 Z1471 29),(R (R Z5207 u20 20) u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2336 45),Z5607,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3261 u128 128),Z6588,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 Z710 80),Z4472,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1593 93),(R Z5304 u60 60),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),(R Z5744 u60 60),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3540,Z6892,Z3540,Z3540⟩⟩,⟨⟨Z1107,Z4655,Z1107,Z1107⟩,⟨Z1860,(R (R (R Z5400 u20 20) u60 60) u84 84),Z1860,Z1860⟩,⟨Z2769,Z6020,Z2769,Z2769⟩,⟨Z3767,Z7101,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R (R Z7145 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z1155,(R Z4722 u60 60),Z1155,Z1155⟩,⟨Z1947,Z5426,Z1947,Z1947⟩,⟨(R u120 Z2872 120),Z6080,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4220 u102 102),Z7569,(R u65 Z232 65)⟩,⟨Z1362,(R Z5135 u60 60),Z1362,Z1362⟩,⟨Z2215,Z5530,Z2215,Z2215⟩,⟨Z3045,Z6440,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z499 76),Z4363,(R (R Z7818 u44 44) u108 108),(R u76 Z499 76)⟩,⟨(R u93 Z1496 93),(R Z5232 u60 60),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5658,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3341,Z6680,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4530,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1712,(R (R Z5330 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u49 Z2590 49),(R Z5797 u102 102),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3632,Z6965,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4128 u20 20) u84 84),(R (R Z7250 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z1195,Z5067,Z1195,Z1195⟩,⟨Z2030,Z5448,Z2030,Z2030⟩,⟨(R u113 Z2927 113),Z6128,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z300,(R (R Z4258 u20 20) u84 84),(R (R Z7605 u44 44) u108 108),Z300⟩,⟨Z1396,(R Z5160 u102 102),Z1396,Z1396⟩,⟨(R u45 Z2299 45),(R Z5553 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6488,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z554,Z4399,Z554,Z554⟩,⟨(R u93 Z1528 93),Z5256,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2497 49),(R Z5695 u60 60),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3428,(R (R Z6757 u44 44) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z927,(R Z4554 u102 102),Z927,Z927⟩,⟨Z1789,(R (R Z5353 u20 20) u84 84),Z1789,Z1789⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z5850 u60 60),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3683,(R (R Z7002 u44 44) u108 108),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z88,(R Z4154 u102 102),Z7327,Z88⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5087 u20 20) u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u109 Z2110 109),Z5471,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2985,Z6164,Z2985,Z2985⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4296 u20 20) u84 84),Z7675,(R u8 Z354 8)⟩,⟨Z1443,Z5192,Z1443,Z1443⟩,⟨(R u109 Z2323 109),(R Z5585 u60 60),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3205 u128 128),Z6552,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4436 u102 102),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1565 29),(R Z5279 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2519 113),(R (R Z5722 u60 60) u102 102),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3495,Z6858,Z3495,Z3495⟩⟩,⟨⟨Z1042,(R Z4599 u102 102),Z1042,Z1042⟩,⟨Z1830,(R (R Z5376 u20 20) u84 84),Z1830,Z1830⟩,⟨(R u113 Z2726 113),Z5958,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3737,Z7055,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4194,(R (R Z7379 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z1327,Z5109,Z1327,Z1327⟩,⟨Z2179,Z5501,Z2179,Z2179⟩,⟨Z3018,Z6366,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z420 1),Z4327,(R (R Z7751 u44 44) u108 108),(R u1 Z420 1)⟩,⟨(R u29 Z1475 29),Z5211,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2356 109),(R Z5618 u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3268 64),(R (R Z6603 u44 44) u108 108),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4491,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,(R Z5311 u60 60),Z1606,Z1606⟩,⟨(R u113 Z2552 113),(R Z5751 u60 60),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3564,Z6896,Z3564,Z3564⟩⟩,⟨⟨Z1116,Z4671,Z1116,Z1116⟩,⟨Z1867,(R (R (R Z5405 u20 20) u60 60) u84 84),Z1867,Z1867⟩,⟨Z2778,Z6050,Z2778,Z2778⟩,⟨Z3795,Z7107,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R (R Z7156 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z1169,(R Z4727 u60 60),Z1169,Z1169⟩,⟨(R u39 Z1980 39),Z5431,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2879 120),Z6088,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u8 Z261 8),Z4234,Z7588,(R u8 Z261 8)⟩,⟨Z1374,(R Z5139 u102 102),Z1374,Z1374⟩,⟨Z2232,Z5535,Z2232,Z2232⟩,⟨Z3049,Z6458,Z3049,Z3049⟩⟩,⟨⟨Z510,Z4368,(R (R Z7823 u44 44) u108 108),Z510⟩,⟨Z1500,Z5237,Z1500,Z1500⟩,⟨(R u109 Z2412 109),(R Z5663 u102 102),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3359,Z6714,Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4534,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1733,(R (R Z5335 u20 20) u84 84),Z1733,Z1733⟩,⟨(R u113 Z2604 113),(R Z5802 u102 102),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3639,Z6973,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4134,Z7269,(R u1 Z45 1)⟩,⟨Z1199,Z5072,Z1199,Z1199⟩,⟨(R u39 Z2035 39),Z5453,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2942,Z6134,Z2942,Z2942⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4270 u20 20) u84 84),(R (R Z7636 u44 44) u108 108),(R u8 Z308 8)⟩,⟨Z1405,Z5173,Z1405,Z1405⟩,⟨(R u45 Z2306 45),(R Z5558 u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6508 u44 44) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4411 u60 60),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1532 93),Z5261,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),Z5701,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3455,Z6819,Z3455,Z3455⟩⟩,⟨⟨(R Z932 u84 84),Z4564,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1812 u103 103),(R (R Z5361 u20 20) u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2660 120),Z5855,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3707,Z7014,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4163,Z7334,(R u1 Z92 1)⟩,⟨(R u29 Z1267 29),Z5092,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2122 109),(R Z5476 u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2989,(R (R Z6205 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4307 u20 20) u84 84),Z7709,(R u8 Z360 8)⟩,⟨(R u76 Z1451 76),(R (R Z5196 u20 20) u84 84),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2328 109),Z5596,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,(R (R Z6574 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4452,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1569 29),(R Z5284 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2523 49),Z5733,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3505,(R (R Z6866 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4610 u60 60) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,(R (R Z5381 u20 20) u84 84),Z1845,Z1845⟩,⟨Z2751,Z5996,Z2751,Z2751⟩,⟨Z3758,Z7060,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4200,Z7503,(R u65 Z130 65)⟩,⟨Z1342,Z5114,Z1342,Z1342⟩,⟨(R Z2184 u108 108),Z5508,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3030,Z6408,Z3030,Z3030⟩⟩,⟨⟨Z455,(R Z4334 u102 102),Z7770,Z455⟩,⟨(R u93 Z1484 93),Z5216,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),(R Z5623 u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 (R (R Z3286 u56 56) u60 60) 64),Z6620,(R u64 (R (R Z3286 u56 56) u60 60) 64),(R u64 (R (R Z3286 u56 56) u60 60) 64)⟩⟩,⟨⟨Z750,Z4506,Z750,Z750⟩,⟨(R u80 Z1640 80),(R (R Z5316 u20 20) u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2556 113),(R Z5756 u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3582,(R (R Z6910 u44 44) u108 108),Z3582,Z3582⟩⟩,⟨⟨Z1133,Z4686,Z1133,Z1133⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5410 u20 20) u84 84),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2805,Z6060,Z2805,Z2805⟩,⟨Z3811,(R (R Z7111 u44 44) u108 108),Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,Z7132,(R u1 Z9 1)⟩,⟨Z1143,(R Z4700 u60 60),Z1143,Z1143⟩,⟨Z1931,Z5418,Z1931,Z1931⟩,⟨(R u120 Z2818 120),Z6070,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u76 Z182 76),Z4210,Z7533,(R u76 Z182 76)⟩,⟨Z1354,Z5122,Z1354,Z1354⟩,⟨Z2189,Z5520,Z2189,Z2189⟩,⟨Z3035,(R (R Z6421 u44 44) u108 108),Z3035,Z3035⟩⟩,⟨⟨(R Z483 u12 12),Z4350,(R (R Z7779 u44 44) u108 108),(R Z483 u12 12)⟩,⟨(R u93 Z1489 93),Z5223,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5646,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3324,(R (R Z6640 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4516,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5322 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),Z5773,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3614,(R (R Z6952 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R (R Z7208 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1180,(R (R Z5057 u20 20) u84 84),Z1180,Z1180⟩,⟨(R u39 Z1994 39),Z5438,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u120 Z2889 120),Z6108,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z290,Z4247,Z7595,Z290⟩,⟨Z1386,Z5146,Z1386,Z1386⟩,⟨(R Z2237 u108 108),Z5541,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3087,Z6470,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z541 76),Z4378,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1505 29),Z5246,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,Z5671,Z2435,Z2435⟩,⟨Z3397,(R (R Z6724 u44 44) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4544 u60 60),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1759 u102 102),(R (R Z5342 u20 20) u84 84),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2615 113),(R Z5810 u102 102),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3671,Z6984,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4142,(R (R Z7313 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u8 Z1209 8),(R (R Z5077 u20 20) u84 84),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2045 8),Z5459,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2973,Z6146,Z2973,Z2973⟩⟩,⟨⟨Z343,(R (R Z4286 u20 20) u84 84),(R (R Z7653 u44 44) u108 108),Z343⟩,⟨Z1410,(R Z5180 u60 60),Z1410,Z1410⟩,⟨(R u109 Z2316 109),Z5572,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6540,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4423,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1552,Z5267,Z1552,Z1552⟩,⟨(R u113 Z2512 113),Z5710,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3463,Z6840,Z3463,Z3463⟩⟩,⟨⟨(R Z960 u20 20),Z4583,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1818,(R (R Z5367 u20 20) u84 84),Z1818,Z1818⟩,⟨(R Z2678 u84 84),Z5868,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3716,(R (R Z7020 u44 44) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4172,Z7362,(R u1 Z103 1)⟩,⟨(R u93 Z1293 93),Z5100,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z5489,Z2156,Z2156⟩,⟨Z2995,Z6260,Z2995,Z2995⟩⟩,⟨⟨(R u8 Z372 8),Z4314,Z7733,(R u8 Z372 8)⟩,⟨(R u29 Z1468 29),(R (R Z5203 u20 20) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2333 45),Z5603,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3258 u128 128),Z6582,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4467,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),Z5298,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),(R Z5740 u60 60),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3533,Z6889,Z3533,Z3533⟩⟩,⟨⟨Z1095,(R Z4616 u102 102),Z1095,Z1095⟩,⟨Z1854,(R (R (R Z5388 u20 20) u84 84) u102 102),Z1854,Z1854⟩,⟨(R Z2757 u56 56),Z6008,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3763,Z7098,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,Z7140,(R u1 Z18 1)⟩,⟨Z1147,Z4706,Z1147,Z1147⟩,⟨Z1943,(R Z5422 u102 102),Z1943,Z1943⟩,⟨(R u120 Z2867 120),(R (R Z6075 u44 44) u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4216,(R (R Z7547 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1358,Z5128,Z1358,Z1358⟩,⟨(R Z2210 u44 44),Z5526,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3042,Z6430,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z496 76),(R Z4359 u60 60),(R (R Z7799 u44 44) u108 108),(R u76 Z496 76)⟩,⟨(R u93 Z1493 93),Z5228,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),(R Z5654 u102 102),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3335,Z6664,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4526,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5327 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),Z5782,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3618,Z6961,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z4123,Z7235,Z35⟩,⟨Z1186,Z5062,Z1186,Z1186⟩,⟨(R u39 Z2001 39),Z5443,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u49 Z2895 49),Z6121,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4252,Z7600,(R (R Z297 u72 72) u102 102)⟩,⟨Z1393,Z5156,Z1393,Z1393⟩,⟨Z2241,Z5549,Z2241,Z2241⟩,⟨(R (R Z3101 u108 108) u128 128),Z6478,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4388 u102 102),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1509 29),Z5252,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z5678 u102 102),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3422,Z6740,Z3422,Z3422⟩⟩,⟨⟨(R Z907 u20 20),Z4550,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1763 u102 102),(R (R Z5350 u20 20) u84 84),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z5844 u60 60),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3679,Z6995,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4148,Z7324,(R u65 Z70 65)⟩,⟨(R u120 Z1231 120),(R (R Z5083 u20 20) u84 84),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2083,(R Z5464 u102 102),Z2083,Z2083⟩,⟨Z2979,Z6154,Z2979,Z2979⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4293 u20 20) u84 84),(R (R Z7669 u44 44) u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨Z1414,Z5186,Z1414,Z1414⟩,⟨(R u109 Z2320 109),Z5579,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3183,(R (R Z6544 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨Z618,Z4432,Z618,Z618⟩,⟨(R u29 Z1556 29),Z5275,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2516 113),(R Z5718 u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3488,(R (R Z6849 u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R Z985 u84 84),(R Z4594 u102 102),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1824,(R (R Z5372 u20 20) u84 84),Z1824,Z1824⟩,⟨(R u113 Z2714 113),(R (R Z5926 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3724,Z7041,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4187,(R (R Z7370 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1321,Z5104,Z1321,Z1321⟩,⟨Z2161,(R Z5496 u60 60),Z2161,Z2161⟩,⟨Z2999,Z6280,Z2999,Z2999⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4320,(R (R Z7748 u44 44) u108 108),(R (R u8 Z378 8) u16 16)⟩,⟨(R u29 Z1472 29),Z5208,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2337 45),(R Z5608 u102 102),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3262 u128 128),Z6592,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4478 u102 102),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1594 93),Z5305,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),Z5745,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3542,Z6893,Z3542,Z3542⟩⟩,⟨⟨Z1108,(R Z4663 u60 60),Z1108,Z1108⟩,⟨Z1863,(R (R Z5401 u20 20) u84 84),Z1863,Z1863⟩,⟨(R u120 Z2771 120),Z6030,(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3773,Z7102,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R (R Z7152 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z1158,(R Z4723 u60 60),Z1158,Z1158⟩,⟨Z1948,(R Z5428 u60 60),Z1948,Z1948⟩,⟨(R u120 Z2873 120),Z6082,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4227,Z7570,(R u65 Z233 65)⟩,⟨Z1368,Z5136,Z1368,Z1368⟩,⟨Z2229,Z5531,Z2229,Z2229⟩,⟨Z3046,Z6444,Z3046,Z3046⟩⟩,⟨⟨(R u76 Z500 76),Z4364,(R (R Z7819 u44 44) u108 108),(R u76 Z500 76)⟩,⟨(R u93 Z1497 93),Z5233,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2398 45),(R Z5660 u60 60),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3352,Z6692,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z819 80),Z4531,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1723,(R (R (R Z5331 u20 20) u84 84) u102 102),Z1723,Z1723⟩,⟨(R u49 Z2591 49),(R (R Z5799 u60 60) u102 102),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3633,Z6966,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4130,(R (R Z7258 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z1196,Z5068,Z1196,Z1196⟩,⟨(R u39 Z2031 39),Z5449,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2933 113),Z6130,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4260 u20 20) u84 84),(R (R Z7612 u44 44) u108 108),(R u8 Z302 8)⟩,⟨Z1401,(R (R Z5162 u60 60) u102 102),Z1401,Z1401⟩,⟨(R u45 Z2300 45),(R Z5554 u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3105,Z6500,Z3105,Z3105⟩⟩,⟨⟨Z557,Z4403,Z557,Z557⟩,⟨(R u93 Z1529 93),Z5257,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2498 49),Z5696,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3451,(R (R Z6772 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z928,(R Z4555 u102 102),Z928,Z928⟩,⟨Z1799,(R (R Z5357 u20 20) u84 84),Z1799,Z1799⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z5851 u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3684,Z7003,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4155 u102 102),Z7328,(R u1 Z89 1)⟩,⟨Z1254,Z5088,Z1254,Z1254⟩,⟨(R u109 Z2115 109),Z5472,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2986,Z6184,Z2986,Z2986⟩⟩,⟨⟨(R u8 Z356 8),(R (R (R Z4302 u20 20) u60 60) u84 84),(R (R Z7690 u44 44) u108 108),(R u8 Z356 8)⟩,⟨(R u76 Z1445 76),(R (R Z5193 u20 20) u84 84),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2324 109),Z5586,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3206 u128 128),Z6556,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4443,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1566 29),(R Z5280 u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2520 113),(R Z5723 u102 102),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3496,(R (R Z6863 u44 44) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4602 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,(R (R Z5377 u20 20) u84 84),Z1831,Z1831⟩,⟨Z2731,Z5964,Z2731,Z2731⟩,⟨Z3738,Z7056,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4196,(R (R Z7380 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z1330,Z5110,Z1330,Z1330⟩,⟨Z2180,Z5502,Z2180,Z2180⟩,⟨Z3026,(R (R Z6374 u44 44) u108 108),Z3026,Z3026⟩⟩,⟨⟨(R u65 Z440 65),Z4328,(R (R Z7752 u44 44) u108 108),(R u65 Z440 65)⟩,⟨(R u29 Z1476 29),Z5212,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2358 109),(R Z5619 u102 102),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3274 64),(R (R Z6604 u44 44) u108 108),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4495,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u64 Z1621 64),Z5312,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2553 113),Z5752,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3566,Z6903,Z3566,Z3566⟩⟩,⟨⟨Z1119,Z4675,Z1119,Z1119⟩,⟨(R Z1868 u108 108),(R (R Z5406 u20 20) u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2785 u102 102),Z6052,(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3799,Z7108,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,Z7175,(R u65 Z26 65)⟩,⟨Z1171,(R Z4728 u60 60),Z1171,Z1171⟩,⟨(R u39 Z1983 39),Z5432,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2882 120),Z6090,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u8 Z262 8),Z4235,(R (R Z7590 u44 44) u108 108),(R u8 Z262 8)⟩,⟨Z1380,Z5141,Z1380,Z1380⟩,⟨Z2233,Z5536,Z2233,Z2233⟩,⟨Z3050,Z6460,Z3050,Z3050⟩⟩,⟨⟨Z512,Z4370,(R (R Z7824 u44 44) u108 108),Z512⟩,⟨(R u29 Z1501 29),(R Z5238 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2420 109),Z5666,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3361,Z6718,Z3361,Z3361⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4535,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1734,(R (R (R Z5337 u20 20) u60 60) u84 84),Z1734,Z1734⟩,⟨(R u113 Z2605 113),(R (R Z5804 u60 60) u102 102),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3642,Z6974,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4135,(R (R Z7272 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z1200,(R (R Z5073 u20 20) u84 84),Z1200,Z1200⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5454,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2946,Z6136,Z2946,Z2946⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R (R Z4272 u20 20) u84 84),Z7640,(R u39 (R u8 Z309 8) 39)⟩,⟨Z1406,(R Z5175 u60 60),Z1406,Z1406⟩,⟨(R u45 Z2312 45),Z5567,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6512,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4414,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1533 93),Z5262,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),(R Z5705 u60 60),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3456,Z6821,Z3456,Z3456⟩⟩,⟨⟨(R Z933 u84 84),Z4568,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1813 u103 103),(R (R Z5362 u20 20) u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2662,Z5856,Z2662,Z2662⟩,⟨Z3708,(R (R Z7016 u44 44) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4166,Z7335,(R u1 Z99 1)⟩,⟨(R u93 Z1281 93),(R Z5093 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,(R (R Z5478 u60 60) u102 102),Z2133,Z2133⟩,⟨Z2990,(R (R Z6206 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4308 u20 20) u84 84),(R (R Z7712 u44 44) u108 108),(R u8 Z363 8)⟩,⟨Z1452,(R (R Z5197 u20 20) u84 84),Z1452,Z1452⟩,⟨Z2329,Z5598,Z2329,Z2329⟩,⟨Z3211,(R (R Z6575 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z671,(R Z4458 u60 60),Z671,Z671⟩,⟨(R u93 Z1580 93),Z5293,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),(R Z5735 u60 60),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,(R (R Z6867 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4611 u60 60) u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,(R (R (R Z5383 u20 20) u84 84) u102 102),Z1847,Z1847⟩,⟨Z2752,Z5998,Z2752,Z2752⟩,⟨Z3759,(R (R Z7061 u44 44) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,Z4202,(R (R Z7505 u44 44) u108 108),Z141⟩,⟨Z1347,Z5115,Z1347,Z1347⟩,⟨(R Z2185 u108 108),Z5510,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3031,Z6412,Z3031,Z3031⟩⟩,⟨⟨Z459,(R Z4335 u102 102),Z7771,Z459⟩,⟨(R u93 Z1485 93),Z5217,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2365 109),(R Z5624 u102 102),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3318,(R (R Z6630 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z755 80),Z4507,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1646 80),(R (R Z5317 u20 20) u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2557 113),(R (R Z5758 u60 60) u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3589,Z6920,Z3589,Z3589⟩⟩,⟨⟨Z1134,Z4687,Z1134,Z1134⟩,⟨(R u45 Z1879 45),(R (R Z5411 u20 20) u84 84),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u39 Z2807 39),Z6062,(R u39 Z2807 39),(R u39 Z2807 39)⟩,⟨Z3813,Z7115,Z3813,Z3813⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33985 ok33985)
