import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s33037 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506491) (lf 7305649325995941199894) (lf 155653)) (node (lf 1044936279962468488) (lf 954868679756505152) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535388872717) (lf 138555109113976) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478765) (lf 1130522262853320712) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9195012228) (lf 3277175) (lf 936857579513495620) (lf 9195012228)) (node (lf 1482805) (lf 17046683664) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364884) (lf 9150593953745941037086) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 112434528969722038816768052) (lf 1130504672680280102) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5570224147) (lf 11544059948) (lf 5570224147) (lf 5570224147)) (node (lf 136901614297257) (lf 1144026463994478608) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810525) (lf 9150593961442522431532) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466033208) (lf 1130538760896692312) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15101075615) (lf 1135014319085289502) (lf 15101075615) (lf 15101075615)) (node (lf 12953575599) (lf 139649520484396) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 9150539923744552026166) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 9076536751577721241612) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335431) (lf 3490125) (lf 972867685371641892) (lf 1335431)) (node (lf 59926403915789) (lf 116553870327875) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806735) (lf 9371729701549977747484) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307497500845) (lf 1044920335097200652) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 24740957921293) (lf 3539325) (lf 1098997064119550020) (lf 24740957921293)) (node (lf 103915996881045) (lf 1144001175226662928) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881943) (lf 864786797241565230) (lf 122610110881943) (lf 122610110881943)) (node (lf 9298276040563618513076) (lf 936849887965347896) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 117110136283269) (lf 13691543628) (lf 117110136283269) (lf 117110136283269)) (node (lf 94905178124558540946620442) (lf 100066027552796) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353229) (lf 9150404811357684154414) (lf 16980353229) (lf 16980353229)) (node (lf 136905641238713) (lf 630578719186059272) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10773132750418740527108) (lf 94568939372588) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 581699) (lf 116560312827956) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 9371900858127027437632) (lf 7315693605) (lf 7315693605)) (node (lf 3244303) (lf 7969930265536739541004) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 936839987327434790) (lf 4630683653)) (node (lf 4228243471) (lf 1135023662652096579) (lf 4228243471) (lf 4228243471)) (node (lf 53331750395921) (lf 9298275991627431346204) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773485231) (lf 1130517865209397262) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 918828891447050372) (lf 94568939094032) (lf 8560262142076933308496) (lf 918828891447050372)) (node (lf 65424633258007) (lf 1135001672419213328) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901719) (lf 963875884648546368) (lf 8120901719) (lf 8120901719)) (node (lf 113038991888536552793096246) (lf 130852286480452) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 118208171532423) (lf 16643981347) (lf 118208171532423) (lf 118208171532423)) (node (lf 9224227824150015983770) (lf 112160789856286) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587351) (lf 9298276001523035996206) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050675347516) (lf 7969822176946659196936) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10847144912193109418018) (lf 1008901984982138926) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 126457193447558) (lf 12885540928) (lf 126457193447558) (lf 126457193447558)) (node (lf 7986864231) (lf 1135023662652096590) (lf 7986864231) (lf 7986864231)) (node (lf 3408159) (lf 7969822180245194080270) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764917767) (lf 3178857) (lf 7969885253729721565240) (lf 4764917767)) (node (lf 4362461201) (lf 1144052856904466556) (lf 4362461201) (lf 4362461201)) (node (lf 64327135158341) (lf 7822239229252087496734) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 137998776172566) (lf 16577896691) (lf 16577896691))) (node (node (lf 95667109314694) (lf 136350381572112) (lf 9076897092324469669996) (lf 95667109314694)) (node (lf 9076626847213796245654) (lf 918834384642424848) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608356753915930) (lf 7527055302971760164908) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372063017957968232630) (lf 972891879123910736) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10537312397) (lf 1008913529384468508) (lf 10537312397) (lf 10537312397)) (node (lf 16980091061) (lf 14362673238) (lf 16980091061) (lf 16980091061)) (node (lf 1843417) (lf 1135006070466002996) (lf 1843417) (lf 1843417)) (node (lf 2089213) (lf 8560226073697495678984) (lf 2089213) (lf 2089213))) (node (node (lf 8486285992611741450374) (lf 1008905283517022260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047159877) (lf 15033172046) (lf 7047159877) (lf 7047159877)) (node (lf 1621361843598311524) (lf 9298276029010826690656) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3391789) (lf 9002983963562884136974) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 9002839852772854530070) (lf 155659)) (node (lf 90068884478223274941366282) (lf 954875276826345539) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344237589254090412032012) (lf 9150296715071022415900) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484331) (lf 1130533257969762312) (lf 16980484331) (lf 16980484331))) (node (node (lf 11275411588) (lf 3408249) (lf 1071965570347876420) (lf 11275411588)) (node (lf 64325255864341) (lf 954848888546885648) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 9372062969021915398174) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576181) (lf 936839992360697894) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013723795) (lf 11677491246) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184553) (lf 1117009263874179088) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510321693) (lf 9372062976718496792620) (lf 6510321693) (lf 6510321693)) (node (lf 136905775554793) (lf 1130534363923857512) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 123158188507292) (lf 107214464679988) (lf 123158188507292) (lf 123158188507292)) (node (lf 12819292319) (lf 112161863598126) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 9298167919530025418806) (lf 1990891) (lf 1990891)) (node (lf 3449251) (lf 7674674273965792755724) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3293523) (lf 8560181053094384680996) (lf 1597579)) (node (lf 130304812884133) (lf 117660831105102) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197523471) (lf 7822338307344378200092) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438324303) (lf 1071941932861472780) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 42334217805837) (lf 3441023) (lf 7969930297422576746566) (lf 42334217805837)) (node (lf 9002857885867424759972) (lf 100066832859152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1116988376374771758) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040562678857908) (lf 108862053597252) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 954862087049461892) (lf 639043) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548443) (lf 116558702215196) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 7822284274044454305838) (lf 6510338135) (lf 6510338135)) (node (lf 16711884985) (lf 6789041405042750504968) (lf 16711884985) (lf 16711884985))) (node (node (lf 95119098552453) (lf 1116999921515298860) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 138550545711156) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 954875276826361932) (lf 15906709733) (lf 15906709733)) (node (lf 3195157) (lf 8560262104693537964044) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 7969930279830390702118) (lf 11074084997)) (node (lf 96218744414351) (lf 1135024764781297750) (lf 96218744414351) (lf 96218744414351)) (node (lf 15034097868) (lf 1144006674933071902) (lf 15034097868) (lf 15034097868)) (node (lf 1958125) (lf 1071941932995690510) (lf 1958125) (lf 1958125))) (node (node (lf 25840603766799) (lf 100066497314832) (lf 9003056057440805912656) (lf 25840603766799)) (node (lf 101717107859607) (lf 918829986595848208) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967257) (lf 954875282463555660) (lf 8120967257) (lf 8120967257)) (node (lf 136905775440087) (lf 936857584546742342) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 963857191810515078) (lf 16912769148) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389140541) (lf 123155906297886) (lf 8389140541) (lf 8389140541)) (node (lf 12986944728738600517712) (lf 7822239241346715402292) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16980549869) (lf 891787497708224520) (lf 16980549869) (lf 16980549869))) (node (node (lf 100617059377319) (lf 1135002774548742190) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973270597) (lf 136352327729216) (lf 5973270597) (lf 5973270597)) (node (lf 16040927463) (lf 1117015860944044110) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 972855590743736334) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3195245) (lf 7969930289725995352120) (lf 11208302727)) (node (lf 167130062766096) (lf 11543085072) (lf 167130062766096) (lf 167130062766096)) (node (lf 102762974726248130400632900) (lf 9371765731446508404766) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 1130494776941264932) (lf 16577880243) (lf 16577880243))) (node (node (lf 9346855575561) (lf 138551552344080) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558581) (lf 1116992771199516688) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 7084369473998944649260) (lf 2056413) (lf 2056413)) (node (lf 2039929) (lf 1130531063778312272) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 878296495940796446) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 17047027838) (lf 1564735) (lf 1564735)) (node (lf 827459) (lf 7527136373262611120182) (lf 827459) (lf 827459)) (node (lf 2089185) (lf 9002983960264349253640) (lf 2089185) (lf 2089185))) (node (node (lf 92919941079177) (lf 918834390481076278) (lf 92919941079177) (lf 92919941079177)) (node (lf 5973352457) (lf 117661971955796) (lf 5973352457) (lf 5973352457)) (node (lf 15638241449) (lf 698134917183275016) (lf 15638241449) (lf 15638241449)) (node (lf 3244337) (lf 7969732111551181389844) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 9002947939163911618582) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 1008918479804039244) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472298815690) (lf 7527046286976412385308) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 130307900154029) (lf 698136016963354636) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5033287691) (lf 3187075) (lf 1044949469739221060) (lf 5033287691)) (node (lf 101716973740197) (lf 783713199668314128) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 864785697729937452) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641205973) (lf 1130531060959739942) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46732801187861) (lf 13087703092) (lf 46732801187861) (lf 46732801187861)) (node (lf 1116998273120764072) (lf 1135043453861691408) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 8389369933) (lf 7896017207143898185774) (lf 8389369933) (lf 8389369933)) (node (lf 16712130745) (lf 1130534364192292972) (lf 16712130745) (lf 16712130745))) (node (node (lf 319523) (lf 138551552704636) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 123156980039726) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 918839882334961728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3383707) (lf 9002839847275296391180) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3539285) (lf 8707800041680603316260) (lf 1089541)) (node (lf 1062944631225090188) (lf 138546787237955) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465229) (lf 1144000075715428380) (lf 5436465229) (lf 5436465229)) (node (lf 13503516619794991923246) (lf 747682759824424974) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112710479093899) (lf 286736) (lf 9002947965552190685254) (lf 112710479093899)) (node (lf 9002857885867424645268) (lf 136350717116432) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 98967321428020) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827109511223) (lf 118753161936923) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47832447049751) (lf 14228676692) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 138548935098396) (lf 1564827) (lf 1564827)) (node (lf 6376054863) (lf 7822338317239982850094) (lf 6376054863) (lf 6376054863)) (node (lf 1040507) (lf 7969633025762309292040) (lf 1040507) (lf 1040507))) (node (node (lf 99517413499013) (lf 810743593928343587) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 12214452278) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1144026463994495052) (lf 15906676901) (lf 15906676901)) (node (lf 3277079) (lf 7305586271203111387150) (lf 3277079) (lf 3277079)))) (node (node (node (lf 738671712145571973) (lf 3514795) (lf 9076734924254977064998) (lf 738671712145571973)) (node (lf 855780147877691534) (lf 1135030262339436640) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 6715398556030482104350) (lf 14430150867) (lf 14430150867)) (node (lf 1958097) (lf 1130493676355878932) (lf 1958097) (lf 1958097))) (node (node (lf 43433863667727) (lf 112163272884240) (lf 9076861048134287851600) (lf 43433863667727)) (node (lf 135801968418983) (lf 819754091852234768) (lf 135801968418983) (lf 135801968418983)) (node (lf 1117015867454570708) (lf 139649252048974) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 140204310421687) (lf 1044943975603830854) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1286299) (lf 17046986878) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 11544100908) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457315920) (lf 864790089736650804) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544902529086) (lf 1062924286098440200) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 127005875314855) (lf 878301994975412276) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047094343) (lf 116561923440716) (lf 7047094343) (lf 7047094343)) (node (lf 16577847527) (lf 1144052852273938510) (lf 16577847527) (lf 16577847527)) (node (lf 3162407) (lf 8560181040999756775438) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3211631) (lf 9076734934150581715000) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 12885426192) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311307530389) (lf 9298077834343338311710) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727597867123) (lf 1130512369127571492) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5435957263) (lf 10469531676) (lf 5435957263) (lf 5435957263)) (node (lf 1405158271937331252) (lf 105558351282192) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 2056415) (lf 8265006130714777223212) (lf 2056415) (lf 2056415)) (node (lf 66528440295513) (lf 1130534362313244752) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10671546511) (lf 918841536971112478) (lf 10671546511) (lf 10671546511)) (node (lf 8523358271) (lf 105564659515436) (lf 8523358271) (lf 8523358271)) (node (lf 942147) (lf 918834384776822838) (lf 942147) (lf 942147)) (node (lf 2072769) (lf 6789041407241773760524) (lf 2072769) (lf 2072769))) (node (node (lf 128104447402121) (lf 963870386754863158) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302231115) (lf 139652204838996) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 1130493675550572552) (lf 7449976939) (lf 7449976939)) (node (lf 3424565) (lf 936830091722784788) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 7674674287159932289060) (lf 1335429)) (node (lf 7315234859) (lf 1135019269370642508) (lf 7315234859) (lf 7315234859)) (node (lf 1062970472097464460) (lf 6641611578635998052380) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16980484301) (lf 85221546950668) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476787339) (lf 3416479) (lf 1107999865461932100) (lf 11476787339)) (node (lf 134702322573461) (lf 86866653331472) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748167) (lf 1008900885806055468) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664461493) (lf 1130537658029604902) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136283283) (lf 12886237248) (lf 117110136283283) (lf 117110136283283)) (node (lf 1007677) (lf 11275567132) (lf 1007677) (lf 1007677)) (node (lf 15101305037) (lf 819750794927980590) (lf 15101305037) (lf 15101305037)) (node (lf 16712114409) (lf 1130538762238869612) (lf 16712114409) (lf 16712114409))) (node (node (lf 1368227) (lf 878300894926897196) (lf 1368227) (lf 1368227)) (node (lf 1581247) (lf 100067638165556) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 1135012667535769664) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 972854491232108556) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 9076770951952484466724) (lf 4630585349)) (node (lf 1433647) (lf 1008922871206674499) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 9371900838335818137628) (lf 5436465169) (lf 5436465169)) (node (lf 16040943791) (lf 137998239301646) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552835717) (lf 107212852920336) (lf 9002983994349209714758) (lf 112711552835717)) (node (lf 31339772698647) (lf 819749693805658128) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 1144013272673927220) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975162455) (lf 127553751547972) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 100615985488019) (lf 15033172003) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056371) (lf 95668115193886) (lf 2056371) (lf 2056371)) (node (lf 6375989279) (lf 9298113871936450363438) (lf 6375989279) (lf 6375989279)) (node (lf 2056427) (lf 7674593206973476683784) (lf 2056427) (lf 2056427))) (node (node (lf 8412526037914533249156) (lf 918829992434565166) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768159698950) (lf 136351656640566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449944167) (lf 9298122895628379537484) (lf 7449944167) (lf 7449944167)) (node (lf 3473693) (lf 9076536752677232869390) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3228003) (lf 936849882932084792) (lf 4764803079)) (node (lf 1071961176664227982) (lf 1135043458626453624) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 9150395795362336374814) (lf 14430134419) (lf 14430134419)) (node (lf 1908945) (lf 1130512368053829652) (lf 1908945) (lf 1908945))) (node (node (lf 96217938911371) (lf 117658683621392) (lf 9076861052532334362712) (lf 96217938911371)) (node (lf 135801968320663) (lf 954862082686615568) (lf 135801968320663) (lf 135801968320663)) (node (lf 761939) (lf 1135030262674980960) (lf 761939) (lf 761939)) (node (lf 140204310192311) (lf 1130534361642156102) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1286173) (lf 878296495806578716) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 12886278208) (lf 12953559213) (lf 12953559213)) (node (lf 15101305049) (lf 9298023803242437673012) (lf 15101305049) (lf 15101305049)) (node (lf 17114783983) (lf 8560181037701221892104) (lf 17114783983) (lf 17114783983))) (node (node (lf 127005338427527) (lf 918841538447507508) (lf 127005338427527) (lf 127005338427527)) (node (lf 7047012361) (lf 138552156323916) (lf 7047012361) (lf 7047012361)) (node (lf 16577781927) (lf 9372081013107238862932) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 8707800029585975410702) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 9076770962947600744504) (lf 7305658333200028598407)) (node (lf 12282388627) (lf 14362001424) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269854716114) (lf 9150539910550412492830) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727597867061) (lf 1130533259848810532) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10035389073414974177288) (lf 13087522846) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101717107974313) (lf 112155421147152) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728667) (lf 1135001672419491884) (lf 1728667) (lf 1728667)) (node (lf 66528306077753) (lf 1044953871208480856) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14966579343) (lf 1008913529518686238) (lf 14966579343) (lf 14966579343)) (node (lf 4228243487) (lf 117659287601196) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 1116992771199713334) (lf 1925349) (lf 1925349)) (node (lf 1843393) (lf 6789077436038792790028) (lf 1843393) (lf 1843393))) (node (node (lf 128105521160329) (lf 1135014320695902262) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772246155) (lf 139652339056726) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 137997836648456) (lf 16040943787) (lf 16040943787)) (node (lf 3211577) (lf 8707800032884510294036) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 548869) (lf 3522875) (lf 7674584207470803320854) (lf 548869)) (node (lf 1044936279962452104) (lf 1116998268757762112) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928820162573) (lf 139654620758136) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429613) (lf 1044920334828765192) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 92368171745412) (lf 3309943) (lf 972886377069330500) (lf 92368171745412)) (node (lf 31339638579237) (lf 774704900767711248) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269854716052) (lf 9298167906335885885470) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 136905641320661) (lf 91269867536422) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10134659219) (lf 11543273516) (lf 10134659219) (lf 10134659219)) (node (lf 106115288703145) (lf 136347495546896) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321749) (lf 9298167914032467279916) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543862660726840) (lf 1062977065811017832) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15101075613) (lf 1144001175226966046) (lf 15101075613) (lf 15101075613)) (node (lf 12953575583) (lf 98967723868206) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 9298113876334496874550) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 6789149493632830849036) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597575) (lf 3359055) (lf 1044925280483311652) (lf 1597575)) (node (lf 90673421238057828838834188) (lf 116561319460942) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61028197556295) (lf 8264961085922410414108) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127393965) (lf 1130531059214909452) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 42333143965709) (lf 3359103) (lf 1099005860212703300) (lf 42333143965709)) (node (lf 134702859460773) (lf 94569274638352) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415303) (lf 95668786544686) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298276040563618382004) (lf 1130517868027969592) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 810733704834072708) (lf 13690830915) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564861) (lf 105563585773596) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 9297978763947629002798) (lf 14832738461) (lf 14832738461)) (node (lf 136905641107641) (lf 7674476113383164837896) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10773348923200854310916) (lf 107213927071788) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 614467) (lf 117659824472116) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 9298276011418640646208) (lf 7852564549) (lf 7852564549)) (node (lf 3326223) (lf 8560226075896518934540) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 972868784883269670) (lf 4630814725)) (node (lf 7449468943) (lf 1135023667417153620) (lf 7449468943) (lf 7449468943)) (node (lf 6510223377) (lf 9372062967922403770396) (lf 6510223377) (lf 6510223377)) (node (lf 140203773452463) (lf 1044920335231418382) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 918828892453707914) (lf 107213926793232) (lf 8781623070961850581072) (lf 918828892453707914)) (node (lf 65424633159703) (lf 810743593928343568) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288981) (lf 1008911880922333248) (lf 6510288981) (lf 6510288981)) (node (lf 136905775538391) (lf 138004682096708) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 118209782210711) (lf 16644333688) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575925) (lf 10603839518) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 9372080992216517935150) (lf 14967038111) (lf 14967038111)) (node (lf 14020088513050675216444) (lf 8560117987306438590472) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10847144907794593103878) (lf 1008913530592428078) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035945575395639430) (lf 116561118134336) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 1008923970718318670) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 9002839848374808018958) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 8560181064089500958776) (lf 4765048839)) (node (lf 4362444817) (lf 10469212176) (lf 4362444817) (lf 4362444817)) (node (lf 48933972254741) (lf 8264961087021922041886) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 1130512368188047382) (lf 16443662547) (lf 16443662547))) (node (node (lf 95668115988618) (lf 136352529055760) (lf 95668115988618) (lf 95668115988618)) (node (lf 9076653869361651826838) (lf 100060793061392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 9297942734051098345516) (lf 1827037) (lf 1827037)) (node (lf 9150697582724241866934) (lf 972891876976427088) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14832345237) (lf 1116999920441557020) (lf 14832345237) (lf 14832345237)) (node (lf 12684992669) (lf 15033761888) (lf 12684992669) (lf 12684992669)) (node (lf 1843409) (lf 8265105214304626065460) (lf 1843409) (lf 1843409)) (node (lf 17114833089) (lf 8707800026287440527368) (lf 17114833089) (lf 17114833089))) (node (node (lf 8486322021408760414342) (lf 1008913530995081268) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973254153) (lf 16643981390) (lf 5973254153) (lf 5973254153)) (node (lf 16712016103) (lf 9372063005305799114848) (lf 16712016103) (lf 16712016103)) (node (lf 3457325) (lf 9076770939857856561166) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286731) (lf 3440961) (lf 936831191234412566) (lf 286731)) (node (lf 11745468587) (lf 954875284275494988) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 774711505353801756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726093) (lf 1130534357481406472) (lf 15906726093) (lf 15906726093))) (node (node (lf 1138699) (lf 3424633) (lf 1098987168514752580) (lf 1138699)) (node (lf 64324987297813) (lf 1116978477548142608) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 9372080983420424912926) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706483601589) (lf 1130517866820010022) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14161207443) (lf 13087653934) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120780468) (lf 1135023662652096528) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6241820749) (lf 9372080991117006307372) (lf 6241820749) (lf 6241820749)) (node (lf 136905775554745) (lf 1130537662458789992) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15033958558) (lf 100066833752118) (lf 15033958558) (lf 15033958558)) (node (lf 17114325175) (lf 11677581358) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 9371954895824997842998) (lf 1925315) (lf 1925315)) (node (lf 3482023) (lf 7969822179145682452492) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3342675) (lf 9076689887159191650340) (lf 1335443)) (node (lf 130303739076749) (lf 123158389325902) (lf 130303739076749) (lf 130303739076749)) (node (lf 100948774286038799349235726) (lf 9298077833243826683932) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438324271) (lf 1107962482066153484) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 8560226107782356140102) (lf 80999653353768227677749252)) (node (lf 9002857885867424759956) (lf 105564391079952) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 1135002774884286510) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 138001997414468) (lf 2023543) (lf 2023543))) (node (node (lf 954862087519248516) (lf 1597518) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2056381) (lf 117658213859356) (lf 2056381) (lf 2056381)) (node (lf 6510338127) (lf 9150449847353957941294) (lf 6510338127) (lf 6510338127)) (node (lf 136904835801273) (lf 639585918440816648) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 125905692598437) (lf 1135014320024813612) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 139650057355316) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 963882476215320652) (lf 16443580645) (lf 16443580645)) (node (lf 3277077) (lf 9076842996352382992396) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 8707800042780114944038) (lf 10000375941)) (node (lf 131403384971431) (lf 1135024766928781398) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 774706002561171486) (lf 1728595) (lf 1728595)) (node (lf 16040960209) (lf 1130534357884059662) (lf 16040960209) (lf 16040960209))) (node (node (lf 43432789811215) (lf 107214597963792) (lf 9076843033735778336848) (lf 43432789811215)) (node (lf 135802102669479) (lf 95662746484752) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509781) (lf 1008918477992099916) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905775440055) (lf 1130517868967493702) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 963870385950048390) (lf 16912449603) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074925) (lf 136350046027806) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600517712) (lf 9150404814656219037748) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9335178535360133824700) (lf 936823494653018120) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 96218610196615) (lf 1135014320159031342) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047012421) (lf 138551351017536) (lf 7047012421) (lf 7047012421)) (node (lf 16577798375) (lf 1135030259721961550) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 1044913185855406094) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 8560226100085774745656) (lf 13355786375)) (node (lf 167130062749712) (lf 11677319184) (lf 167130062749712) (lf 167130062749712)) (node (lf 102762089264516544363790356) (lf 918821190637289502) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16309182643) (lf 1130504672546062372) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973581) (lf 139648916504592) (lf 1140973581) (lf 1140973581)) (node (lf 66524279136309) (lf 1135007169977434128) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810587) (lf 8264961094718503436332) (lf 1810587) (lf 1810587)) (node (lf 66528440393833) (lf 1062963871671484496) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10551960965571011592206) (lf 878297595452440606) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592311) (lf 95669054717996) (lf 4362592311) (lf 4362592311)) (node (lf 876647) (lf 864791189248278582) (lf 876647) (lf 876647)) (node (lf 2089153) (lf 9076770936559321677832) (lf 2089153) (lf 2089153))) (node (node (lf 128104447402149) (lf 918841538581725238) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047094281) (lf 123159530176596) (lf 7047094281) (lf 7047094281)) (node (lf 16712016041) (lf 1130481580922486792) (lf 16712016041) (lf 16712016041)) (node (lf 3195187) (lf 8560027921910960783380) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 9076734915458884042774) (lf 1106053)) (node (lf 15772016811) (lf 1117004865827602499) (lf 15772016811) (lf 15772016811)) (node (lf 990906280989769868) (lf 8264916049926136627228) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16980484325) (lf 738675560435449868) (lf 16980484325) (lf 16980484325))) (node (node (lf 9597722763) (lf 3219847) (lf 1062963868517138500) (lf 9597722763)) (node (lf 134702591025331) (lf 810734797835190288) (lf 134702591025331) (lf 134702591025331)) (node (lf 103366625961301253300994070) (lf 918828893258481708) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905641205941) (lf 1062940781927301158) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10182981059645083369476) (lf 12214362166) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516157) (lf 1144050653250650128) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 9150395804158429397038) (lf 6241755165) (lf 6241755165)) (node (lf 136905775456473) (lf 1108015258624950299) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 352291) (lf 139649252352126) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 136351119769646) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 9150503900445091135552) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 9076626823570268815372) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3359063) (lf 8781587017975575740452) (lf 872488965)) (node (lf 1062952877763674252) (lf 138551552344142) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412365) (lf 8265096193911231774748) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503584176538449985582) (lf 1130494775464869902) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 112711552835723) (lf 1335312) (lf 9076734941847163109446) (lf 112711552835723)) (node (lf 1499191) (lf 138549740404752) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 954862088324022324) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440148023) (lf 118757658394692) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10256632915856606773254) (lf 14362632278) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056383) (lf 139648446742556) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 9298077843139431333934) (lf 8523604055) (lf 8523604055)) (node (lf 2072827) (lf 9076437670186895654920) (lf 2072827) (lf 2072827))) (node (node (lf 125906229502117) (lf 810743601377476654) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839118407) (lf 116560447045686) (lf 5839118407) (lf 5839118407)) (node (lf 16443547813) (lf 8265096220299510841420) (lf 16443547813) (lf 16443547813)) (node (lf 3293463) (lf 7969669057857863204878) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1105927) (lf 3539297) (lf 8781623047872106397734) (lf 1105927)) (node (lf 1071961176664260774) (lf 1135030264486920288) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 9150368773764572102686) (lf 16309199059) (lf 16309199059)) (node (lf 1941737) (lf 747682760227078164) (lf 1941737) (lf 1941737))) (node (node (lf 81605370723237347941498886) (lf 13086867472) (lf 9003056061838852423768) (lf 81605370723237347941498886)) (node (lf 135801968418967) (lf 864790088797028368) (lf 135801968418967) (lf 135801968418967)) (node (lf 136354476007638) (lf 1008922876038611028) (lf 136354476007638) (lf 136354476007638)) (node (lf 135805995245751) (lf 1130531063107223622) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1302683) (lf 17046683715) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 11678318638) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401323098192) (lf 7822284277342989189172) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14093884496544902398014) (lf 1071931485487398920) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 127004935774343) (lf 864790088998453300) (lf 127004935774343) (lf 127004935774343)) (node (lf 5436399625) (lf 117661435084876) (lf 5436399625) (lf 5436399625)) (node (lf 16040911047) (lf 9298167936022699835476) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 9076689875064563744782) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3244399) (lf 8560262128882793775160) (lf 11208417415)) (node (lf 12282405043) (lf 13690830864) (lf 12282405043) (lf 12282405043)) (node (lf 134705007239381) (lf 1008893184392675358) (lf 134705007239381) (lf 134705007239381)) (node (lf 68727329415253) (lf 1044925283906158628) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1140957193) (lf 13087506460) (lf 1140957193) (lf 1140957193)) (node (lf 1405189058262908980) (lf 954868679756480528) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1826971) (lf 918828887218683948) (lf 1826971) (lf 1826971)) (node (lf 66528440295481) (lf 1130537660848177232) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12819095703) (lf 107212987547678) (lf 12819095703) (lf 12819095703)) (node (lf 4228309039) (lf 112161729380396) (lf 4228309039) (lf 4228309039)) (node (lf 548899) (lf 8265060179407863906358) (lf 548899) (lf 548899)) (node (lf 16980385985) (lf 7674485122781442850828) (lf 16980385985) (lf 16980385985))) (node (node (lf 101716168319113) (lf 1008906383028650038) (lf 101716168319113) (lf 101716168319113)) (node (lf 99740291179273090748661770) (lf 123159664394326) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 1130494775062216712) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 1044916484390289428) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 8707691955289546227748) (lf 1597573)) (node (lf 3020201997) (lf 1144026466477916236) (lf 3020201997) (lf 3020201997)) (node (lf 1062970472298815628) (lf 6715398554930970476572) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16980484269) (lf 891797947766325260) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624270987) (lf 3441021) (lf 1044953867785797700) (lf 13624270987)) (node (lf 103916265447589) (lf 1008893184392282128) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415315) (lf 1135001675372658732) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664330421) (lf 1130538757541249062) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516339626117) (lf 12885450816) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 94568469331996) (lf 516147) (lf 516147)) (node (lf 14832804045) (lf 7822239238048180518958) (lf 14832804045) (lf 14832804045)) (node (lf 16712114393) (lf 1130538762775740532) (lf 16712114393) (lf 16712114393))) (node (node (lf 1400995) (lf 878301994438541356) (lf 1400995) (lf 1400995)) (node (lf 1581245) (lf 105565196386356) (lf 1581245) (lf 1581245)) (node (lf 7047258149) (lf 1144019866924728384) (lf 7047258149) (lf 7047258149)) (node (lf 3195149) (lf 1044912086343778316) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 9076861023945032040484) (lf 1409392645)) (node (lf 4228243495) (lf 1008922877850550356) (lf 4228243495) (lf 4228243495)) (node (lf 53331750412305) (lf 9150593952646429409308) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718439) (lf 891790796242771982) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552966797) (lf 107212987154448) (lf 9076770970644182138950) (lf 112711552966797)) (node (lf 65424767508519) (lf 918828887084204048) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401685) (lf 100066833055798) (lf 5973401685) (lf 5973401685)) (node (lf 69826975162423) (lf 138004279394372) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 118208171532435) (lf 15033720928) (lf 118208171532435) (lf 118208171532435)) (node (lf 1400987) (lf 98966650126366) (lf 1400987) (lf 1400987)) (node (lf 8523603999) (lf 8265105211006091182126) (lf 8523603999) (lf 8523603999)) (node (lf 2072701) (lf 828737102790721544) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113556504708) (lf 918841538044854318) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044231) (lf 138550679928886) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 9150593979034708475980) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 7674593210272011567118) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543626759) (lf 3260771) (lf 972878680487919672) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 1144050655733727352) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 9371756724247253647390) (lf 16309182611) (lf 16309182611)) (node (lf 130857723298000) (lf 1044920335634071572) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 96217938911367) (lf 117660831105040) (lf 9076897081329353392216) (lf 96217938911367)) (node (lf 7010591510958326464662) (lf 1116991671687872528) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761931) (lf 1144037461929738336) (lf 761931) (lf 761931)) (node (lf 135805189939383) (lf 1130537660177088582) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10478020865789331144716) (lf 878297595318222876) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559197) (lf 13691584588) (lf 12953559197) (lf 12953559197)) (node (lf 1843421) (lf 9371810779537410097204) (lf 1843421) (lf 1843421)) (node (lf 17114718431) (lf 8707754990291166740488) (lf 17114718431) (lf 17114718431))) (node (node (lf 127005875298439) (lf 107214463942708) (lf 127005875298439) (lf 127005875298439)) (node (lf 5973352517) (lf 139651667968076) (lf 5973352517) (lf 5973352517)) (node (lf 15503777959) (lf 9150593984532266614870) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 8781587005880947834894) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3178869) (lf 9076861034940148318264) (lf 1122313)) (node (lf 16308953267) (lf 15033171984) (lf 16308953267) (lf 16308953267)) (node (lf 990910679573217428) (lf 8265105202209998159902) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 66528305913909) (lf 1130534359360454692) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1543675923) (lf 1376419) (lf 1543675923) (lf 1543675923)) (node (lf 136901614297269) (lf 954875276826345488) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056395) (lf 9298113870836938735660) (lf 2056395) (lf 2056395)) (node (lf 66528305946681) (lf 1130531064315183192) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 8191210140077751713934) (lf 1116979577060089886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 123156845821996) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 1135007169977630774) (lf 1990885) (lf 1990885)) (node (lf 1144052860462039232) (lf 8707538819708075819020) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 828755251310133384) (lf 1144014371850010678) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1053954476615417994) (lf 136354475212896) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234301610) (lf 1130512367248523272) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277113) (lf 9002947938064399990804) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 7969732112650693017622) (lf 90119)) (node (lf 1400875) (lf 112155421147203) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 139654889193596) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1130531058946473992) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 92368171745412) (lf 3342711) (lf 1044943972181000260) (lf 92368171745412)) (node (lf 31339638464533) (lf 819740897712504848) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 9371954882630858309662) (lf 1761367) (lf 1761367)) (node (lf 136905641320629) (lf 137999849914406) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013707411) (lf 13087637548) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184565) (lf 138546787237904) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510321741) (lf 9371954890327439704108) (lf 6510321741) (lf 6510321741)) (node (lf 13872496542763149099064) (lf 1130533264412213352) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12886196380) (lf 1144021518340046878) (lf 12886196380) (lf 12886196380)) (node (lf 17114341567) (lf 100067235512366) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 8265105215404137693238) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 828739301813977100) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3457359) (lf 7674737337554715590692) (lf 1204363)) (node (lf 95119232770189) (lf 117658683621454) (lf 95119232770189) (lf 95119232770189)) (node (lf 43435743043599) (lf 9297978754052024352796) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298226494919463764140) (lf 1062934733606715404) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42334217707533) (lf 3383707) (lf 1108013059601662020) (lf 42334217707533)) (node (lf 134702322458773) (lf 95668786282512) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 963865989043896366) (lf 119311441649815) (lf 119311441649815)) (node (lf 9150688575524852891828) (lf 1130531062167699512) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 954848892909928580) (lf 13691805772) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548467) (lf 112160655638556) (lf 1548467) (lf 1548467)) (node (lf 16980353181) (lf 9371765740242601426990) (lf 16980353181) (lf 16980353181)) (node (lf 16712016089) (lf 7969624018563054534664) (lf 16712016089) (lf 16712016089))) (node (node (lf 10773348927598900822020) (lf 954857684640227372) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 680003) (lf 123157382692916) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 9372062987713613070400) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 8707800028486463782924) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 7674737338654227218470) (lf 9463472261)) (node (lf 61026049810447) (lf 1144030862041055299) (lf 61026049810447) (lf 61026049810447)) (node (lf 12396644407632502292496) (lf 9372080982320913285148) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1144045712696983726) (lf 1130531059349127182) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918828892453707908) (lf 95668450738192) (lf 9002983999846767853648) (lf 918828892453707908)) (node (lf 93696104730989123407855654) (lf 819750793317302288) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769429) (lf 1116998271979421760) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775538359) (lf 138005084799044) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118209782145159) (lf 16643981379) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 116558836432926) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 7527091336166825705524) (lf 17114587295) (lf 17114587295)) (node (lf 14020088513050138345532) (lf 9002839845076273135624) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10847144912192639614982) (lf 1116988376039227438) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035945575395639430) (lf 117660629778496) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 1117010363385823310) (lf 7986798631) (lf 7986798631)) (node (lf 3490079) (lf 891790796243107854) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3260777) (lf 9002902921859335503928) (lf 9597689991)) (node (lf 167130062766124) (lf 10603446288) (lf 167130062766124) (lf 167130062766124)) (node (lf 64327403610133) (lf 9150404802561591132190) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 1044920335768289302) (lf 16443662515) (lf 16443662515))) (node (node (lf 95668115988614) (lf 138549404860432) (lf 95668115988614) (lf 95668115988614)) (node (lf 9076653868811560468630) (lf 954863182198259728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 7527082324569524437036) (lf 1810643) (lf 1810643)) (node (lf 9372063017957162926262) (lf 1130522267685158992) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14832345229) (lf 1135014318951071772) (lf 14832345229) (lf 14832345229)) (node (lf 16980091053) (lf 16644374648) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 9372062981116543303732) (lf 843877) (lf 843877)) (node (lf 2089209) (lf 9076734907762302648328) (lf 2089209) (lf 2089209))) (node (node (lf 8486322024707295297670) (lf 1116991674574110772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7046995977) (lf 16912449614) (lf 7046995977) (lf 7046995977)) (node (lf 15638257833) (lf 9372081019704308629600) (lf 15638257833) (lf 15638257833)) (node (lf 3178801) (lf 9076861011850404134926) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548875) (lf 3506497) (lf 7674737329858134196246) (lf 548875)) (node (lf 11611234443) (lf 1008918477656555596) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 1008898685977493532) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726061) (lf 1130537656016338952) (lf 15906726061) (lf 15906726061))) (node (node (lf 1006739467) (lf 3449251) (lf 1107994367903711300) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 1134992876326060048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003799) (lf 783720904437121068) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028053) (lf 1130522264866586662) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7748434236364146507923) (lf 12080930868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116994424628740264) (lf 1117015860944044048) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8389369941) (lf 6715425586424339398702) (lf 8389369941) (lf 8389369941)) (node (lf 16712130793) (lf 1130538761970434152) (lf 16712130793) (lf 16712130793))) (node (node (lf 15033958556) (lf 112161461657676) (lf 15033958556) (lf 15033958556)) (node (lf 12819226783) (lf 116559910174766) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 9298276005921082507318) (lf 1990851) (lf 1990851)) (node (lf 3514795) (lf 8560117989505461846028) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3391829) (lf 7969930278730879074340) (lf 1597587)) (node (lf 846771849111306380) (lf 136347495546947) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465358) (lf 9371864809538799108124) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438291503) (lf 1130538755796418572) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 8707800060372300988486) (lf 81000834017446539126980612)) (node (lf 9002839869819446395028) (lf 11274928144) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 1144009974139043886) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827109511283) (lf 114359611818052) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1237015) (lf 14228414548) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 123155772080156) (lf 1564851) (lf 1564851)) (node (lf 8523620447) (lf 9298023799943902789678) (lf 8523620447) (lf 8523620447)) (node (lf 9187586568371679461560) (lf 7305550239107557474312) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 99517145063557) (lf 1144008874291871788) (lf 99517145063557) (lf 99517145063557)) (node (lf 5704884293) (lf 105565330604086) (lf 5704884293) (lf 5704884293)) (node (lf 15638241445) (lf 1117004865827618892) (lf 15638241445) (lf 15638241445)) (node (lf 3326229) (lf 9076861010750892507148) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 8781587019075087368230) (lf 11074117765)) (node (lf 131403384971407) (lf 1117015863829921888) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839167571) (lf 7895981169550786134046) (lf 5839167571) (lf 5839167571)) (node (lf 1958121) (lf 1130537656418992142) (lf 1958121) (lf 1958121))) (node (node (lf 43433863553039) (lf 112161125400592) (lf 8781713142954398154832) (lf 43433863553039)) (node (lf 135802102669463) (lf 1116988373152940048) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043093) (lf 123156577386574) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905775308983) (lf 972886381565771846) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 237595) (lf 16913031292) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 138549069316126) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348696) (lf 9297978767246163886132) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089087) (lf 972852292208853000) (lf 2089087) (lf 2089087))) (node (node (lf 127005338443943) (lf 1144009973803499566) (lf 127005338443943) (lf 127005338443943)) (node (lf 4765294601) (lf 139650862661696) (lf 4765294601) (lf 4765294601)) (node (lf 15638257863) (lf 1144037459110920270) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 7674737325460087685134) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3309933) (lf 8707800052675719594040) (lf 10134610055)) (node (lf 1466419) (lf 12080021520) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 7822338308443889827870) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 90170355908644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361898509) (lf 139651063988240) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524816023607) (lf 1144014369366392848) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827027) (lf 9297978762848117375020) (lf 1827027) (lf 1827027)) (node (lf 66528440393817) (lf 1130533262801600592) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10551960982613777399830) (lf 878300893987373086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 98967589650476) (lf 4362592303) (lf 4362592303)) (node (lf 843843) (lf 8265006136212335362102) (lf 843843) (lf 843843)) (node (lf 2072825) (lf 9076842994153359736840) (lf 2072825) (lf 2072825))) (node (node (lf 101716168335497) (lf 100060793167926) (lf 101716168335497) (lf 101716168335497)) (node (lf 7047159817) (lf 136353669906516) (lf 7047159817) (lf 7047159817)) (node (lf 1117020816129425576) (lf 698139315229851656) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3277107) (lf 7674674278363839266836) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 9076861016248450646038) (lf 1138821)) (node (lf 8633859947400709554314) (lf 1117004870861127756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062963875027697804) (lf 9150359765465805717532) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906676941) (lf 747682759690207244) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476770955) (lf 3375485) (lf 1071971067906097220) (lf 11476770955)) (node (lf 99517816152213) (lf 819741997224149008) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 94569274916908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641074869) (lf 1071947981182058534) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 99516339626131) (lf 13087719478) (lf 99516339626131) (lf 99516339626131)) (node (lf 499763) (lf 1144052852273938448) (lf 499763) (lf 499763)) (node (lf 8389369885) (lf 9297969756748374245422) (lf 8389369885) (lf 8389369885)) (node (lf 136905775456441) (lf 1108015261108060268) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 417827) (lf 783720904101576748) (lf 417827) (lf 417827)) (node (lf 4362592313) (lf 138550143057966) (lf 4362592313) (lf 4362592313)) (node (lf 7315726437) (lf 954868679756595264) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 891789696731480076) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 9002947946860493013028) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 139646433083459) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523155985) (lf 9150539909450900865052) (lf 44535523155985) (lf 44535523155985)) (node (lf 13503584176538181550126) (lf 1130504671069667342) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 95118293049477) (lf 548880) (lf 8560262136579375169606) (lf 95118293049477)) (node (lf 31339772796951) (lf 139649252048912) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798001593970114710) (lf 1008905283852566580) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975260759) (lf 118755510911044) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10256777044238822162438) (lf 14362001475) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466539) (lf 11275583518) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 1116988373153202222) (lf 6376054815) (lf 6376054815)) (node (lf 2089211) (lf 7969669054559328321544) (lf 2089211) (lf 2089211))) (node (node (lf 125906229436549) (lf 878300895061114926) (lf 125906229436549) (lf 125906229436549)) (node (lf 6912925767) (lf 117659958689846) (lf 6912925767) (lf 6912925767)) (node (lf 1099008067021611172) (lf 9298113888429124780108) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3375389) (lf 9076473702282449567758) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 9076861025044543668262) (lf 1006706695)) (node (lf 1071952929991475342) (lf 1144037463741677664) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 9297942726354516951070) (lf 14295916691) (lf 14295916691)) (node (lf 15906709713) (lf 1130504671472320532) (lf 15906709713) (lf 15906709713))) (node (node (lf 81605370723245044590043146) (lf 116553870237712) (lf 9076843038133824847960) (lf 81605370723245044590043146)) (node (lf 105015642742935) (lf 918833285130780688) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354476007636) (lf 1008923975550238806) (lf 136354476007636) (lf 136354476007636)) (node (lf 140204310323415) (lf 1062958374113345606) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1269907) (lf 17047249022) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 12080971828) (lf 8389107741) (lf 8389107741)) (node (lf 15101321433) (lf 8265006135112823734324) (lf 15101321433) (lf 15101321433)) (node (lf 14093884496544365527102) (lf 7674737322161552801800) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 100617059360903) (lf 918833290969448500) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047159879) (lf 123158993305676) (lf 7047159879) (lf 7047159879)) (node (lf 16040911015) (lf 9298276022413756923988) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 7969930266636251168782) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 8781623057767711047736) (lf 13355901063)) (node (lf 12148170899) (lf 638992) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 1116979577060179998) (lf 121510599237781) (lf 121510599237781)) (node (lf 68727329415221) (lf 1130531060825522212) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5435957261) (lf 10940039198) (lf 5435957261) (lf 5435957261)) (node (lf 1405189058732695606) (lf 1116998268757737488) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1728715) (lf 9371864818334892130348) (lf 1728715) (lf 1728715)) (node (lf 66528440164409) (lf 1107999867945271376) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14966579351) (lf 954870333990141982) (lf 14966579351) (lf 14966579351)) (node (lf 4228309023) (lf 11543363628) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 9150503894947532996662) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2040033) (lf 7969633027961332547596) (lf 2040033) (lf 2040033))) (node (node (lf 128105521160357) (lf 1008913531129298998) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772262603) (lf 136353804124246) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 1130504670667014152) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 7969930269934786052116) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 891802890871013412) (lf 1138823)) (node (lf 7315234853) (lf 1144026463994478659) (lf 7315234853) (lf 7315234853)) (node (lf 61028331806791) (lf 9150368772665060474908) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906480301) (lf 936833944040112140) (lf 15906480301) (lf 15906480301))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 1062968266563715140) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 1116979577059786768) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 810743601713020974) (lf 119311441748119) (lf 119311441748119)) (node (lf 134705544077493) (lf 138001057873976) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117108525670533) (lf 13087801408) (lf 117108525670533) (lf 117108525670533)) (node (lf 516123) (lf 95667980976156) (lf 516123) (lf 516123)) (node (lf 16980353237) (lf 7896026214343152943150) (lf 16980353237) (lf 16980353237)) (node (lf 16712114361) (lf 5239505895649074839560) (lf 16712114361) (lf 16712114361))) (node (node (lf 1466531) (lf 918828892922937388) (lf 1466531) (lf 1466531)) (node (lf 1581241) (lf 112162266251316) (lf 1581241) (lf 1581241)) (node (lf 7852630117) (lf 9150539929242110165056) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 7674737324360576057356) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 9002839861568947552294) (lf 2483134469)) (node (lf 3154436111) (lf 1117009266760155220) (lf 3154436111) (lf 3154436111)) (node (lf 6510223437) (lf 9298167905236374257692) (lf 6510223437) (lf 6510223437)) (node (lf 16040911023) (lf 1130512367651176462) (lf 16040911023) (lf 16040911023))) (node (node (lf 774704907278172292) (lf 11275624464) (lf 9076843028238220197958) (lf 774704907278172292)) (node (lf 65424767508503) (lf 94563234840592) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288983) (lf 1008906383364194358) (lf 6510288983) (lf 6510288983)) (node (lf 69826975031351) (lf 129752774836292) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782145171) (lf 15033172035) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056363) (lf 100066161770526) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 9150548926545760272430) (lf 15101321431) (lf 15101321431)) (node (lf 68727329366109) (lf 7305739390291907379208) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1368103) (lf 95662746656814) (lf 1368103) (lf 1368103)) (node (lf 126458200121538) (lf 139650191573046) (lf 126458200121538) (lf 126458200121538)) (node (lf 7047274567) (lf 9372081008709192351820) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 7969741115451901263886) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 1044936275599589432) (lf 2617368583)) (node (lf 4362461229) (lf 1144052854756982908) (lf 4362461229) (lf 4362461229)) (node (lf 8929188018558074372242) (lf 7527091324072197799966) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 1130531059751780372) (lf 1990771) (lf 1990771))) (node (node (lf 783713206178758790) (lf 123156241842192) (lf 9076861061328427384936) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 1135006070465789968) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761883) (lf 1135043456814514296) (lf 761883) (lf 761883)) (node (lf 9372063017957968363734) (lf 1130538759688732742) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10478164998020038606868) (lf 918841536836894748) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058221) (lf 1376334) (lf 12685058221) (lf 12685058221)) (node (lf 15101272273) (lf 9298077846437966217268) (lf 15101272273) (lf 15101272273)) (node (lf 9408965512754617893054) (lf 9076689871766028861448) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6715398561535624495238) (lf 954862087988478004) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047094341) (lf 14227767374) (lf 7047094341) (lf 7047094341)) (node (lf 9076870068535266164902) (lf 9298167937122211463254) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195179) (lf 9076734911060837531662) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1188959098322862084) (lf 3228021) (lf 9003083065844430651448) (lf 1188959098322862084)) (node (lf 16308920467) (lf 16643981328) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406036) (lf 9298122870339612098590) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329300533) (lf 1130537657895387172) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3422724115) (lf 1376323) (lf 3422724115) (lf 3422724115)) (node (lf 106115288719529) (lf 1117004865827602448) (lf 106115288719529) (lf 106115288719529)) (node (lf 1663131) (lf 9371900847131911159852) (lf 1663131) (lf 1663131)) (node (lf 66527500640313) (lf 1062968269717995608) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12953313437) (lf 1116999920575774750) (lf 12953313437) (lf 12953313437)) (node (lf 8523341855) (lf 136350985551916) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 1144014369366589494) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 6789140486433576091660) (lf 3187075) (lf 3187075))) (node (node (lf 1044936279962468516) (lf 918839882200670272) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1679437) (lf 138553498501216) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 936833943771676680) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 9002983966861419020308) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548871) (lf 3375425) (lf 9076536757075279380502) (lf 548871)) (node (lf 3154485291) (lf 112163272900684) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 6715326497336932417564) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429720636300764741676) (lf 1062934733338279944) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11275411590) (lf 3375481) (lf 1062958370958917700) (lf 11275411590)) (node (lf 64325255864357) (lf 85767141687312) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 9298275992726942973982) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576213) (lf 1130512369261789222) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161191059) (lf 11678277678) (lf 14161191059) (lf 14161191059)) (node (lf 136901614280873) (lf 139646433083408) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389402717) (lf 9298276000423524368428) (lf 8389402717) (lf 8389402717)) (node (lf 16712130805) (lf 1071984265065775208) (lf 16712130805) (lf 16712130805))) (node (node (lf 15033680028) (lf 95668787241006) (lf 15033680028) (lf 15033680028)) (node (lf 12819292335) (lf 105564793733166) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 9150593966940080570422) (lf 1892515) (lf 1892515)) (node (lf 3416479) (lf 7305739392490930634764) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3342673) (lf 7969885242734605287460) (lf 1335435)) (node (lf 130303739125925) (lf 117653516173379) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197556239) (lf 9298023790048298139676) (lf 61028197556239) (lf 61028197556239)) (node (lf 1957999) (lf 1130533258238197772) (lf 1957999) (lf 1957999))) (node (node (lf 42333143932933) (lf 3408255) (lf 1108015258624950340) (lf 42333143932933)) (node (lf 6936804533563976614036) (lf 98967321214992) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 1008901985317683246) (lf 135804250415255) (lf 135804250415255)) (node (lf 9298262528114529304756) (lf 1130537659237564472) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087519248530) (lf 639011) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548459) (lf 10469621788) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 7527136368864564609070) (lf 1826911) (lf 1826911)) (node (lf 16712016057) (lf 9076428662987640897544) (lf 16712016057) (lf 16712016057))) (node (node (lf 99517413531813) (lf 963864889196724268) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 136351522422836) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 9372081002112122585152) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 9076734909961325903884) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 9076689888258703278118) (lf 10000343173)) (node (lf 61026049777679) (lf 1117010366271782998) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206733) (lf 1008898686111711262) (lf 15101206733) (lf 15101206733)) (node (lf 16040960233) (lf 1062934733740933134) (lf 16040960233) (lf 16040960233))) (node (node (lf 1171471) (lf 107214061027344) (lf 9076770976141740277840) (lf 1171471)) (node (lf 105015777091751) (lf 864786790262095888) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901717) (lf 1144019869743693888) (lf 8120901717) (lf 8120901717)) (node (lf 140204444672215) (lf 138005219033156) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 819742003734659206) (lf 16644595832) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575901) (lf 117658348077086) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 819754093462863924) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 9076626821371245559816) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88859811120685952352403462) (lf 1116999921649516590) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436399685) (lf 123158187999296) (lf 5436399685) (lf 5436399685)) (node (lf 6912794663) (lf 1144031961552699470) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 936826793187901454) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 9076689898154307928120) (lf 10134560903)) (node (lf 167128854790160) (lf 1376272) (lf 167128854790160) (lf 167128854790160)) (node (lf 64327135043605) (lf 9297978755151535980574) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 1130531059885998102) (lf 16577880275) (lf 16577880275))) (node (node (lf 783713206178758790) (lf 138546787147792) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515577) (lf 1008906378532012048) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 8264952087519248678956) (lf 1810635) (lf 1810635)) (node (lf 9372058511608756486326) (lf 1044949473161969744) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8117414155484147122316) (lf 774708756708950046) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 16912810108) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 9372080995515052818484) (lf 942181) (lf 942181)) (node (lf 17114800321) (lf 8560262102494514708488) (lf 17114800321) (lf 17114800321))) (node (node (lf 101716168335525) (lf 1144013272338382900) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047159889) (lf 17046683726) (lf 7047159889) (lf 7047159889)) (node (lf 16712016101) (lf 9372081032898448162936) (lf 16712016101) (lf 16712016101)) (node (lf 3211569) (lf 7674584206371291693076) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 7969930271034297679894) (lf 548883)) (node (lf 15772000427) (lf 1008918473160097859) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871693) (lf 6715389547731715719196) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639725) (lf 1130538755527983112) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2885804043) (lf 3506553) (lf 972891874627551300) (lf 2885804043)) (node (lf 93091568025198314593337364) (lf 1144000075715018768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 810742502201393196) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028021) (lf 1044926383417786406) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1220629) (lf 12080144436) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780456) (lf 1144037459110920208) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6241820701) (lf 7084360467899201519662) (lf 6241820701) (lf 6241820701)) (node (lf 16712130777) (lf 1071986464089030764) (lf 16712130777) (lf 16712130777))) (node (node (lf 303139) (lf 123158389915744) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 117659421818926) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 9372080996614564446262) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 8707691942095406694412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 8560226089090658467876) (lf 7158066364012550996100)) (node (lf 1062952877763674276) (lf 136352529055822) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1712209) (lf 1134992876326469660) (lf 1712209) (lf 1712209)) (node (lf 69826438094895) (lf 738675560569667598) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 95118293049483) (lf 3539327) (lf 8781587036667273412678) (lf 95118293049483)) (node (lf 9002857884217955877012) (lf 123156577386512) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 864790095776448564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827109511255) (lf 138002668585028) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47830836371475) (lf 14227767363) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564843) (lf 136349911810076) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 9371810776238875213870) (lf 6510338079) (lf 6510338079)) (node (lf 1024123) (lf 7674485120582419595272) (lf 1024123) (lf 1024123))) (node (node (lf 125906229469349) (lf 1144021519279570988) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943859833552900) (lf 112162400469046) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 1135019264605536332) (lf 16443613413) (lf 16443613413)) (node (lf 3162391) (lf 8559955861018387841038) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 9002947947960004640806) (lf 11074183301)) (node (lf 131403384938639) (lf 1117015865977405536) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438002440724053245970) (lf 6641611579735509680158) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040927441) (lf 1130538755930636302) (lf 16040927441) (lf 16040927441))) (node (node (lf 43432789794827) (lf 112155286855696) (lf 9003074071839315427408) (lf 43432789794827)) (node (lf 100617327796375) (lf 1135002771930857488) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687700) (lf 136350717116494) (lf 123159866687700) (lf 123159866687700)) (node (lf 140204310421719) (lf 1130522267014070342) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 253979) (lf 17046683683) (lf 253979) (lf 253979)) (node (lf 8389107765) (lf 139648580960286) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 7527136372163099492404) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902529118) (lf 1044909887320522760) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 100616656707719) (lf 1144021519413788718) (lf 100616656707719) (lf 100616656707719)) (node (lf 5973352519) (lf 13690847308) (lf 5973352519) (lf 5973352519)) (node (lf 15638257831) (lf 1135043453861691470) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 7969885230639977381902) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3162479) (lf 9002947957855609290808) (lf 11208351879)) (node (lf 3691421747) (lf 12214255632) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771155) (lf 9150503881753393463326) (lf 134704738771155) (lf 134704738771155)) (node (lf 2007157) (lf 137999715696676) (lf 2007157) (lf 2007157))) (node (node (lf 1140973577) (lf 10940022812) (lf 1140973577) (lf 1140973577)) (node (lf 66524816023605) (lf 918839882200645648) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827019) (lf 864785691690139692) (lf 1827019) (lf 1827019)) (node (lf 66528440393785) (lf 1071971070926241872) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10551960982613777399822) (lf 878301993499017246) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 100067101294636) (lf 4362592287) (lf 4362592287)) (node (lf 876611) (lf 9298023804341949300790) (lf 876611) (lf 876611)) (node (lf 2072801) (lf 9076861008551869251592) (lf 2072801) (lf 2072801))) (node (node (lf 128105521160359) (lf 107214598160438) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 138552693194836) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1130485978969063432) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 9002839851673342902292) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 7674593222366639472676) (lf 1204357)) (node (lf 1417261) (lf 1135019267223158860) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 9371720694350722990108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 1130504670935449612) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624254603) (lf 3391869) (lf 1098992666072973380) (lf 13624254603)) (node (lf 134702322573477) (lf 918821190502694928) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215052822) (lf 963864889532268588) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461525) (lf 1130534359494672422) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117108525670547) (lf 12885426211) (lf 117108525670547) (lf 117108525670547)) (node (lf 499739) (lf 86871887822876) (lf 499739) (lf 499739)) (node (lf 15101305045) (lf 7084369475098456277038) (lf 15101305045) (lf 15101305045)) (node (lf 136905775325369) (lf 1108015258960576620) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1351843) (lf 878297596391964716) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 139649654702126) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 1116998268757852224) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 936825693676273676) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 9076734923155465437220) (lf 2483101701)) (node (lf 1062952877763625100) (lf 139651063988302) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223439) (lf 9298113862040845713436) (lf 6510223439) (lf 6510223439)) (node (lf 17114718443) (lf 85221681168398) (lf 17114718443) (lf 17114718443))) (node (node (lf 112710479093893) (lf 1597456) (lf 8781623065464292442182) (lf 112710479093893)) (node (lf 65424767508531) (lf 783720896249823248) (lf 65424767508531) (lf 65424767508531)) (node (lf 1777753) (lf 1135006073419169844) (lf 1777753) (lf 1777753)) (node (lf 69826975260727) (lf 138003205521476) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 84023517546408279781031942) (lf 14362894422) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466523) (lf 94568603549726) (lf 1466523) (lf 1466523)) (node (lf 8523604047) (lf 9150539919346505515054) (lf 8523604047) (lf 8523604047)) (node (lf 2056435) (lf 7674584199774221926408) (lf 2056435) (lf 2056435))) (node (node (lf 8412490009117514285188) (lf 819750800632234030) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5839052807) (lf 123157516910646) (lf 5839052807) (lf 5839052807)) (node (lf 1892455) (lf 8265105227498765598796) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 7674584203072756809742) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 891813885987291192) (lf 2617319431)) (node (lf 1071961176664260750) (lf 1135043453861691459) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 810734799580200990) (lf 16309215443) (lf 16309215443)) (node (lf 1941713) (lf 137998641954836) (lf 1941713) (lf 1941713))) (node (node (lf 81605370723245044590043142) (lf 116561319460880) (lf 9003074076237361938520) (lf 81605370723245044590043142)) (node (lf 135802505322663) (lf 98961281417232) (lf 135802505322663) (lf 135802505322663)) (node (lf 778333) (lf 1117015864165466208) (lf 778333) (lf 778333)) (node (lf 140204310323383) (lf 1130533262130511942) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1269899) (lf 774708756574732316) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 12215189558) (lf 12953559221) (lf 12953559221)) (node (lf 1843423) (lf 9150449850652492824628) (lf 1843423) (lf 1843423)) (node (lf 115457101795695841518534718) (lf 7969885227341442498568) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127005875364007) (lf 918833285130903604) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973270537) (lf 136353133035596) (lf 5973270537) (lf 5973270537)) (node (lf 16577781959) (lf 9372062998708729348180) (lf 16577781959) (lf 16577781959)) (node (lf 3260711) (lf 8560226076996030562318) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13356032135) (lf 3342703) (lf 9002983986652628320312) (lf 13356032135)) (node (lf 16308936883) (lf 14227767312) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771093) (lf 1134993975838097438) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727597867093) (lf 1062939682415673380) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5435957257) (lf 10603749406) (lf 5435957257) (lf 5435957257)) (node (lf 106115288719541) (lf 1135012667535654928) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 1008900880974069804) (lf 2056403) (lf 2056403)) (node (lf 66528306077785) (lf 1130538760359821392) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12819095695) (lf 1008895937332641822) (lf 12819095695) (lf 12819095695)) (node (lf 8523341879) (lf 116559775957036) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 1008906378532208694) (lf 1892581) (lf 1892581)) (node (lf 2040001) (lf 8559955859918876213260) (lf 2040001) (lf 2040001))) (node (node (lf 128104447385737) (lf 1116992774085738550) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 138552827412566) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 85221278515208) (lf 16040943819) (lf 16040943819)) (node (lf 3178809) (lf 8560226080294565445652) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 936838887815807012) (lf 1204359)) (node (lf 7315234829) (lf 1144026468625399884) (lf 7315234829) (lf 7315234829)) (node (lf 44535523106831) (lf 9297942725255005323292) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127590573) (lf 1130517865075179532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155085) (lf 3506557) (lf 1071975465952673860) (lf 1155085)) (node (lf 134702591025317) (lf 1134993975837704208) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653084887) (lf 819750800967778350) (lf 135804653084887) (lf 135804653084887)) (node (lf 9298276040563618513108) (lf 1130512370469748792) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117110136348821) (lf 13690830883) (lf 117110136348821) (lf 117110136348821)) (node (lf 1007679) (lf 98966515908636) (lf 1007679) (lf 1007679)) (node (lf 14832803997) (lf 8264961095818015064110) (lf 14832803997) (lf 14832803997)) (node (lf 136905641238745) (lf 6789032397843495747592) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1351717) (lf 918841537910636588) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 12080234548) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 9298113881832055013440) (lf 7315693637) (lf 7315693637)) (node (lf 3162383) (lf 8560181039900245147660) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 891803990382641190) (lf 4630618117)) (node (lf 7449468967) (lf 1117009263874179139) (lf 7449468967) (lf 7449468967)) (node (lf 5436448785) (lf 9371954881531346681884) (lf 5436448785) (lf 5436448785)) (node (lf 17114718383) (lf 936833944174329870) (lf 17114718383) (lf 17114718383))) (node (node (lf 918820095354028164) (lf 13087604752) (lf 9076861042636729712710) (lf 918820095354028164)) (node (lf 65424633258023) (lf 1116987273641295888) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526963769431) (lf 1116992774421282870) (lf 66526963769431) (lf 66526963769431)) (node (lf 113039213253971786519593014) (lf 138004547862596) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 100615985488007) (lf 15033983072) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056347) (lf 105563719991326) (lf 2056347) (lf 2056347)) (node (lf 15101321375) (lf 9371909855430677545006) (lf 15101321375) (lf 15101321375)) (node (lf 14020088513050675347548) (lf 7674674271766769500168) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10846928735012479320070) (lf 107214061289518) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117661100425350) (lf 112163071557696) (lf 117661100425350) (lf 117661100425350)) (node (lf 7047274535) (lf 1117009263874179150) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 7674674275065304383502) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617434119) (lf 3342691) (lf 7674737348549831868472) (lf 2617434119)) (node (lf 3154485265) (lf 1144052852273938499) (lf 3154485265) (lf 3154485265)) (node (lf 1744981) (lf 819741998834958366) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 1130537656821645332) (lf 7986913395) (lf 7986913395))) (node (node (lf 86871016292486) (lf 123158389325840) (lf 9076870070726705397868) (lf 86871016292486)) (node (lf 9076653869361651925142) (lf 864791188308672528) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778323) (lf 1144050656069271672) (lf 778323) (lf 778323)) (node (lf 9372063017957968363702) (lf 972891874627551259) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10478164998020038606860) (lf 107212853329948) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058205) (lf 14228455508) (lf 12685058205) (lf 12685058205)) (node (lf 15101272273) (lf 1116991671688085556) (lf 15101272273) (lf 15101272273)) (node (lf 17114833145) (lf 7969930263337716285448) (lf 17114833145) (lf 17114833145))) (node (node (lf 8486322024707362447522) (lf 963869287243235380) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5436383241) (lf 14362001486) (lf 5436383241) (lf 5436383241)) (node (lf 1908841) (lf 9371954913417183887446) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 8781623034677966864398) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92368171745412) (lf 3252619) (lf 9076897063737167347768) (lf 92368171745412)) (node (lf 8929043885775664726162) (lf 16912449552) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098997070630109332) (lf 9371909846634584522782) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 68727329169461) (lf 1130538757407031332) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570207763) (lf 1597608) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184567) (lf 1135019264605519888) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956932425629850) (lf 9298122878036193493036) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466164312) (lf 1130534362850115672) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15100797085) (lf 1134993975838007326) (lf 15100797085) (lf 15100797085)) (node (lf 12953575607) (lf 138550008840236) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 8265096208204882935862) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 7674584201973245181964) (lf 3195139) (lf 3195139))) (node (node (lf 1044928033423917192) (lf 105558351306816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162629) (lf 139653010145376) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478797) (lf 1130517864806744072) (lf 68726792478797) (lf 68726792478797)) (node (lf 3391803) (lf 9076861015148939018260) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p33037 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40cc2f89030a407064490152378cc21b72909c5ab2426407a91ad0350512119c08952338b561984352869f0dc609cc1b082a6a4630ae49035211808e020289cc1992271120e8dc865f0d8248443ed447f88fe1394241522f8d9a12c2916c4f509de12aa915c04700fd48a6202821f16e5489e022807ea44b070c13491b5a36a1f42911c04501011ebe44887aea4430ae40e2521f885218c28dcc191237148762f88606a43717348b7521982e2037a90bc5850b0e00ba90ac23901c1484e233903485af058402580be85a30b4416b834085e30a041785211900a2212907c89310ae15d20f1c19903c548360c88057237317148dc520b8cc21d2434f520984260d02903c1910b8e07128c5c5cf2315481601c901ea40708f40e152018c9a40ca8ffc23901cd47f60b0804b234147ce8f987da89431584269449d8942127427f51fb847e070a259c289022512c625884ed096547e603b915aa3ef114425751f5809605848e151f3900a219c2f04799908a1e62171c5d700d60f0a170c2e1065a0b8a8f8c5ab0e3e17b28f7c04523a147b634f82770d451f560c891ec8f431f5443f87a0a3db16fc02f81c4a3d70e9c1de51e9832203ec15c81c523cf04d43eb88750f6147960fc8086a3c701c41e042b1835a0484156c2b1064a0ab289cc0772271478625183bc8d53040c09146a38d5215ec35147e3913a21e43f151df8cf219ec6cf51dd812602f28ecc6610d41475e1c382da8dfb1bf48ec91d72181476e0818148a3b31bf483551d78df643220d1c18f007a08840d146fd8dfa431437c90688dfb1bf437b906ea3ab047c15551d3812603728e8c09301811b9639a87330ef51b8637085830dc9473e0cc81e58bb207928e6c3812295472e45788038642204440147f5911a1fd28e4c6b30d5e2ef28e3c5d10eb21b7a8e2c22f046e083405f51c3812602fa8e0c15702a202fa8dfc4530cd946f604980dea377066c106802ea3730aec0e250db8042164283cd0db0df21bdc83c50dba0fe1bf486d51b784e60d0256ec1990baa164256cd1b715ba19dc56c51b78cf219ec58547e990fe1fa28dac8910fc9461e00f9186a3670fac1e88dfa9d4f082c1284e5f9d4e0a1472f51b188d2226c417c88d105d46be2c887370cce13fa44bc515235e1e1e44b8787109215328d7c5150e7d222e44d87010f131e2444551ad831e068a3a0c72f0e8146ae0338080a35307f410181cb0101469e53c8a6f026229928d1c737234546963ce87cca347198c27f47f785e61f4444887f68133082c04c80dca343040c09240c587e2141420440c381860054062519f8a36104a8cec14f06f203440b7519b8d2e1a1c2c851998e621abc3a7519786a618143a25195909e214440647818a06130c2a4412b8e661474346874a824f05342a6846502b9022609380170255021e0448013010d1dfe00887810efd464e2fb83fa878b01d41e251918a9e1d548c7c8a3108d0f161d384a90bae0f128c6c38f0eb9462e0cc82c903de078a8c4c59b034545be1d3916ea30f009406f518584f60d028c1c51b082d460613982dca2ff45fc834906b0de241c28bfd17f21821bd4865517f8dfa1bcc863517d8f961fe28bdc56103151d7639a875c8ff721d43fd5173874e45ca8bcc45109fd45de105822c90df22444374e499c96392427f4815908a20528bac171028e009406e47cb91261f2a8b9c4a5077d45c62e69168a2df12941e1516d820a0d02455c04f054a04a23d6c17111551e163c287ac813b055c04e51318136037a3dfd1310f7d45ae1d383bea2d30e9c1e051678ba645962ed8252a2b70e9c8ad46a7852e16cc33286a6a2c706a4017514fa29e1efa8b0c62704ad457e215878b0f851e463c887be8e7f1cbc39f48ab81be00940a34825915620928aec73503ca17542ec875ca2b7176c1e051598bb2078a8abc19903c945560848146a2a7040c0a3515182b206328a7c8a5108d453608e8117005d452e1058256a293146c23d5147874e0f128a2c3a70bb60f128a1c1990bb607928a0c20b0c3608ca89fc45109011e7643f879c9047229441147ab90ea1eaa435c87f10d544f6330869ea277146420948139126204a89cc5db03c544de4238833914a20ca89ac7b710911e2e3c588248fc322643f047918f22211c2a75133a1e62122898c8a5112920e64288838a25f1e2441b512d969e44ae5e6817d166544a62908418a24f0d64888512582a6055c06f51238cf20d3c3a147f18fe2223444d51218416094a88fc20b0c4206ac117511d8f1a227a88dc09f0bfa444288cc5d10dbd445e4518894a21b0d34886511585ca0cd412d5113833606741a05111841608ca887c73306ca188c3a548558e5e2152886c72f0a2a19e43a1510ba1ee0e5a884c8090f6f22643db5107834e0d7411647ef901222643f7510587520eac27f5103881a13fa880c10f0cde11f287fc075078143f613990fb84160d741a050f9829a14540ae50f7a1e6202242ac5150e85203e3e480e591221f42071c0e3003a03923c7c78f101d1df63be88550ae922ae43c88aaa1eb114423e50f39132225a878c80721df22943df50ed915a1f1642887c49147229445150eb813e08ca874c35d045d439e45188a5100d1eee295852f18e91e363c687baa1cb14ac2a750e3829a14241a3815c8aa7053c297836f02d915462a984d70aa1) (ReplayFast.packedGroup 6 0x215a3e3c8110f8d1ef640887bc8f4f20443d347ff90a21ffa410c851109d201642888208f0720143c147a3900a1e8a3f5c8450fd5205e42288168f6721143d9481f90f2207a3d2c8790f491fb644c87ec8fbf22643ef481d91322072400c8a510011fce45287f28fbb21d43ee483d90ea22021f9c87f07e509c644982708413224c104479b91261e6a2bac85f0ae920ee42e85749057216c2ba482990b215d2270c84309c1206e41f84e0900320ec27047ff908213823f6c83d09c1113e415844e8fd720a422743f390360fca190c80106411f7e3ff832084e31fac13847dd8fda09c2104c7dd04111e0e3ef820880231e0c00850178ba647aa801c063240d3f9e1d391e29f6f1cdc8df41a38b42068a442c3a92325219e29c919c90ab01d48b947db80ea45ba086c155021919b639b866c842b066c10a41e1833207820efc19903bd0fee1d483fa82cf05440b341bb832e06ea0dcc197037106de0cb81b683bb06640ee45fb8e7217ea13fc19d04fd11761d5845c82f7054c0bd474b8e661d2a3eac35510a91f460398fb68f6301cc8c543bf80ee450a171c521221d08de19a832f05b900060009024826f11442554001874e1f4409b806700020efc252901e846308c41938236826f1f4409b806922b6409209bd003202e40643e8902500d604dc16190370bae45a209bd025026e40b417187d100d600042df87d50fb62014433888522d200042eb90370de21b042b385e0826f1f4402f902500d600048c8903705861f543eb88750f62486c7f380fb026e05a41ce917aa4371f4403583a7090a0efa80cc0012032407e81683e1203d0b8e1d382e30fa1406680190250fa24644170901720320ae400085df03fa2d5a171c48509160b8c81b520b80d645a2902c1610246009405e520180d647ee2e99168a3d301ac8ad51e18d361dea8c8c3a709460b8a8acc169031543f61c390fc85b3040c16c50ff900a1f6a16cc2d9029540d61308b92a067005407048778ba221da818c14b002e01fa817c5412319409600090250796407a7dbc19905b24562250c72909413dfe2eb91e09e6f11a4424882d913220b2448d1a309fe042c22e41c583220712446c1910b7e488243bc7590db90796039819905b2079242bc5af241520de0b08122903306448fd47d19e6e00041f2901e8e3f12442708837111a20fa38ac5bf240512ce038914687831dbc5b343bd80ee4512000d02f096617341d3800107823cda000d02f096617341d383bd00021c541619037103240b41f1901e8b8b1f6c2ba880510bd11c603a921a878711c427f43bda1fe400a000c7150322015c00090370b8a07143e888910f2612cc902871f00e23edc0dfc0ef00f9000681784b30b9a1c5402b8191077a400c38f80711f6e08f40df87d10fae224443a87930f6200021dec3a700ea12a41e140018e2a015c81784b30b9a0e9c38f80711f6e03bc03e8001026a12141de4819a05e12cc2e683a723c11c5681784b30b9a0e9c38a90168e5718c42ba88711126215a390c05f23d10f0603583c08907015c2e286ef09051c7e2599171205d1c5603b83c08e2714b48c845a389862fb2259d02f204a12cc02985a30dd23dfc79b806700d2019480190171f6e06442e3871320321cac38a8721205a40dc81a84890586197c360888110ea1f5c11e81c68e271c4c43b902c8e2712cc7bf8f3700d2405c0339003057240942e385a30dd2014c81787130e3e40dc81a848f0cbe1b0444088750fae48c22d1cf7f1e6e168c8f2902e8b4740942598f7f1e6e01a480b85c700ca3edc033900300a60e84817901924621f6c40288190b4617242e59033206e10a424783b890ef490c81245a38b46407a2f7c3930309168e2598f7f1e6e01a480b80672006406481285c700ca3edc02983a1047a48c43ed8805103221dc2f785a3206e123c1dc84292066193481745efa05e17b42d490310bde48022d1d02f0bd2168a2f7c4290be218c22d1c4b31efe3cdc029902500ce400c034901724621f6c40288770fa6224c42b80651f6e08f42e381910042008c1d0902f0bde197433090350b4615d43268653247117be2c885ef243e48027bfd23b20491fde14486ef0fed21a64498868896740947bf84b30e4a40ba3fbc2bb0fee46e2259d025246612ca3cfc8910f3d21ce43f8872a46740bc8f2923ca44b087c2cf84052439479e02c80fb23cd484e8da8266a3cf0b0c24791e7240d3dfe921902c8fcb064491244b3896640923d4c6310fb6201443b44b3a47e48ec79b90170b8e018c0c884b31f6e08f40e187d111221f947bf44b3a4763cdc2598081002a4862259d23f24763cdc80b901900c640bc80192310fa6224c3d492331fce16ac81a901f242601042595233a47e405c0319019200648ec79b85c7246640dc24791e91fcf48447f34f7fa46a03ac7bf5235a05e194c1339031043e3dfe9118f7ea467407c91d8f37242240bc2e5923f202e018c80c900324621f4c44987a90b8e3f9c8f4804101f6121492292332469491680180fb2032117c0898281051240d433086a10ec21b7291fd243247e40b2921c3c9203d49063268256a47f40bc2e7901924763cdc0f885ed23e2407c2d490352062021402380451fce0ab47bf9213051210145d0923f17391ff645287fd064148fe28d841aa47b3cdc91dc3cd203d12ce07d84b2a473)) (q (ReplayFast.packedGroup 6 0x2016402889e90b30fec27f484f825a1aac16f4819839209423f0c07522d51ebe3d287c28f57169c90d479f94ea29ac0688a648f2f16b402481b68f2b00241438f18837f01540df4793820a09fa31ac06f200d18ce03781fe8b4b01c48fd441b80de1eaa002d0a7000a106c7b783df07ca434432790dc8ad701340db456783d606e2231c66504fd0e560f090fd03c50b1e02785b3054a06e214ec59b24350a0e04b8884826b1fa413340d38b1215e43524005800a437420d8f6f07ca429a045c06d2431001620d8f6f000a118c85f4005a2fa001203ec21b04cd00e60f59196806b170c40c400b82c24772002d0df08363dbc7f28055048603bc002907b006a03943cf800b20aa173c0f7803901a6022c0468fad10b242fc03b913903c20b1c12b820b00fa058402580bc80fb3f94002907b08363dbc86f803501ca002c82a81ef00aa216485f91390566173c03b87b1202a1ebc7ff80fb026a12148a34039885242fc03b9170806b001483d803508363dbc07780550f2601f201ac41b1ede00c401b803520763ffc0fa85ad053a06e2002c41b1ede001401c90a68017170c4274009850e1692002d0df1e2e3c4c121841b1ede03bc900805523e21e543c9886f0f2e1fa48f4879f000a034c0058009011e1f2c13382690ad60d141ca853b0ea6229c45687e10fbe1f14111828302da069415a856704e115ae319856b0c69480620d8f6f01de437c1218055006602348f887930f3e47a406951f1883601f47b751e988363dbc077805521be10a485f917100ee01f482a87930b86039442751e580ea45c28bec5cd1fcd16962d281a4a1c30fd42fd50d984e60b7a78cd17d05e532ce03991969573176c0f0485988363dbc231c3cd214d106e231841b217e159603592228837106c83d856523ca43722b2c3cb214d118e043841b20f607b482a8463202a017c0fc90dd0b7e07cc81d8fad007a086c0c787c901ca480c7f28065038608e4238d0330101118e7d68087083641ec0f981f903da40ec86e90550b3616fc90d87c901ca1c547f28463242a215485f441b88c6106c65990d1010e159480a8471217e0f1c8534565825a32cc86885651f5a03d420d82e703ee07c481d823120aa0b8410d82b91571159602291ab202a429c20d8045010e07dc81d80430b4e409482a8565240e1f4c3e591ad0082069410b8fff0502216278ac2b916ad32ce32c841ba1ba429c659841b23d2415220dd0dd214e106c0358cb28837437485392111ffe106c659c3cb217d1e8602e87a08837118c2b28855083640623e7c065010115962b290dd0b7216f43e745658cb243442b290550b8e170c3e7d0bf2402437a2b2c4630b6e15941738f191e2a01a40f890d9214e48ac8f8903b00863ffc15690e100820a1423387cf19660f1c40a90bf075e451421e84cb1969486e01e821b235901060208285034948560318067010200540188049008a40ec7d6821b235a45ee8bd87c8a40f017c15c81c48f43023407587a0a40b16cc0dc51e384e60e1c16f51db8aee45a28d3c577036d46761ae9110a1b307dc0248069232d118e86c8463233a42fa231c46300ce436485383e122e24372231d1a7217e01ac23192231f5946fe2198a74a34f43648cec3c9214d4626032922288c7436423191891fc946660248080a313429c03283e10792462486e51978b9e16b481bc1e303c206e487e81b688c703ac04f90d908c640dc258806b0102012481d8231043629a281bc087202a29e48d38489098242fc53e806b228a0c041704463a1b2118c80a9019206e42fa231d0d90962150c03584af0102114402390a71ffe118c53b5193865e08ca8c5c06b22e101fe024807ea31345c485f441b890a1c8480a4415882a139c20d517b81ca48540e151758c3a196a803c24f0baa455a3d5c24f0f5540168028489200d45be1c482de88eb116c334810c878711d41e1501d8a9a1fb4424486584e60a9a06bc6c1107a219206ac2130b21001606b800501a917e62fc80950429400680e9000a2bb0e2c1a0514380ce476a891c5d3228d223602f888ca22b20043da510f89722d8281cc51708f540de2448a78a05b12fc53c502b8cc21c1c43b48758a321042413c1190219111622280d28f4721d400047a1847a1e82222c4450f46209a803c48f207140168028487200d40a613a810ca04b07c403480828e13172c3849236a047146c80fc47b09ea104a80ec489091640aa80cc06b22d5217e035885e914b2ab421b8aae913315140bd489387ee0272448c387222921e619a82e490eb21e443a471580ba1c52440c5bf038521fe2b0872509a521e61e883c7204521d681483dd20391e8606987a103851eae2ea81e080231eac00847a98be21ea242fc5cd228d049e284812690bb4414448485b80ca45a242cc04b2409215e03691748f5b01b43d648518332457216cc07305b1120e15d84828fef015c3fb484f80ae480a422c0632461063e0c7918890871cbc8cb48418a664662062c433018905760a6815c82df053c0b747478e5e1d1a0d0c18f034106960c781a482bf05340af415b829a056a1d7c39f075d05b60a7816c82d7053c0b541c78322071a0e1c191038507060c881c08ea31cc43a847578e621d5a3a9c7310ea51d3e398874e907f1cbc89147438e5e1d0a1dcc3a107711d1639787448eab1cc43aa48118e0e) (ReplayFast.packedGroup 6 0x449412b45ef8a0e0cde297927c837f0ca419d8233007e06fc19b8e950f32384c2d0803102a2054c8d687cd0fd24aa470882430bde09923ccc4eb09fa1064194833b046606fc19b8e9502ae054c3cc81a30f9a21ac3f492250fb6037471b47db848603ac133479982ae054c736840519c2090c06e8e2e866f3a5471484fd09d6106476081c3880a2dca0dfc329067608cc27e84eb083206fc76092291c5106fe27584fd083200fc024803106520cec11981c3066e37a40df8e1503c2173c3cc433782ae054c10f8337080a33843ed80e71c611f6e67084f3066207842ec875d19ea18bc6794337843e37dc0798aa28387013c0248031035a255c10f88151bee03cc19b8e83047e170c02b8267236a070a19bc1e703d63ae4198833707b20fb47548eb3077e45142ed87db10db128c16f4815843e0544202859f244a33846088ce510da08fc40a83af0222394c6f681eb07ca396a4abc049006237a40df8e1503d61e669558e20837f055c0a9823f0b86015c0e187d90f32039c0df8e10807f0ca419d823309fa05542758157007e26540cb819f118200bc20c83a712ae267410f92b31c32386c4cb8e2103ee0f346f4499d874e13ac27e8419067605441988e251e1e3af476a899d04a63a4c11f89bb0152256a4cec1e9257d255e194833b046626540ab8155032e00bc27584fd083205444ce8959255a0ca419d823309d613f40ab8155132a10640cb802f033e00fc19892b304a6255a4cac03f06520cec11981550662055c95c8e95133a26541298199005e4ad44b392b72562196471052b782a24ada95ace9502a22564956d2b51c49265674a815702a626544ab8f0f048603747234957932a055c0a980e702aa055c718819912ae00ba74ace95255a389295cc4fd09d6106274ac21b043e39da718ce31048608f474a4e3189fa13cc27584f91c62392611f8e48a553055c0a980e6a3ff3a0c11e8e36918305540ab91fe807f00fc27e815509d6055c460821d043e384c0cb802f08320e9c70d865112ce3874503841f255147fe0db81970afa00ba460c329067608cc95c803f09d613f420c9125118126861b78396933b05540ab899d133e00ba4b3c96708060ffc70c49679c3a101475648c186760554198815702a609444ca8957005e26844b388c11339255e0a989a3133e25a4460c0d11c6e1014708403f82aa055c01f802f06520cec11981971cee389410d815112ae13f42758419133a028c460403f86520cec11992b91d2638940ab8153074e3af476a803f0b8e018c95e8e770436169c8d691ff0f914af61d38ed51d7a15f40db92bd1e0607dc95fc3cd1c0d47fe072920323fd4af61d38ed507963af28ffc1c323fe391a95cc4fd02aa13ac0ab8199005e15f420c92bd1c4a3af495c8e77036e07a40f58e0707ca3c0a95cc15104364ae295ec4eb09fa10641d392b3043a267c95e8e191c364afc1e58e20a57f13ac27e8419043a267c327d2bd1c320ffc3278e1ca57b101420186511d594aee3278eb8a56715f40a892b3043e4ae64cf92b792b24ad605188c2a567386470981b703d207ac6f483e51c414ac695989979c523894194833b0466055419881571c2a094c11f8995043a384c0cb92b0932b05540ab8997132a00ba959c15502ae0664958c02f074e3864957c3cb1c354ab610e8e12a557386402483e51bd14aa68928e10a54f02a40af460b8c1618542c852a58a0e442c3a252a38a861b340a184ae90171fd440552a18e7217dc27f529f83360664128529d82760504017529b8a5a1cc40a685090fd94a6625884b508a2135294bc2a504b14a5610882568c13184c3048590a5271a2434c8590a52314b4442918f0a994a3e2c185770d494a362849278910b0ddc442528b8a1249e489a854ca51310ec29592878a1249e4942d1350a9d4a0e065843b02de453c2a847a78f4e214a940c0b702cd49fe27a84ef095d49f60b7927ba29e153293cc3510142057a93bd0911ec20f348555275878e0f7c79e527383920952938c1cf05c10a0e14184fea4df01c425a42598b6606ea12ac259065e0952421c50522fa210a936c619082149ae0e482e0a4d30724933c23704a5077e2ec81dea4cb141c41f526388b20432930c26d0681497e1e2914505b949761be853b0ea947a608791e8a3971cc4358826f23961d4a22ec66708b9496e3348792a2c3031c8b0525991463c4a92bc503098a152292ac5b30b621d2a442c52d11091d1e30285110e8d494e2888842a4a317ac101440b87e2102a927c1d523ad493630b860d0b21492e1b892218a664882924c3710ea5491e1a7867f0e854916105838f04ad490e13982aaa47f13bc20b523d839e0b6a91dc53b1e2548e623e84f5082d48d64028406a46706f4162428f869e0a3c3a1523191461d52418c7bd106148863578752a43f08b490cc5b1037148561aa85150bfa1d12900c1a7055147c622884aca3d319bc155519780de00ba8bec89f1042152286fc4bf0aa143761be875321a343b40b750bf8a6e0fc482a47f18c5e1d52147c7f1051d429e453907ba1e620fa82ac755104a10b281dc335045d405628686770e85401e29b8f129fff19dc3ea4fe5a22e1d0a7d6c7010f1222a27b7c82f08d13c661c0825688df11bc27f4f178d7a1d4a789c377110b1ac43a947b98812207c3dc4839907222b2437c5d72415))) (q (q (ReplayFast.packedGroup 6 0xd02900c0c902dd47fe34e85b4a3d315ec2bb86e2a34b147c0b351978682444c1078590a2df06cc1185165823e3b9a8adc025029545161308ca68ccf199c2c8512580ca2262878c0cb0a7205ba148c291068143762a283910eb9436e08f8166a0f3190c2c84fb3807208c2205c0a5086a102a7bfc20f21c13c5e0b084189e1f0dac8854f078f1e0e5a781c53502dd3bf6877836f02dd3be61b180bb04653bd61c483409ddf069c70382a69dd704c429a816c9dcf0d740d38e07055d3b8627a84109dab0d7408f80bb02cd3b460d782029d9b145493c4ec98b221b140eb82dc9d8306bc2c846cb866a08d2362c6c50d96164275ec161054d3ae6139916e9d67069c1014ea186ba06cc74ac20b045d3a4e31c863d0b211c4e39887129d1f0d249524e898a564a0a659c1eb196526ee34a89ba9d0714ec86e4e7786ba4802739c05d24051fae1d287ea889f0e9422747dd832a1f72138c19504e11e0e0c987828413064c10443f387460fca72dc3511cb538fe29d8e3e9c5f0ddc7174de986aa37a2736c50d248d1d1e1a987468acf16b42b34e65874e3dfa378d0790dd61bcc37890768f2f07dc3cb4e5b8a264a9a729c1cf00ca07fa723c11d02cd26ee139811f1375390e29d889521de228c0b7824324b938fe1be87529c6f0d5428a87b721e605748f487d49c6307248eb4e2f8a663c5a714c50f24f1389629d90ef114605b415e87529927144c6494e218a5a153270ece150b221cdc13b90fa9c37082c39a838f0c7e43ec70cc2751c0538560e6863d2241125629784bf026212542a984d924f50c8e29485090a9900ee1978323045d0046046803b0021384e2a68e11a31e1d4a40cc3871031381e19a8325034e08ba701c25304ae024c8cb4dfd86ba0c1c0d3903b240137b61a490149bd314540af4cf5890e3eca679c06f239d33962a3818a9927028c0af4c0b854e04548dd489987222262440c05711012b2665482611989218e0aa815710c52ae625186e0956f2adc7668ec907b63aa255bcab71d660f3c7564ab787920f1c770413581e204d24cac0430b4e46b24b3c61d017d255e01190da8083169c02048c194da04445314863832e01340174815a2661d123ccc04d0b6208ac0db477f8a7605ba32ac51506aa1d12327d0f1072d192e03b8ab8866314543a2432982a2054c0c2429d8f7a22843a241bf847e484c01a40118022044a09ac41f159501f62e3872080ab05440a981870ef20612019c957006500fe21489be80672054019803f12ce01f40f681e9026a2654019803f12ce01f40f681e9026a0ca419d822d09fa13ac209915b037e01541ee864a80ab13f4019803f09d6104c4b3807d06520cec0f4822d03da04d48ad80f500aa2af20dfced11ce63c1c75c841d0436100467941359c3a3ab47778ee71d4200043d585b90b321f2c1f083cb10c63b8476485e123221bcc77a407d92ce13f42758033007e0664209833b02aa0ca40a881570caa01f470e8ee7037e0e9c55c802f047201241168001053a302c64987cd014604d20dfc96700fa3b9c75683cb1d9101f6019803f06760cc40ab815300fa01240df877e80fb00cc01f89670caa13f4275841306760ca411688c1157208e44ca80f50c9e3ae4736807d0f320a724cace2107ba3862460c4fd09d6104c64a805580aa193c754841d1d81195610b88c1132a1952460c0491181265632583dd1c42086c7394967806600fc19d833102ae054c0f885cf0eff078406f82568cab387410d80008c97195470c403fa24a192c01f877f1c62191c4b383dd23fd259e721823d1d1d1dfe325896701ea0cc419d82510efd259e198833b04a2192c70a8e1101e208f43bfc4fd09d6104c56484311595195610d8e6c8c97387432580eb224a38fa325d1251d123874019833b02aa0ca4198815704a238fc11e88c7118a00bc024822d0002086c55b40e7850e323a02ac6551c3500ce02a89670066039c3254655883a38a2325ce031dce0f4c76840e78ca600fa02ad17100a901f603e8e6c80ab00cc4b38e031dce0f7c75c403392ce192c32a8e211e0e380c4ca803322b63a3c02b80350fa61f2c8b481bf009e3ae43d58e728067259c32a8e03132a192c0738e211c863c1c72d8eb90066456c7474033873e023402a8033032200d41f187d31df21dfc42a80fb1cc926564b386551da2259c32a89951c05195632a803e99c305440a981869823469405649bb85f60aaa325c64b007d265e027929692cf255c4b38dfd07ba37da4b3c3e507d63ab2073c33b0662055c0a980e722ca3f9a4abc657007d2056324803e8fb717cc56e41c38ac6061a0dfc15502ae485a01fc1bf1d7a00fc0e1464f81ea100455d41c39daa070c1e489571df9070e76a83c71dd500fe8fd81bf007e070c70380491cee3a5475e8e251e1e1eac3e687e90fb6449472341c3837e3af41f28f0322e20f3476a41bf807e0ca419d8233037e20544cb84eb09fa1064327821f0386087c759896723f63aa41ea92ba933b023407580ac932f0ca419d8233007e06fc40a864f09fa13ac20c899712af05440a98956932f087c4b349578abe061a327c4fd09d637a402484191c323a544ab864f1c41259e4b38b7292af47ec9574815837e20544ab83d9132b0f3475c4957a3f63b441f28ea88c9f193c5b948158c9a06fa3ccc7cb0fcd06fe19d8331037e) (ReplayFast.packedGroup 6 0x4d861158166a6a70d740d8932ca6670d740d89332a66b1dc41ca53038a760df413982dd26ae4be6355812d26054bd61c6818aa57b0d54649523d8c4e49728e7c6af1d0535ce1aa90f8872b35cc1ca8bc68f7f115c361868525790e561cc9335073a4d4c0cc87bf04160e5491e81a7220e072c0c3893f239d48f63df9353033248f40eb8db3127e4bd291ec7bf072a061c9a9877706ba44e45a4923d0bb217540ec91cd018e1eb48de90db0ed613542588bff1d064be46c2cd870d5e361291ec1510332082c0f192a5004648f297cc3750efe1f14456923b17f54bd699887370e721642912c16104590e565fe817d072a4be459643958f7e054c1ae9353033236cc1ca827303ae43f49798737127e16421cac7bf0eee4d4c0be8bfd072a2ffc5968bb717f62f841aa83770d6214dc97a88a70ea50e560a9820b0e6a214487e8395244a01cc44c535b87963d529a9c39d26a64d6c0d381fd26ba061a9adc7bf26a64d6c3b58cdaa6b7311c750c37d1d414d5e13982daa6a71efc0a9912104160d74324822f032e24fc91e533d8a6e48c23dfcd730f7e2f1a892c06722494c9e0b08ee6a63b0d5498e52f7813e4cf23dfc39d0f7d302e1aa851525ed270e9698de892cf259c11647bf9ae62f1c5fe835d26ae2d8c0d39361181609cc0e78e77054e19bc0c381512672058408f8163022a441c118833d237617f440889c312f2441451d82df0192149c286812d02d61efc39f4c0b834e0d746058203030e4d6c0d38c0b26a6080a605c1a703320d74034932722ae16140c391cf220e0cd4605536197fa2d8c97c935f82fa2cb29abcb63034e07f49ae9357030d4be60d3835d06aa4be473b82a70cde043c3ea911d21f14be628a8355066a381c88385fd25f14d760d3835d26a64d6e153816126b3194c118535796c6069c0fd932703fa0d740a9817d26a639dc15392f30b560204011801f0042049434593558bca16429a9c6531c0d4d462e5875ca69f02648e98232a69b1ac4741534b8e1e1b82993c1a706ba011c0229326a693228c3a84ed58a3e3b529a3c5430dc14d161a084fb01394d0e2ec806f03c14c062e586de8a6b14d41be8e2f02624c029a0c37b24414cfe14a8340a67b1e346f4533b8ea638dc453533986ba06c408d82a6a39f02d48e7533780ce052a99acd73178d4cce022822ca663015487e4ea18416094489080c70c4e3a843bf503180ce40c2997c01702954c4e0eb8252a59301a40f1523d9b6618e431e8e930e6e4aca8e7c35d02c202bc95b82a6a353080c0fe8069239d3a86876925c9c3704fc91e4d73872635ca6ddc38f262535ce6b98bfc9b67185c7504d73a64a082c0c68b63034e441c05a8d73060e17ac8d44d73a64a082c1ae8b63034e08bc2fe818d220e02ec98f8349259236cc1b88397100e202445190f30e8a135c28887531ae61ac46dd4db3a64a2d8c98f92c9031a082c88380b5034e054470d836b0692442c6d94e1b93ea27cc70d8d8a9b670d7411785fd1b661d0428f811f0cde120423f845109a536ce116822f017617f46d98744a65b02d4116532b871a18fc42892a4a6531b340a182dea64f441c19a82a6a64b09845c853238176463286dc51f21b54c8628884030e8907760ef83bf03ba01cc258531f870e082c1ae81a705f2072411791210c8e07f298ed0f90faa4aae08792aaa473146c91c46358a8a0e4431a531b86921d0a98cc6d90eb94c5e10583610c361d2c14f822e9d7b054475e834099ef14dc67b4e29839a094a6e9ce291ba54c562e886e68d970d7436582a6a31b069c11846438c864632989c6430c824aca988c61d04614c3e0d682a690a30e3c32182530bb2437231ac8510c6a4372986c34719254c2e31386ab21b91fc629b87f0a613335c65e9007199932066318f1319014c1e1b790f0a60b3c1c4574e19865a0cd470c53039c7e4c06876816c909f38fc427816ca5ff139497ec4f508314bee0ce92b6a5d70dc49755161a4ba45843bf52f9813e4bde3a2911d1bd14bd687987b70a2a37a43a2809f0bfa467291fc4e3247d4bce39c820f06814bc61ae81b30d260aa2977ce2f18f5480629d9200a5db189c32d52eb912a2284712ce251e0d4ba62ef8200a55f02ec95752e784ee0a9a972c439076610aa971c06503f54b8604f9182a5bf0de40b752dda1e61d1287dc15504ea43ea96dc51506aa4b4c0ae52bf81b64afa96cc6d905bd2016929880508154b5e08d92809e0703241bc8f02a5ab01bc07052d3a23a1f52968c66f0e853af61ae82251d794ad62fd823509ce4ad2967c617036608d2141c16501760a0a966c69f05554b2e08a811b005d4b265fd82ed176d4b1e33791d586be4752205c5110c0a102a962c35d066a0a5411652c3823e0632428c1e510a201bc44c46358c6a2144039817a86770cd4193833b01a94b0619a832705514afe06c802ea57b09dc33652bb8a1a2faa95cc2a90556013c0db502f8d8e40ba95bc275005d4ad614a8166a5670d7487d911304ee16426d9c5110a1a36ca958c51b1dc211e214ec3530a2a0a7476652af8a46059a956c799055d4aae33782aea553084401752a78396036c12a52a584a6489412b529786be054413986d1871e1cd436b86d101ab444c06a8340a50735dc0658c62a48f01348ee522984c62dea912c06f03c5485e1318c98a427069c0ff520384ee)) (q (ReplayFast.packedGroup 6 0x39e23f1c93f0bfa18145ea8741004e037c94f4741805e0fdc20c422383964b8c12a41b7854e4e340db416b820e0d7c1ca8b7b18460a9c0cf8197271a4dc41c08151131e19bc1a98c0d02d608143a087e30445308e04f80a502ce148c5ea416ba6e2041c1c0835f02a2263c9c682a7032e3034108833d272e19bc1ca817d0eee1dac5bd83530bfa18145ea852302ce308c2c8868b02d6198e44a92bb0e8505ae3318661032e228c61d802f01be043412a812d1966196c20691a30a4e05ac6408c8482d743bc619928302d530ee45181cb04aa1eb403884d5096230ec64292ef18c530ee5db8c33a1de0a7439e8dcc984717940e682550402304e03291bc981b0d7c0a88c9904a607342c84a53857a2eda4fac1cd04a9270e13986930d0a3b224c7c7392411258612582dc8ea3146c23c473d914648f43988375029e43bc451877f02b6031c3fe820504ad0afe09f8139005d0ade9d0807304a1041e0c6810704e60d5c9b883810ed64dbc15b8a5114a633646f281c91c624c0c641873d1c3605c409c82ab0552206402792a8856f0d5c9b883810eee1dac1398ce1030e1cf415582a9009e065c3a882bf0c4e18f44b08e1b039238c416e81710286468440c86dd067a163415b496184e6336c4c78c0d19ae341471b8119114e4afc420936d19a90afe13982bf131e341408c92bf04aa4a540ea802e8ea30d5c13982a9032e0aac027818719c24dc4969939b12c2386c71882bf035e46847498737056d1cf6337939b039238c415f82dd028640aa160c1c926050afe718817124e50ade1c0835722260aac1a0811925510a761ba90f0849b146c9bb415b86ee14ec71f82c102d9041e4e1805506ae4dc41c0876b0eee304c9b7815b020e189c3268649030e33dc126829d057e378214ec2b718460a747668de323fe372499e87b4856f001415b873d18761d4499a9278849b1b848e385430b1a09dc64c82ab05520844027858f049a4e1a3a8cde323fe1d4215fc29d056f3e4c37c8faa853b1bbc3758f8c82b702845964107a6de304c1ab93710eee1dac4e18055030e33dc0838171053a372c5288a531b1233646f08c3d1bca14dc1a883770d621d4c45387b71ba6056c158810f257e09d4155429da6e2015408383571f020a74102833503364b0412482ab035a0adc33b89f518660afc3778f8305863de2619c9611b0e30ca4fac9f51afe361e08c92be857f2ffc5f083770a6e4cea15bc3530e5e378c6c38c3b23fe37240a68ecd0a6e1ed499d87fd056e0afc7c1429da6e20e041298e171c56308c37786eb053a3e3410e81eb1ef938ae7158b2c9c2f0d4c397805506ae4dc41c08d87187647fc0a6829d1d9a38ac10c87b50ffa09b415b8e1706813e0666d8c0d261238b699a8ecc820f0e041ab929f04ae095494a8335067a4b04155804f16c64a9c0e681af127e00bc06a8103020e05ec9a3866c9c5701541ab93710702326412981cd0dbe3e4c71692611c560d4c397829d1d9a086410e87b51f021ff40f58fab0df247fe6f183771b0d3416669867719ad340e44a853724b1304e337876b0eee304c67bcbfd25a62cb2609c3951a0634146808ceb18261f5444a88a319ee3c4a4e1c76b072a0d5c9b88381138630fc8ee80bd27464a7c014815704224a5464c8fb98c9a192474985b5835e16d264cc737240530fe025804d0559270e04f835726e20e041ca866f1932270c3bb8c3f261e4e3c973804523ba02f4670929f04ae009401486510c9a19248ff8277238e001410e800101e23ee28ffc38106ae0d041538737024a47fc749530f866a084405e804b261d4b9e061835707024e3c10181fb0ca617942f4864d0332095c87091dd0036012c9738590a71f0e041ab8197052e16cc0d691dd017a095c0148157271e3a4a61fcc2325a636246f086b11bc9308e61d8c230d6230fa4e1cd031386304a64cc39519324e6e9cd8cd8a7434e8412b53a3a3ba02f400e8211252a4e8612885d503c545e628d9178a73f449404052d78a460d7c96b539da456489c0b3539ba5a6303296cc39102864b629ccc83909214e5e1af811b261d4ca634d91d494230e249944a0d941a284401753958d2a47529c2c6950a3e4e129c9d38d0ad60a9a427c53b06fa213a9c8c89520294e3e39b8340909f43bc451884ea71b0a9c2d982aaa7170e2416e4e1b8712386a9c4c27323a93bd61398ef4a70f4a740bd4ec1823e475415682771d814e1608f9376a7070aa42d892b8a7030d4c80a4757915a1d5a9bfc1fd040601a48ab537d8a4218643a5537b82864d5a9bcc39303194dde26690f4a6eb150c0bd4dd39d9a374a9b9d0f70fa94dc61ca8b9104be2dea9b7c39516f54db62a1814302f54dae2eb86dea6d3176436f53358f1a22b2969d2d31d993af61bd90ef24010e561ae8395266a149475e93638c361d2a75ecebd034e0e541ae93630e923a529b2c54522094d462e49350a6c74c949b25335a66a06329b0d109072d4c5e02591c49d7b3af499a8395031a149498b9362a5eb10d485f50558a6e4152912c06500d2094275ed335072a1ccc97a8ce1031a149475e9224a5eb4d8c99a92f49d7b1d241ae93611d7a4d9e19a8297045d4d861ae8231054a059a912c5250e660d743a59367066a4d8491282aca6c30d7414a9360a6cf0d741a0822705514d9699a8bc6a6c74cd48a2d1451985) (q (ReplayFast.packedGroup 6 0x14bc1b7927ca76b132425e8bf4a71b0aac33092cda71a4b329d9c26116a54ec64108550910f221c41984908d231a4455253af84c6098464653ad94fa0bb453753ab868a0d2456053a984c24e9e1318b6aa2b714a42484f8b9f823d040748f8a954700748ad469184ba2a8a341c6830d214e8e0a993a302f50cc61aa87b721e637a4198809f25054e962d986a0a71f3f749c78fbea7470b4c1a0538f85763eea996c1a926590b4e169938e9f0300547c0539b802a004c06f53918372007c2bd827e8ccf441433384fea71f04249c3c66904fd4c2629b80cd26114abe1b192ae9c8f147c1b180b51c8d48061bd9200a6e3150c8fb4e19870e38629b7c6cd02914db6027822ca60709e4981535582e2096a9a3c1910b8a070299ec3490e894cee7d586611b954cd636186c924994cbe22c810d067213fa8d7c5d7235d4c660a182e4a61f187477c53098c5e10b2981c3011c6122460638890a5f30e1c0e4837d0a7638c497c82dc901709bc1b58de110160b12977c36506814b9e0d58230a5c706ac0fe52bb8bd24d5206ec02700420372954c09b07f54a7e012801f01c144c63639130a51f146c24052838bfa08c2933c6650d4119ae335845904fd498613d82dca4b307241c38ea0851b09bc146524f83920e1c890410786e2041a91ed1cb0ea948ce04081faa4131cdc13e83409bbf43bc4518ddea40714dc5f050f98686446a346c68d05c53b2687c87d5021e3b228ffcde5223a39b28f6c5432261472e1aa88a7115e471e6c38f06885b0fc421a842ca2c306a405c8230a2ab011405f514384f20b7a898c4cd23ed446e1b890d185de0e5a83cc807114648827dcc6b11f7109660fe82590401224609686ab0c4e22427dcc37705d609bc0a7853b1c7e3a0c8e588a9018e08143fa923304a13eae33086de9f270e2c98c4f838b9a16427c0c01301c13dee1c4936c9ef3198494786de9dd70e1c0e482fd1dd61f144568e3f24ba1aac31392669dd70bf41be853b0efe05b4063812d1cf339e440c4ec98cde4dda73cc3351c61361e1aa8d8684b3012412c4237839208dc9358171103138ae877877e9c3343bc451884f066a377a70bd10d222e4882681cd03221937961a6850f022205726f1c8091bc30dac1cb4d8b86aa14543db90f31b15377e1be91609ba70dd47754dcd8cf24b4a6e5c5770d41372644a883e9b1737a488d87449b13189c9524d878f6e43cc87c82890fa936162d586a08d231a442c84d7f846608bc02692049aef0eac23c4d05809a012c1534cf799ee36146c54cf799ee378c3598dde99ef1ac435e8dda99b341bc375906a8c83190483c4223990a4cbc0604005800a088a66ac8a32491334e0098124999b46840db4ccb8556013c1544cb382c24e4a642c01d00260302641c029003602f2640c53b06fa05b2639c3610d3614743a5477f86fa1dfa002c7710009318e0909148988f146c20c84f5090130f60db8049054d30ee276817a986722543ea4c23842202c44494005800a088a606c3710a6e0e5c8738f12800b0e740024a538c4e031c12a49798b1216043714961827e493a3f1c1b50559198e2ec86e2872b19442094005800a088e1ca8b7b04c62f1a083d3050ea900165fe8107000a1ddc3f1835f04e60aa40cb82ab02c2058c08a811b23aa4dc41c0817d072a1dac111936f12c2193433181c91c6206bc16e82011d261b4c8a1466386a6198a4b0c2730552065c1608c0d005e4e0c94a809b14a51f8e9b8810702a20d7c1c080050fc625843bb8273131e05f41ca876b0c9a25e46118e930d3e2b740cb81fd02d5308e9b793710b661a7461181c903f9308e1a982730cc52586139866112c23262331ccd719a6198c9c847e3a6e20e0452a8777000a041c0be83950ed625e43f14a5583360664129497984e616342be897914aa1a7c98181c902d51f8e0839371000a09cc160838102fa0e54606816b0fc530360e4927304a6084406f47e3820e4dc41c080050eee4dbc13982c1072a303496b87e2981b0d7c0a881b7022a058c0b0802f04224a5404d8c990d3e16bc529c4190fc733344028cca8cc7336c4278c4685830754927806d04a9088e139857d12f2295416092b8800b00145fe416b86be436c08f9392800b4dc4083893f000a05ac111819d04ee3ee45b1422382fa0d7c3b5937107020e545bd816b04462f5432886490556058420a416b82fa1dac49f839516f64dc41c0816b033a0cd413b825704a601bc5b181cd237a44c41118bd50a46182c20c422386a6494c40288951aee30cc639416b86be24fc1ca8b7b26e20e040a8898f05560aa408d811502c2065c5b181af181a084401781cb04aa019410086530cb210545ea80a50c0a10fc7d24005820e05f41af876b127e0e545bd835326e20e0433780050c4e18f431c822302d6436c34e868b1d26255c8de929e8447362c631928324ba0df429d90d082d72d246198662800b041c0be877706be1dac1ca8b7b26e20e040b5833504ee0a6412b8253184601bc8aa8b63039a1b7c111874121b647b42d78f8f1ef6294c002474184ae094c03791bc84470cd412b825300de09d40ce893f0bfa18145ea852325ae38643a0416b820e05f43bb893f072a2dec9b8838116c64e5c0b5811f022a058c0b0899704461f8c61d858f0afe1a7a61dc35f02a2263c0178211068230342d78e270436) (ReplayFast.packedGroup 6 0xf7477242f185ea46442de833906660b6c17883cb1cc23a1474e82b90e421c3c742833d0e6e0ccc39a911904a63b0c11f8d208e431cdc39987350dd21be436f86e11d8a15dc242869f0e4211dc72b42f18b7a0ce419982db0e6e1ccc39a8e9f1d0e398c755888d0b32039443082f1090a1c8472c85e10dd21be436f8edb0aee205e23b869e8faf51dc03081f303d213c427b94790b7a12d417a87d9102e1f5c74f8e871cc63aac379888d0b3247ca3ebc3cb1cc23a1474e888d0572123c379855f0fae1c84267883d1cae1b0423b865f1d89205e76e83cb1d8d1fee1f083e71d5d1f663ec83d107ba3aaa3eccecb07963aba17ac2f507960f5475b42f59d9e0f8475542f18e6a4d2a030d47703ee07a474894791da6171c0f98ea500920cf427883330e661cd419c82db1cce211415c87d9102e1f3c1288e4502f608f46288d231a4a0df4178839305ea347c37285070ff612dc9188e13085201823fdc5071df60f3ca3042f58ac6158477483cf1df50bc60fb81e91d2207cc7528e6705720ccc19e804928f23b4c19c82db108a1f5c3fd87cf04a21cd4722823d1a4a13c40bd8c510a760df43998d2306560bc478582f51a4219e437786771a1a1d4c68d91d51836229a178c7370e660bc49d282f58dd20bd2a3cc06b233151de02491aa8b7b16f42df8e86a8eb3b4c75d83cd1c09165e2cc85971d8951ce2e38e73101e26523c9c21d2359020e034804903d2020a1dcc2950f250186030848f07711d5e29d837b10ce18bc3e28756a8e338848ca8de0a8bf0dc4283945ea8df13142818e209b771cd46dd546d86b2362aa35c0cb08764f0aa34c2ed1bc1489e0f49226a36b018c11f8035236a09927f6c28b1fd94c169829248a75f14b49d79248a8cf13d42738478a8cb14f48f8541d8a5a5072669c01f19a543d628b84cb21e9518e28a854922661f52a30c52d06920dc42a788471092214c45190f30f1e49243a183970d5619bc173872ca8bf0d247108e131092214c879878f26361bbc1cb545d91164c6a3a5c68f0e95516e2848a62a8b30e4c9e65457876210aaa2ac5cd23d5514e2a89195223551461be9220a1a30d0c868544f8a5212fc2a6544d869a057224bc6af092d512e1bd8e12a8930bf411b47f186f61fc24ddc35f1375380e52a8e02892b1acc24a525f80ea497aa23c35f25964bec157544586ee345a9b0c34726c148260aa9208a8872d3c9488b3ca8830dec4b54e4386da390a918c52d24621532a1fc37106da0dac692543da8164f5c7b3cf4d07ba3d9a7b4d0c521420f7c7b445a38992168aa1dd0531f7a08fc7ef5439984a4a44622543786a61d0aa1ac5070a122592a19c35102bd50c69759252a6c34d840af4c7f8a5a14bc2948c7ea77b03249de542f8a5a14bc550511da23a494aa16c7b71bd2027c1ae8233066a38da875ce371bd20cd487552df81924b7aa15d3db0bd93c8e07780eb01e23c8a78ec0f701ea3c72a14c01d002602f2a13c5db0b213dd60b780f10a9d3cc62648c029e4b3c9479880f31ee95096261843d17a13326282850319913246648942301ee3cc279ecf3b07963cf2831d05d079a418aa11cc911fa95086a05940d9e9a50347b34f2581d603bc792541f89ea139c23e474b86c21d2a9d7d3af11595076708854ea46348c442351378a9a44dc249541b8a5a4922a0cc025002e0302a07c197281d5006292874aa7cb0dc438950db866a09cc9524119802e09d408c81b6a0770d7c86d4827817e06c481d8d0488ab115441353dd84ee4f72580d3e528022c02a0bc3e5211d3bd60a98ef4a82b186c63951f5a3ea0a9a3f2c23f0fc9504e36f84b4a8230d1c0af540ba816426c1e690b4a81f066c117540d87963d5aa05c3d907ca420a698c5050a0634c2a04d3b316b1501e2618a76960310f45805405987e4742a01c4bd14f14eee1af92cb25f64eea57dc5050a062bea149c3610e660544292834105261d2aa00c43d25222b829ffc5e522ad4ff62d585ad05514fee28192908fcb170c3f24d9f8a0e140c6cf53f9978612e45e253f797de12e45fb53f5a2661d0a614c5090a0a140c6144c1b9c6e306a9b3c35d26cd4fce282850314154fc62829290a7df0d84949874a9c2714b470953ed8e3a0aba9f5c35f25f60aac154819725954fa62918410a7cf05443bd86e50a4a13fa9edc19727b54f9621e8afca7c7132453e53e184e60e2c16d482784ea209a3e8c7d104a94f7e34e82a89857141c284850518554f763458fb6a05b141c2828afe88e740b453e446f88e611ba8cbc35d232d30de28385090a0630da9edc19903f54f663db8e5aa7af42a486083d91ebd4f3e02382aea4f701ac03f4be98a5e49ec0b6429ba79e12fc2628be885230a6c148515d8e6a09cc8ae53d58a5215329e9cb5716ca0bb45ac53d182e20432365c30f0d954f3e5fa84b917d94f362a3818c9557141c2828c708d231a4455553cb86be054495bd113256e0d029d7c8210a9d324607780f11ebd2aae6508aab1921414e121823d20a51a469d78690a793160c2bb869ea78f2d2c2628b448c67019431953c5866a4e32885cded0692442a9e1c52f06de4f062a7914f02dd4efe1b582c48c9f193c0b753bd86f20cda4b8c97112d2494c4c04aab84be2aaa6dac5070a0a140c6da53bb82ce00bc272810ca7732f0c2628bc8a76f2df425f8b78a4fb))))) (q (q (q (ReplayFast.packedGroup 6 0x4414503851b09a910c67a884151e42100c503402d8ca6008c9118415005a281c21e8a2a805b00b4011801b005210c421b8a0c8f530f441e98f4d213607c482180630b8e1934329909f213a107411f87a900690216011801b010a1ab41d388551bd6392e6f78f49079e3d2a6f7c3db07923d526f5c5850afa0e9c6f58f5f1e963d541e58dee9bd716142be83a71c960f1c1ee8f571bd63d62725c5850afa0e9c7a68f4907a237ac7a748558d5a16142be83a7127e215442487230aa20f7c1e983eb210637ac842472387c61c8a42ac7b721e621842c2857d074e215468c872321020f648478defa4ee37ae39285ec8d5b1ab449f479da23a396a356c42f0d5a1e742244c1b8046006c040479d9262146c60d879d1aef12dc42485509a43064c0ca87de8d5b10bc49f84c30aa221248798355202a056435689469a3f145491a86549a3b032c3bf4c1b875645243fd8c1a9a331edc8798de9080a19523dcc0a30f71306e28d8d769477293c28a873b0afa163446f887d000a47fc41f86a11476227c23f878d021e35ca4f1c52b145d22061b8839690fb237c00289e290f7155c2ad910490c337a432a809f0bfa1054492485586aa1edc87993211bd12116492843312551fee33787d7821e4b6a3cec3ab0f6e43cc6b987d5021e19bc240477d813e302a391c3a707d21c561eb9080837f087c0df46f79c1e0aec39040778ac201da375c41f083a392a373c0571a3d1ab63bb818c8c8b193476c45e1884238f22e2c23f110116e68fc86448b6f21a490e459986f6141c70944238802281a0e2c423100101de3948d2080c301840e280770cb216562ca83d3079a3aba2cacdff078e37e203bc06100ee071472c8dfa867f096c6fd8ecb07d23b3a12dc25b1bfe0f3c700425b87a60f5c77241c5838a018403b9474838f1f5c0e341c580ee01840e281c78ff637ea0e2c0770fad06468d98dff07b23b2a06bc0f1159501860308086815b02b406b8ecf078e3b9206bc3db07923b2a056ceab1d5e0f3c75b407780ee071c030927a80ef064437b80771d75003643d887d0efa1e7400680ac80ef06441f583ed04b601dc37487370e6a3adc06b88451d8d035e37486f30dd63a7474f8ec480ef018475b833f1d8a0714742913900ee0ef415991fb090a128c7618ec70b72178432f80d6838b16fc02b85e110c203940e282b310aa1b9c73082c31d8d0cfe1d383b100c21ce427d833f09e20ccc2748339032e16cc3918f83235e306c16e8e9d1d0a0aec38d8cbe84b706442ca8eaf0cae3afa0e3cdf903230e9c39c833d09f61cdc19f84f1066613a439a8339032e0e7c356859907ca1c547c191af0b2216dc2e98f1500a601d4038806b077637bc172825b1bd637cc7078e0b0586091c0c88d1d1a3234940e386290d6a171278ac6ad07ca065c38a8f8307c23c546f987370e720e9c2c885d309e213a427d833f235e383c700806106660ce442a8def05ca0b0c390ce0b1be60cf419987209e2b018403f47158d5a0f841f285b30b6215dc2cc839f06660ce47f391db00a601d403b806b1bde37cc7008e091c1a37ac2df86451c1617c41238f151c1e1c5416d86e69e2b064432f82c30aea43fc0e346ad80c21bdc356927b1c091bde0cb85ad1a351ab61f18061067a0ccc77d86ad0e2a3c3442a8e670dee44e474882c30c8a21b6784872184a608fc64f46f78e2a0ccc19c91f905c91ab642a8ea500c20ccc19c8e670d5a3a4416d8f148dcf1cdc39a85d70dcd1ab689c886d0779018635691f90dee1ab40f580611bf61c847694f838e721cdc1d394269e0b141ca3046f78d5a07ac03086f71c0a1fee1e58df88def0ec435681eb00c20f64a3a45d98e6e1cd42ec86dc8d5b018435686f70e2f37cc1f28e848e2b1cdc39a871710891bde03086f71bf21bdc03086ad0e2a0f2c6fd47158dee018435687fb10c2039438a8deb00e21694705803500be37bc76e91731c013b761f08df88ff7018437b87fb1bf13a7e39b87331d3d1fee03086f70d5a16fc2cc87fb1c1a17841f08e010e6e1cd437486eb1c1e0f2c6fd88458bae128c36e47fb8dee1ab442280610e461fea37bc6ad07b23c1407288610d5a21147c18edd0b2e46441f28ec50dee3ada8c8c5bf0bc13b7639b87331db93e0e3568f8307d60f947574f83908a1c8c78280e510c21ab42df83e50b2e1ccc39a8eab1d8a178437486eb1d8e157455c82fd0ef53c1602b86ad07ca0f6401a8eab0c8a3b0a391c7370e660a7c39193a49dbb0a7c38e93a49db701c40704e9f853e4e92045c0930115399615987ac9a430e7437246ad9d3e21140fa80611c0a3a4419e83331d7651d41ef83e31dd23bec32282531e1208fc74885c3073e0ccc39a833910aa399473382e51e1a0b0c6908d251a321ab431493470b3e195c78246458e720cf419987350ba6169412886449d3f018442281f51c0a398e75d83e30e523bea68fc0f7037d21160308201032e16b468d88451a3e396675583df0cb23b2a68fc3cd07a619647574845908a01840cb8e050b5a37e468d8d1e9caf129c36e4d1f9bf60f1c32c8dfe9a371ce439b83a71f05306e39c84fb067e13c42748ec71d560e9c8d7488d8de647cc906484580c24ba23fdc3e11c011b9e25186e68faf0f64390c3e51d550bc66908d1d0d5e3492030c1e903e60184a3b87d710de0bc22dec7fb1d6e) (ReplayFast.packedGroup 6 0x104c01180290ab21784375c9ef190517860e086eb0bc1156639984e90752030420885fd096e1cd42aa893f146e28cc4d1852d0847141c1a982218f0e1d12060c1c1074e1ccc2aa893f0b1615f400d80290c4a03041108ed71e223afc7768e27083a108a110c01b0052030403087330ab2231c0008eaf0442387a463c433087623423b9c061043a00022acca33140e18144d145558b2a15642aa455f87a20fac7a445558ee616542af81c10302060c2ca80230052155406f8ab7220a257c2f086eb1de210a472045e183820e9c76c85e11d9521a6030822c838307040d1c1a3127d0706492854719c2288c4c8852d0ca224c406786270c9a19243b88777073a3c84389854f06260df41bd8377108e212445190f30e9e1aac0e088e302fa231c434898112fa25bc41f90fd12d9238e7908547003600a405f8963224e45fc25b88e3005a1d144ae860512b107062968a29139605f40e0895a90d33c844344925923a288c4c889310c4e25c44924a29a4ba51043aa486990d2153a511c931108927e60948166902f205c15349ef82fa037a4e3d06b20b20f2c82f4991819e255249bc3a70756245449b8543028612d24bac62727c925c628293e492cb0ddc38948e39e4228645308965135614b44714931875224c4328864927d124c6527865110f9238e81f854891b7071ca3a48cb86a2087c0af48c79e4205f445d88690a9e22fe296852f130921a64238849114643cc4b8925d10d2298245dc061067a0cac117475b8752148c05d8412892b0e9c24a92770796152e1ec8f4a892b0e9c840843121550c861c9818884cf152c40f884c819f1d943b0900302a23d4c39a80cf0a463c1c755854104ce141c52c89811466292c474836f097e3a22133cf532006033c0a885231d561cd478385410636099c190897d28d6238a190cf530052008c06f849506de51ac46d84bf24fa2fa40688131118e232c19088be892b3d4c4b4826311750c8631f9272819f033c49242679ea6400c5198a2f12e628a41b78267289d033e79080cf1255099e1a4884910a643cc3c78ded263620fca348397144619bc4ed89ef05ce4e22104c38f1d51033e7a9900302a21cd44988eab220a1d6c4e3873502a244142a08eab086614ac7a9854f108e43bc41980cf1302292c9e18867092a031c4e589f904aa07244c840cf8a5610cc2a7884921e60fc41d5872f069237b498d8745107e494c33786710bfe033c4ba896d02db047c24040cf8a56153c429878f28d2211c8778821029e0dbca3593c302da219c40080cf0202099c3f3827104120c824e3c4330a5629644be93c30a9e031c0688849138e43cc9299245135124c6801851f086614ac7a9854f109243cc4a3894d1bda24c2822d195072d40fe9ec8848a06f10cc2a750038ec2293a4b1c963038229624afc95f038228ca7d9c84721de374a7cad07b10913d4e3b5891c9e7b0f347e64f218a0e141450c4f15a29e152a783c1510a464412767c47702cd3ab603090369d571cd49b2487d8a4221f2418cde5106211b2732c4d50b29283673290631e850c6e1d4861d14190a3e1778679069220fc14788a106363c1a754c63f04ad3a9e30d8e949d3f43dc4d04e6186e2398273bc36702cd37de1ab8df69ccb3cf41ec83e520ad14761d5869b0a3a1202730c34320f2446a72cce071ced392e884815c9bef09cc17b82aa9bd709cc17b8d1986fe0b6a608c43310852ade0a88a4f91e607044a64a3b86e2384a515c8bb11a6219c4634a0d8a4602ec20c4a0b909243cc736499f8882153a46fd18f0a9121f61d4926c90f707dc0dc4869943e494c4d74861a22e37b2407c3811d4d101610e947284430884202459598361652202c405133d16561d3880f07ae19642ca4855a762227a0a3c17d028d0f5ea0583d707da0f8c842480f8b2a196442a83a7101e1e4e1e483d51e9d16562ca879290ab0e9ca06480f9e920f847ac4793874e1e4c7a68f57078e3d7a3c9c3a70f261ea61e983df21051e4e1d3908f0e470f3485446ad941619dc50a41c1805a068e2b083a7034621ec2b18ab683470e9c2b180ac810b400c004c80f001100b61d386ad010a00b40d181c107b60f9c84284b70bd628ec264844311c507062ca83a721020f8485581f903ee07c482f8001208a010c2d38723215e08fc2e18653215a1e4c3e480e5240e39cc0e0900d1cca3f32391c3a721020f8432690aa834716541e783c907aa42440fb81f10002410403181a30c9a42520d1c1590346194c84941a3806a1f4c3e58869003600a42d0821d0be2068c3038f9707fa02fa2cac723074e392a02ccc11243500b6016893f086e110c469402d805a1ab402c893e88630f949ad40598aa221243db90f31a322182016c6ad074e008c00d802d211e42047578ead18363d2c02c83d921221c943268653212a424c218855110921edc6f4809f01e606fc10f90411f66230a218c73b0afa163446f887d149e001433c86a1212d00b61d38431005a42141f58c1b1e9100b61d3843121063aa475586ad0a2a1c94016864d1e92194c84480f70b2a027c6f487b71092237c21b88548b2b0e9c8438ea91d56008c00d8f95082a100c10f86e7133e3ecc81f443187a20f4c2188c1b1e9d10c635680850f520f4c28a87250c9a194c01685951bee3d4c20e8431013e37a43db88491456215621e854d0a4e)) (q (ReplayFast.packedGroup 6 0x94411e8a6a837f39142e28e0509e20ccc0758e23073a158c0c58045235605ea055c5bb006a015c2e28e0500d6096c72280ab01d6488c71140ab8b7600d402b85c51c0a096c72285b91e1210bc19e833323f2094c3738e910aca170c73987d30f961e6c02e80611cea0cf419587331c4608b401e808d0f42086c4ce81bf0f560fc40558d1f19c5096e12d88c28b8b398c42d45bb80ae216c45c88bf00f61ba438e87110e52165c1f681c71e023a342dc85bb1dfe47cc2e248bf9172015c01a832b09d222fc2dc88c700d615941ce8563031a02040238166918f0cf4199825300c20cac6f981ff1c1608fc32b822f059a3232461c06b08e122fe45f872905e922fe42d8056917347e40e388b783da021a42dc39d0ac61b923e4c1911dd238141e98ed28ee714549b046e78486168471946459c820f4471e45bd9d223a1c1e88e8a8b4313ec27884e909ee08f472442cd80c237c410e8e0880ef1dcc7764057806a01dc02b8eba84b70cf419985a504a6176c42d407780ee16f202bcee907b601dc77d4035806a19648fc8077015900d601a864d0cb201dc329918b00ae096c77283df1c01096e1f183db1bfd03962f48d1a80af01847578e851d7e37e47378ec3043a1b9a01ac077059a00d402b81f90cb2096a02bc4f709e212ac030833d06560ccc32686530cb2094c11780571d160f3c746405780ae039411f8ca307663292072c0611cf608747884057992a0ecc64b403580c20cf419583331ce23a1c01a864d0ca6094c76c822f1dae08fc10e8c8c806b018473881f91bf600dc02b86531dae168410e91ad0f92039401a8644859b1c9c27884f7108a21f41668077095921f639b87350b961b72431c73706661cd419c82dd05b6172c72b481780c21cdc1958733067216ac40b8d84908b1cdc39a93009087011c8d548158aee1b723fbc43b21c91e5e22884cb08f11d6e00d8233045e024c8b146eb866a0c9c15346ad96b218965b282ef16a917be5af910f16c517869fc8bc68b2b006c2d887da8b1b006c43180328b0b41b48678f631ff21fdc8254315862a0e5a28ec34305d251c224ac7f121da219a18dc34328a50c261738e1884e31c6c17141c584e21ff20e0c34728d1068e3579248819f14cc398844d0a06152442388a310661d4c3a78491063a071200dc1a30612006c48e858511e6264445b831b28be0704067946f1c42154452193f3085e21f2067c52d108e43bc4519249110a033c47c8d1d1255070618d945f129a22dc18d86e90a3a12540e08551085e10ec2c641c186e20704423885311461e3c442839704c609841a18999136a274492789888b1b276c1a1945310fa211218dc01b123a264445b831b04c6241218dc94704c21db42c6831b121623fc0e0924f06e2212442990f30f1e253448a850706924c6c3a283970cde17f41748dfd122116362c288f2863738842a8831b1e41162e2848e21232a15522c2c5470036454228ec11f0a3915f6392877a8aab0d1c4404495803624744a382ef12210c6e217875a807f0dfc01f40df85ee4602067c1c10d5643744aa86af126d00a61c0912080471314948401b8ee2293c3b884950aaa24fc067801b063605f445f857d108e43bc451801b0382008c01480df239a28ac2c28a37139e219c4c245858b0a25cc90089be8b0b34743f8896a8afb21142a744958036155449f8f21063650d21d5c52d133d0ea646f88848037155449f801b120a23cc45b928912550c2625b8594807f0bdc86c401b8eee155400d8e64805b19dca1b401b80361554224802c803705f4016842f0aaa24fc011801b019e1dc404088ff061212dc2a8884921e600fc46183a911d100fe01f890486131dc428f857d0b1a0eac23c847b132e0c2408f86a086130c24928403f8aa2212487983a914c2260401f8a328753147c1d483ab0a0e0d4ca1b87450cde17f478b84808847141ca1b4413873a080a1d3d18f24ad030606485ee807f0df4744402d8182155449f80cf005a1dc400d83a9005202f420984150a3617f401f88ed11d222e446988d70a5a195421b91330f0100fe2aa803f127d030601680c11e0e149c1d493e90bfa165425b87710aaa24fc1d3803f8886306c01f43a79186108c474403f8ca61252016c555127e21142c2857d0b1600b43bb85ec805b00b42f09093074e42b42c5803f03f2189201fc02d0bc2424c1d390ad0b1600fc0f88624807f00b42f090930d5a00042d381c1219a0e9c856904b00c61bac11f80350fa61f2c90d8fa523de3f6412a803e8dd707ec356c02d0bc20e9c85690930b161e5c312c3cd1ec51786329858a805b162c2aa893f0b0a15f406787710eee3c842f68595096e189435689ab135e14b42a488471092228c8798f13107e266c4cc837f05fa09cc016884f0bc22562356c555127e1ddc3b88595096e18942be85850bda3c8406786eb143e28642968549108e212445190f31e2650dc41f89eb0cde1ab44ec82fd04e600b48ea895c8dd71dc4302894c8c4b296450a89a913c6210a2f0c17d12d1162e0e0858b0afa196c3b88624818303042ca455986f618bc06690548183030432c83a71836236a060c4b709d21ccc39a8555127e07041d383a9018210442fe85591de23b2c2f08e41085228dc51989a30a5a141c1a988150a91178606084e90752104c01180290dd5156627483a90182) (ReplayFast.packedGroup 6 0x13ae01a838106ae444c105822d036243ec88390fd03864e842e1919d0b6200a42df88c68387467432491cd00de00a20abc20b006a0d5c1c08157258a01541a041578702082c3c990e906ae00d414a834102a605840e1820b0f2643a41ab8381006a0a541a084eb02ae13f420841578702082c3c990e906ae00d414a834102ae05844134793870200d4105804b21f622fa1ebc3d7287a37bc3c98f48918f0e0459a8ea116d1230e12b8a550b8522fe32485a09173007400980be911b07a4964487f8a26028c9b0487d8766130485d487b8c463be243bc4430aa121b62d5913c90c734748a787f690bf14a437b485b88b204ec2574845804a007c00d48378daa1b3c0c84831a442439c2aa4817a66e005c8d547db8a5e4b7a3ecc3670a4a047494047878a5a140c3c38e6c8b2b082c12891110b2a08b23d5c3471c9615523cdc7b721e63b223caccd50f691c963db90f31ae644043a147218cf20bbca2e42298a1e04444184227844e08a41a047178b9619a40c8470d87ee038237cc07122d51bde281854c802335cc0088de8889b11342948492826f14f409b45f58cc21c1c37140978bea025c1fd401b80364faa379c01b288d1b9e00d91968da3006c9f746c580364bea354c01b27751a0e00d92b68d03006c9e5464580364b2a320c01b0d050afe00d82be8c17006c99a46098036270a2e3c01b0c81171600d8ec08b87006c95f45bf803636ea2dec01b2565035600d80d48677006c19d45bb80361b422dcc01b252d168600d8e028b37006c70e459780361f6a2c8c01b2499157600d8e92867f006c362433380364a72195c01b0c110bd600d860a8577006c94942858036453212dc01b2375088600d8adc838f006c8cd419180361642017c01b005d039e8b4858107f502ae0558fdf083e42da055c41d08423f3a006c00d0d0100de024887a806b0ce439a8333006a02ac07381910e1e088401b85df00c207f404381c684430f1416d8ab88323088401a803701ce177c03081fd04b60a1404385bf00c206442d282bb07d63a8c0008ef70b36223215dc0610bbe07f419c833305ba1bdc6fa42859d160fac0438df284b700d403080e7006e177c0fe825b010e1c5a12dc0ab006a018407380370bbe07f419c833305ba021c15d825b05090aee01a806101ce00dc2ef81fd010e383c1f28ec684b716fc03085df03fa1bcc15d8cbf0e36165c328888d0e41088611080e7015600dc2ef803500c20cf439b833303fa094412d82f5065638cc1218e970ca221dc25185bc86571cdc11e85a10ca221dc251864485eb32a401a80370e6632ac39a8cad0d5602ac25b82850df20b342b08ca6859b141c2968e130a9a0c4c9fa42859d3a0f940438df484b70cf4199825100c2177c0fe84b70e661cd419c82dd04b615841428ca7195a32ac6548c9f0517141c9484285847a168471c865107ba390212dc33d0666094403085df03fa12dc39987351d023a6c71986f30ac232a466e8cdf19ae0dec12d4221806a00dc07380ab096e177c030833d06560ccc399873506721c3c38d82dd055207f41288777050a088471a8561047a32b46558ca7193a327c6508507069e51c2110c06106720cac154822116ad0a1619e833304a2018419c832b055212dc39987351d0239a474c8e33050e15846578cb71972327465a837104b7090c28392308443018415d8e7f1e36393c143823d193906fe283852d0441002e025800a81cf00dc05584fb09d206fc03480e70aba195c9118419089106fe01b91f9038d039e8fc87d881cb040c41b40ab815600dc8fc82f4815700dc05580e51dba3802072c3ed07ca3ada055c03500c200dc2ef81fd010d01de3c7805785d2378201bc037006a018439c833d0e6e0cac399805701ca02ac32c8653045e051c0738077037e000475182871de506fe0df83df1d3a0a1c76241bf80c20f7c737407780c20cf4195822f191e01dc1ef8ebf043a39ba0a3c01b27b64aea073c0611bea37c416680e71c190396030832b06720aa49fe8719102e039468d8659067d03962c3942a81571c646c2406380c2018c7358e7d05123942031ce5f050e0a2c72a4057806e015c0f8808680af02ac01a814700ae0ce419982dd078a018a02bc05700ce13c427b91ab002e00640a584ab01ca021a0a3c06700c20cac27487330e6a0ce427b87250ac2205c2be84d50552120402381bf02061aa44318146815700d4278833309d20ce427b80ab0e4a21fc2b0881709aa12040df82db00ae462c25a41bf80d207c491540ab806a13c4199833909ee02ac386805710fa0b6c8fc84ac815b173c0f892c8815713dc27884af10be018e32c80ac80af1c344224037806a01841958339006e015c0fe806900c602ac153922300c239d419e832b1c4608b410d8b6c815700dc030805703fa01a49084063806e018402b81fd00d239d475282852422397202bc087006f381446d803700ae3ba201bce0506660ce403191f9006e0b72031c061040638147529139006e3a4478682bb00c2080c19e8333037a1944436405787be3aea01bce9100c239d401b8ea50e6e0ccc39a8339078a175c73382db05721b7c37487070f2a3c2a01ac03500ae16ec0558ed30b8a38140df806500c239d40439223010207b471180151d22086c75d85c700c645ec4ca41bf837e39142e28e05067a0ccc04381ed1d22))) (q (q (ReplayFast.packedGroup 6 0x436a120c53125c908ee030829083370cf419d40dd84f619b2031c2c7046100ce86f918f28a100ae2838b66804f082c9874021a08a153200cc90103360674019801900aa00841cc869e80430d64a0785fd00aa00840cd8197045a00ac05d82dd004e27244d989cd118a26e41a785110e8a227c410818307562702013c37306b615fc02a80210332163c013818302fa0b5c06e82ff0d4208ec03188dd12ee1d740648e4c847708ec1208e3280c715fc2c786a111660e144c6806313a90e160cc84b313ce264c031c2fd00c50dce02a80210332060c0be80dd120e0dcc46489fb13d227cc1bd84b286e70dcc1c2819914ba239450b8a51096714142ed438586e6066445989211276254428885da85bb00ac0cd819706b208b405d802705ae0e7416e402b86b2503c2fe819b032e08b404f88d28043066c0ce8735070a0d0200cc0331202066c0cb8019281e08c4874836506c62464486809f004209841b684b311de065c47288dd0be61454464936100560bbc4704021896623bc0cb89c9138217cc28a8de9136e1ef401588a1107e271200cc033120224642ba8369032e17f40cc80190042186c30e88bd139226e41a485110e8a228446b8986917b066400c8021032e098447288cd117a0d2428887451142235e3c7839705ce48ca469c8ef1816252234fc73325dd15d630d80550336067401a834106c615d22edc4410e2608fc12186571f7500ce4808199033600840cb803306b2203c11691bd02fa1a7a019c919120200cc17385da8067065c2e4803302b20e4c2bac4b3031900ce0cc819b11de0d8ca0780330c92094a019c03311de0d8ca07819b032e08b405d85750bfa0e3447a88d306922522019c033116517ce1a385f291a706644d080591012286c52e90f30a224cf202cc91d134100f601e80588ceb14b494245758332066c2ba45c986ca3a9a019c03306ca186ca074597869a324a2bac38f11c50c8633e86750ae90b760ce819706ba0a9a015c02b09660c82015c90d0b9223bc1a3801900560e242cb81230eca234c16e86ab12a20dc48e5941a85bb06640ce82dd05ce15544a848d38a12202440687b721e620846f48933013e14a4191854f096e10bc990902312411eee451941a8b9323bc4a4890d23fe24b2259c4b30bb5161e1c4937a89671dd42c388ef0afe0064015858f0b921a8409190f5096625222e4c8ef0b0e0b9c1a385c9129223d44a1836f1342442c4798809125a19bc3dd45c991de0b9c2e448c782864dc22e4c9491166098c480835d0b92231c4a848318cde234a287c50f0f551eee3db88d68b0f1da42c344b38f7612cc96d45cd85521fec15345c986e217222c3c7750b0d17261a3819d032e145447992ab0f55161e47785cd1286163c2c386dd033220c417385c905c120c64a8837111b220c452448d992a20dc41a3819d032e145447588f30f5619bc33c810f13be0abc1ae89a704c62362475c371106117364778347033a065c2e68a5d13f6296c495836b038223cc404866f0cf21edc4f38d73021e0abc1ae89ad1d9a23aa2e6c3710b9a155440388a3124a48844f89007144917364a182e705da17344c5492b93f60bb452d4925948e38bc4fb491d900e43bc45188ec922b0ba4488c3491e1e1d0a485c80928d124161a482ef1d3e20fa47fd133289d23ee2fe933c91f3141c98d48f3a6e60e5a463c153118d23b63bf8a5324b923a626286f691c718fc12948db8a0e153246bcd7311a7043c87a48d1916600ce01982631201231e39a8391222500ce0198918896712cc49648bf8a4a39da019c399006a0e6c0cd8021033a0d040a880330032009c05e47bb8f76277433b89e4904f406c10d8f8e8f7719e433f8a3c8ebb29344f0867914a112ce486811111dd0bfe17f84b28d3f0d6400c819b032e009c4b3940e8b930664010802b033a05249c5814a89670664010802b033a0dfc25985c88be70ba41988de28bb723ec2e6c199003200840cb92328b9306640ce8d188b5f20242aa4597833206741c481430d9a0b92280d0052002409a27cc541226113ae283944e86b705441ad44b3a6de0b721adc37f06b6444a237c63f0eb911862e684b2880f423c3918f5e85173c8c78e8f2f01e63dca0e1c6ef0dea435a03fc05500fd055e27984f909561584670407f806a0e0487d820b06ae444c64c807f02ae43a40d9804d0aba16820abc07f070200d410583571932444c0ab90fb04560ab43a485af0386192401485a101724ccc3bb869f0cae194c2c88741012e176c0bc846f07ad070e12b859704a101fe01a90fd0702082c1ab911302ae43ec8ce9107045a17f40d881c32742031c2e184eb00fe12dc2b087770ed61dc430e828b000a2a6c5878ae7269a2c32145c28b0a5e101c19b854d06260df41ba884925ba363a203c50102ce30aa145c28b080e321c6458c7127e2319a203c72f0a0e17cc2e487bb18de322463a854d07e210cc0df8849062e0d5440e90f3203a3024203873f2076118463c45f38a0e1cbc6348c5f18ba14b40df843b0fee0fc418b835510924074603881d21e640ec203873f08c231822e4d29118910a2e54e8aa1152a0a2c54f45bda8da2122275c1b10b620e0401c80290be617242de407f86ae082c1169107038601fc2754793953210cc54b45bf95c610cc57044eb806a082c88390fd233a13ac89c865707ad) (ReplayFast.packedGroup 6 0x1d7c4a28763123605bc49e8319127e0b9c177892f121e09cc99441338e3e003e3b68944800f001c489816f127a14a41d283a1089a124c09882bd11ee05f44a8891a800f0c94397816f127a14a41d283a3056610244ac872f02de24f42b8800f000e0e942b683a302d204cc0be87b30a9a407448d888310920c5c4a886bf21e61bbc3a1444d82de252449e440982de253449e43258e5e05bc49e8529073e0e941d0871f0d7a25144898325125e250c487835f05f60c7c096844d106a20b42358469021e19bc921431f84e605bc49e82df07120c7c47b432582de24f438f89450e5e14a41d283a11376243c1a7895d12360dc42a68951037e48c442385fd106623f4249812d05ce189c0b7893d0a520c7c47b838907421024934890905be0b84121825d23f20c9419a8279039e240c3ad8e3a881305bc49e852908110c7e1d283a3063d25760b7893d0e5e14a41d283a302fa256647b831f829e407218cc3a50746153418f884706320c5c40049518a0e0d2418f48ff8a0e23fc41f431f874a0e8c010831d063e4072133c39f074614142208266929b0e841d28529226d2526897884b0a9910261d283a32039099e1338408927f140c22f816f073e0e941d1875f0dee13444238eb51d62200238fc71f063a24fa38fc731074a0e841d185330d5e1c7a40dc39f074a206a289c4210efd05be3bc816f123510fe6b98515222905be4a686e9074a0e8c494851302fe05bc4a8894911e205343b489530ede1cc429b894b087e145437d8801186505be494856112b205bc1cf8923088e423a4adc0f31f41256621c88b48a2723dc4948513116917ce29e85f292a3131c497494d8eea25123d5c48b1c7d144e21c894c887f14543d5416f8ed222d4289843f12a20dc447b816f125125564bf816f146125464c18a35129b0dbc0b74949926a13044a249478bae3f9a4a1c39f074a39b433f91b082df032c0b748318af20fea289c8b5087e144c418467b928a0dc449f8934845319ec114493f874a0e8429986af27324882469c273142120c60bf88f08efb234c33792b128ce17f43be919e8f730bb488547ab86e20d243d5883111e514e633787450bfa4ac2289c39f07464c3428987b882df0e841d1853922be05ba49dc3a1074610d421549378cde234a499c11f21e924c61a489a0921b0d24397814f074a0e8c4008807112a268437d931a92030e7c1d286770a1a46c46f64491892220e4a2846d78a1a1b5a40dc6770a1a11a236bc39f074a0e8c39786771ede206a348c54323e117e61ab91b689e305849b6812883b706ac2f48202812b0e24139835f02a226ec28f811f207605fc0be89010bf22434348845525e602d4057802f0dae01bc0ed817b09e2025236bc38904e61a4497982e50dae1b9404acef5012a1a7434581908daf09cc48386d68bf326ec0bf817d12020d7c139811f2076241c28f838902a2263c3728ef521fa025434e868b03221b5c2fc877a925b170c0bd492b91662e1a36bc6d70ef513b681d811f06be05ac11282a6812b02541c48273055e013411282bf0ad6120422a857909da00bc10a80db02f524960b4892182b244b22fcd0dd0b8e17e248ec43b17c924663378704921b40ec48682bf016a24040be8690921b240481d835f04e6047c483817d02fe26ec0a8809522ba1dea480d03b023e09cc1af82f9272e0a9c0308ef5012a240415f8454920f31cc34d92ac920309cc17c93971c3600ba2b5c27324860abc17c856a91eb4abc1fd48ef84160c9413c822f2222013401744db9166136c2ac48eb908a239689a859691c74c9c8c648e1834e46a246ec511075523661d183a50fd9235e1c392688923136426b86af0921234e28d92db0faa043c44f92f7203d234617682eb173523365d382e91791024e127809325a9232633b867b1a99231628390a7110922f61b8834928be141c1cb86f50df63f94a0d48b386f610ec445c62f0e25216e30e9126908b14141d545a184f216822d6c39d00fd006600c85ac8b3700642cd4837803220da3adc0190eb51bce00c86f28da3006436846a980321aa2333c0190ccd191600c86448c83006432042bf80320afa305c0190c150b1e00c82c68b8f00642e345c5803217122e1c0190b850bfe00c82fe8b2300642c8455d8032157219fc019067d0cce00c83328657006419542f580320bd215dc01905750a1600c8284838f00640e3419180320642017c019005d09061f88240901717f4976401991a2085c00c47978a0e1324295843722fa20fa01ec08d00791d761b1818c8e2f141c3fb46098a0e45f473645f388a2132c25745db83563a522d6c51f050a4dda2cdc0db01b200bc15f930285ab17ac167c201009207f20f0c2d5059e0d020cbc197005e084412d91a703c1163e13c92628aff141c33c888b107d15d61b39400853f0a7c90244b3802e004c0a5449786e214b491e40638c46018c171446f8a66125a16ec34305b90b1e17d82c6889b12e4226422780c2089a0d1c52d034510c61ee8430881f01a4913403980c200e20cec19d0e2d04de2658136871f150c42d4385871e11ba1b9c0171089037e1bf80de86b7145c3cb40e5809603920cdc32f0335025e2078096806f16b401b419983323e0a19dc6111efd0bfe6d9859a8507054414142dd85d2202a16bc35f1965088e5518222858f0e1c3044291865a)) (q (ReplayFast.packedGroup 6 0x99e105838721fa3a8464c88bb03ae16420b7c20b10f5001e2a391588007000c35f84c9000d00362eb83c4800f0c4c4a240038626000c18c80070d7e14240a683a5074628b4295901d0e5e1d8452b4003863a001c35f8509029a0e941d1800304ce4072001c31d001a001c35f85090a5605bc51889ff06aa2404510800313da51a4176836b10122034747891126c21edc87988210bfa19bc04f8d730aa2043c9908c4714090c7e41b86d6863b1d8418c40038632000c36c8143064a2882189c765063105be0b786be83131ed442388951bd24c842a7416f8a5219ea001c00311ed0036006894b0e5e001c35f8509029a24a429588d9109240dc006894b000e0d5435f8509029a0e8c1d2872f125214ac3ff889f0e8a17f40b7818909c21ef46f4809f087e043c25b87d50cde507c46c88490a9e10bc8c18717119d05be35f80070a120e941d1800d12961cbc0a6901d0d7e14ac494400d86260c7a001c0070d7e14240b7800304ce142a001c6bf0a5e001c284814d074a0e8c006831d0e5e0d5427087ff11b21ef444f88490faa1d1409380030312280218ec00d063a05bc35f8a41098a1d9452b42678e5e252a006c00d0e5e100a006c007029a0e8c1d286bf0a1214bc3ff889f04ce003433787d5080705bc4a542678d7e14bc0b7810f087e252a006c4b708fd000e003814d07460e9435f85090a5e1ffc44f87d511b221242a784e10f7a057c201815d0f1e1f1c2b98571000615b42b4856f06de099c1cb890d00190c760b786bf0a5e0c4c0038509029a0e941d18a5f0e5e0d5421f84e10ffe2364285810f0f7a227c42484b702be1f543a2854f013e4c8433781270bfa10bc50e923914890c66189895283130c4c35f8319063905be0b48313000e05640b78189063f1d8c4a9431386261ddc3614313800e1afc28483a507461cc40a6852d203a12dc2d587bd2536212418e8945289e24d4228831f062605740879149125240dc491431f800e1afc28483a507461cc40a6852d203a251494d8849289e24d418e854f096e1f044538755063e144c49446c392361afc29680070a120e941d1929b1092153c398814d203a1ffc44f85ab0f7a202445385730ae2000c2b685690ade0d1c1b8941b072e438ca0886f501ea25143b6894b0faa1d149908127001b0a24465800c8b57001c35f8509029a0e941d187310a5a13821e2d147078a01c444c45a98d921b0c0c8446b84220afa234c2f700fd10fe003814d074a0e8c21f444d99960afa192d0dd08a21514192889888131b641c243a18dda1d0a003c0070d7d0e7e2a1833302f5001e00388f0816f02c405b802e801f16ac2d48574800f001c007876d1295001e0038944863f23dc2968753110a1aac489883326e1001e2648006863b24bc262894486331d9c4a9400f801e001c18c895311ee05f448d88b512520d24283872f074a0e8c29587f7108e2124429880121e61e3c18e931b072e1bec3b28944863314bc3978507029e0e8c1d28801108e22d438b892884cf14bc283836f1ee9003e00383190a5a141c39784b7074a0e8c2a788471092228c40090f3063a0c5c0a787430ea623dc376817d128a246c78285eb11f9001e47882670d7e001c28383a507461cc4296901d063a48c4313854d108e208c28588b511ee05f448d826104c62424481838d004e452c4948923018e24ea003c007001e24d2099c7710315003e007877111e2003c13386bf02fa25fc1be8408801f252c13386bf11e204cc48d800f063324a421d88b4801f0c640b6855110a61e3c48790f9001d0c662a8810f109220b4497839f074a140c235413391e2099c35f876d123604cc18f816d0632141450989d70686514c22188ce8633099c35f852d06320e844a2431f8a5a1cc40b7839f074a0e8c226901d09aa3ac2099c91b117e14b4398816f016e02c40c583330e3e04cc234929114760c6435582e707420c7c48944698a0611a238fc91b0eda05b44a288b51252243c21d831a88131024473446991aa11a49578263134905b6228851f0d3605b236bc54108a20e4419990dd02f60c962d284b484cf001c478871f04ce0c944a543a185de243a133c26712690e2e2958c1084cf254c35f83a1116a1afc1c587b311ee141c133883f113e20840be871713fd099e36b817d0e5e141c1d283a313a62804228811f207627fc04f852b0fee40741338849062e27f487992d1251d1b5e40d882f1136405418b86d70a5605f44ff47b3940605f44bd438b928a1afc3d987ed05ce0bb448986d9071620cc86c890e9067050c47b47ed92a214ac3f6875f10191fb61a4854128d209843f686d913d91fb61c289bc8f67141c41f889f0ebf208443b471f8eca254a35fc16f127919ee2958a268a170e941d1814f0a5e4072249c4590276045481443a18a5e0e82248c34928d111a60b7844d1472142c507444d8a0614145044409946210ec4aa43a1829e0e8c1d2872f0a0e1fb442488da82670d9c1cf83a526fa1db43378a3f0a063cdc2a6400782de24f447880070a0e252c007816f127a001c283894b0742121409986e90cf60c921d0c8f702de24f4003850712960e8424883258ec2254a099c17d1235001e0b7893d07420e9400386ab0265001e0b7893d07420e940038133a2b644bc42593d4800f05bc49e8529090a001c4a5813312a61d7c4a286b31226) (q (ReplayFast.packedGroup 6 0x468c352895d005e003c2d98633073d257605a81a9046125661b18151045e08cc0d580af0d4a16241fd91a292ab151c418877a927f203441087f7127d24f621d893c92970d8c996483184160e342a181510e66149449a894b0d3e118c13e802508b21a9441884fe92a7365c4428d6a92a3373c4428d7a929b25346af80571af125361b890d1110a351a02bc34300ad147662c851d18c92146057885092970d8c0a8820b070e1f1c30d85c90aea16cc35249499cda36624a2cc03098a2fc24a1cbe3098a2f7249fc8450a9a36b42628da891cf36d46028bdb17562fc422088e691bb36d46968d0f1a522374693493d88822f3a49dcb930ade2f8a011cdb517de2eec0118c008757141c296891b0756211c13088a3170a3c4c5c949358c3615d2497c261172d24ae42490f3122609845ca83490e861d1433785fd1bfa4eca489c261170523566da892912262f6446a8bae924736d4491892984c22e32491c91312372f3c4598b8892270eac424826121e639b45ca490f92562f02486c43b08823642484c5030a0a31b2481cd611a2a0e946ae49019a8215bc6e748fd887611046d648f79a2615bc6af48f19a6e15bc6df48e79416153a46ece6d22660eaa46cccb9193a15bc65848d585d219fc48848cf95262a544628a9c8f0310f43c048cb8c7e40ba45ac8850d620bac7d646098a5610cc30443a788660e9c3f8489b9a9e343c2b98d5091071cac3b882f090f707340ff4877803e004c0944873910a2ed2435c151041613c4082869e8df73e840758fd485e31cac3b782f08213042412842f197e629e45e286fb14f21cac178886b0319199617185c90b660d9430c9111009a082c0a986f5071a481434f8e150cca157419d819090d71d840138bf917be15bc5c742f185e22f1437d8a7885e306340c58bc510d60dc42968a790e561db443b884711461d54313861b0aea05441b2873305e217241059111071a09d4026920504a64a9c405c0390cd3112432d42f190ee211c451941b10a61e3c3a6880b21f20984334887305e1202e4058d3c90ef21145e94873906a3442435c72b0ec22fe2428c0b5005d20f630f860f032120d617c81a704e620d477a483b82a60be40d3827322ba20d63758e1b2672083408a802e80ef0d0c03b428f821e0a3a377c515261a21fc3de86ef11424c6a334ccc104c23292331c2d10cd2198a190c59d064120ce95e913511b920be1a6815e905717f497f432186424872414c20b0ca2195c952822f0aee06e2412cf950fed206e283854f2266494a405c56f1b891ffe3db90ea85e334fc69e86b105e11e4629787910fb51cae5fb8a7901821cac3ff8bd306921da45fc837104c22e3c4058b4710361ed4403839716c21bec30e802724b22cac5da8de905d2027c8ce8ba2903743bc68e8bde90171bec1b887ff17a605fc5958b610dea2f7c5d1853723961d543138775249e2fd48038bb48fff202c5a3826316f209845c7876917f214ec5b09259176a0c4c3ff480b8ed22fe41b8817f16564c3443f87b50f7a228c45087d517be14dc92486ef0fff1dd45fa47ed8c6221cc3d747c78e6e46121dcc15106c602ec9578341077208d23d9c1a721d11b06360883d0e7d181e303832190d61eba001c0030641004600180108f5f000c4144767800620ea3b1c003241d1cfe001882a8e7b083415f472b978a1de4060471fa852488a37ac38d02a618741ae820b1b66467464c88bb0172157487d88c28b570d7477381a702424712289c77f0f5e03e2060cbf30a26030453c85ab17ee141c5e2834904c22e3c5ef852b08761c5c423885311461e3c37a86fb84c62de237ac38d06c609d43618ba317f20dc438983970ea6189c17382e90d562d849348bb48ddb09e42e146c384160e340a987350a8a1d941c2863f10a20d04890866905a21b8a13ac20b06c60e340a98db319324d4c2ae82571186045487d827509ee4f4235fd2d706be09cc17d924312c20dcc322867b8b86308a2e6ceb324260be431a45bd81764c422d5c18d0a27144c5f94573a61220943f845718a562f7a289c51317ee030453c857117be4a2438b85bd16f1144e3b58bf714f22e3c2898bf88ae305f459545138a0e144a2b7c43b09b50306060818a8a7314e43a1456d80060d4c1be85070a9e1c4c423884921de228c8798d1d1c7e50dc3a2865f0b821674300872a8ad3362c424450b8c4e00a2211d2c10dd619bc0b092830e7d0306060876b17f103060c38a790182108c6ee80051ac631ec2858d3b04160e040138db70a22377c44a883f0eee376a285c50b18f5108e060818714f2108c1058381004e15a45a38ddf108e237438b8daa8ad3009c1c0820b18fa36e46ef88471089144e4598bde818303045f9450b892a370a211ca7917ee2d1c5c78ebd0845030653c80c107022fdc5a38b7906a6108c6ef873d066a2ed41ce884e8847211c38b8bde81832e3c53c877706f603045fa8bf7168e141c90080c9066e1f0474186ed21e6108a060ccff276e030462644e18b2223ba21fc62f086642fa0a5c35d034e09cc2e641098212052a18ec5070639100e28381bf101648c21e2d015226623a20a5c07302950c16182807e874b10cc31793e48747201c4238895072e236c37d88f8863b494c899903682b70df4398814f21de228c0ad87fc863309cc17c92f886270d2478990e728d1) (ReplayFast.packedGroup 6 0x1a5e1b181610252013c46e8235065e05ea343c43b19a1039e2a3818b0256162425b85250e66150c1b1815108a2391c26684ff126a112423b868702ce02bc04b828307f616042218697005e039c086827928251a5e2a8884b0f1219bc2d985470316150c34b84b50d56196c2ef86ff18051a5e0388f7b0d2e177c32d46978aa2212c6018bcd177a2eac3c482e90e091626292873306c605440a1813b028205cc24e889b122600541fd858904fe4bca095c5250b66151c0c583630256059c3b689350b42003c5b445a1815e02d419985250e66150c1b1815108a24dc434886970d0e13c414185d703221b7c1c6820b0b424bca095c5250b66151c0c5836302a205844a4812b126a45042788877001e251446e831124561ab2278c7330a8611449b886910d0e13fc2eb86df038e3dec1fc8eda825725242a3818b06c604ac4a584f1071a21aa4a5c5250e66150c0a8802508b20e3c27f870707f6183c2ba44f18a8e062c2a1894906c604ac46e817b065e13c2095d371129604aa4a4c1610b66151c0c58143027605040b8894d122625243b6800f06162514356c6ad1f1525362a3818b02e6050409d814311370544723825b11361a7a434c8690681240e1058177255e02ec291854306c605443dd8459020a48241c7870d095a0d042eb80610322188411a47bb84164abc1b184f08cdb187497f45b38f7616cc957866d0a8e062c405802711bb21dc94f88dc9017150c0bd832f261d1eee33685470b664abc0c5813b02521d7e02785bc8cdb151c2d98271255e02ec291818b0a8605442288e47022e199432084b7099a11dc01a84ff07ee0a1433686ab0ebe0da41b8837b02f6170c6958d2d1a1e19e4166475f8a5a1d4c3af88ac8cdb05442a185230e1a12d41dd807102f60cb4197866d0322188477c464182a2151c0c585430a46114438680bb1c8e4abc08b866504e24dc434885d70c821dea386d2a10675190622886410ea119960a081710666188e12d889284e34abc05d818b0c460b8c36088770f7609c4332870d09aa202a386cf791ef61c34894480b8a86202a138c2e30c46150c138870710174bfc25747bba55e062c36082e30c4602ec09d88ab04611b061718733255e148c2a1815108a2391c23b84ff07ee0fd41998285038e0eec34845b38b6614142838bd90a8e062c48185b30a0a141c5ec86c108a2151c0c5854306c625342a3818b0a861eec0bd8f7b02a21b0428f84510e6613fc2d9850506c624d44058fab0b02175c1fd8691015e3b3a405c38d06d24dc425b84430aa2214c3c78bbf127643445ce47bb82a21b0428f85470316150c228873309fe16cc2828e4702ee026c1fd860f041e4a8440580e100e21a4425a84b70d56110c2a888470f762efa2d9c6c11c8e151c0c585b302e20ccc05785472356246e224828a920704ec0a181510d82391c0a0825b02e60d8c0b88333015e027427d83411137118c49a46a588a2150c34884b5096e1aac70945b38a8e062c2a185b302f60e341b486c108a214b435284cd095e1aac48d87528d4b1a9436085470316150c2d9817b071a0da47bd852d1206243444d854f108e212445190f312a622cc695883f1a59240e2288903095e1aaca0d891b915a2084422891a8d4b1b0422885470316150c1b186a5129b133409584af1297187c30785a88d4b1b042a3818b0a8616cc0bd838d06d23dec29689350d0e1a94486854f108e228c3a989530d5622cc9b88d2b1a2e12dc94846a588a21a94481936b095d240e29684b70a9a211c42988a30f1e25344598b9321a22e0a2d9c547031605dc36084510a5a150c48185b312461a4425a86a5096e1aac44d854d2896212469690f3107e133469549238a3e11440a8807101c2026c01a84fe8b67391c28f84510a860d8c0a8820b01b603642e182852412043419c82790b66160449184cd00321c1c257492382a2147c228833909fe1b7c07384b49207151c0c581770d82391c28f84510a86054439984ff01360fec307820f2542202c07080710d4a243a405c0db0b92202c12946c18d822366281850517a123560a0813b04b6240a42cc0b506651b064aa88590dd2151c0c584850d820e3410588d9028605043d6890311aa4e82481c13b06c60ccc09480af02ce139c04e48d9890a216437489550d82151c0c5838d12ba211c451854302f6257c00b80b504160d8c0a884f1222208b40b3822709ca2564366938691ab082c4a546c192ba21248798847114614b446c892306e2506c46a89030eaa170415983490e8a23e4130859d0be2197c4d886c092bf151c0c581770a5a170c4af820b12c61aac36686c91b121d3a4b1c4590a8625664ac84b492bf151c0c581770b86116429685430b36257c4ac84b50d561d4c1bb8bac92bf11642a189590d49257642287f7179d25668fc85a522411a9625a86a5095925563b688588b67150c06c85b30b85252605a893f808e22fa489c129005e02bc45f48dda06604a242cc54710b21dea46cc8dd113615bc4a48d9490b321642a3818b1062243a42cc5470316255442c88d891ab2354489466d88ae19b246cc923122521662a3818b12aa2164356852d127e0dc41cb834311b121662a3800f03151a9625b86ab1475003e49a80d30a4a1ccc2a18151001e18ce01285b388b22162007c9350a4a150c0a8861b12b20cbc107820d07f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x89c46e8543041608d433686210c2216a425a4227899a1a420efc90311b907760a884d507860fdc142417782e2062a082d2af0a8e062c76a811502ee058c0ef810482c74abc08a8226820b151c0c5854302e205dc2de81dd1135003e2a3818b001e124c0828ed5255e058c0efc2e3115616f20b1c5470ef6151c0c58543020a02ec007849325ae1994957852306c61efc0b1817b065e239c449864503be0eec4ab861107ea10620efc105255e003c05d81630a8e062c2a1849325ae19940bd832f112619141b1860b1ef608b40d3808700f2077c33684b482c7003c08285470316124c0bb8163044f4b5c95780bb06c60544038825b1292187411a41638a8e062c0078493020a4b5c0bb8543017619940b181dda55e02ec1b1815103660a5411392f30b524bfc25a41638b7a0412087d2af01764b12082c1050a8e062c0b181dd1ef6043c21d844111fa1a1c4a1849a821f151c0c5810502c615f42a187bb001e124c08780b50c16077444d89350d321a240bd83691ef602bc017860f065a069c14f833d077611242f686df22fe24ec5b4433d89621aac19e8943128a15bc6988868867b1544423833d07564d22196c9350d12062c2a1817b065e18cc1dd832c8c67062c2a1817b065e12c440890e88c1f151c0c581630afa1eec0078493021e02d40ee889b126a1a247bd80af005e183c30fc06b08923f1c79783e31fa9183e2a384b10dbe11242e58fc71fae0f847ea41dd8afa058c2a3818b001e124c08780af016a00bc2a187bb02a205dc0388065096212b427b845703ba24d434c860f08921b7c2e583d68c1f09cc36d86e68afb058c2a3810509a9126e6b893fb1b5111b69488cba8757090c6648ac92522327a19ec33d04c232b219ecd9b019a34ba196c83d21d107762a3877b02c7151c0c5800f0926043c05780b5005e150c3dd816102ca0d8c0b181dd0892110c385807100ca15f42a541dd820a003c3dd810f02ca05842a3818b092602bc05a802f02c636d42a1860b02d205640ee8071096248bc35588690c6507760828363001e1eec087816502c2151c0c58493015e02d401781630a8605640bd832d067a069c0d987990a8e062c2a1860b1ef607740bd8369065e36d43df802f0886021c03c83bb12ae0eac43487130d56189c93f85fa8757151c496818a867b0abc38e82a682c71efc347874b0c3e183c41e822b0b520eec15687290961043e34b810f117e226a087c1050a8e1a5c320818b0a861eec00784930236182c0b1810f06c605443888177121e252c25b886b0aa221244168db5066a0cf4107820d04b60fec03784ff0896126c17283ab125e36846d28da70cee11b2487c9351156186c11846418a8e062c3dd800f09261a5c38881770c82226a435c43b0882243447e86871286517c6d7464182a2151c39989350c820a64344869900e2019437384b10b9611241eb47118d2e226c2a3818b0a861eec0bd832f001e124c0828363126a22ac1164697820a151c0c5800f0eda1a5c25b84430aa236d414082750e221c6e4978bcc8e2324ac487470b82f60cb438d872905551a5e1b1869702ce13942a3818b001e04143dd876d0a8612b425787110e1521a643589128e2301c436491688e17150c1b1816709ca12bc3558db5092605640bd832d06d21c2c489892c8e170d8c0d893390e160aba34bc697096e003c3dd81050a8e062c3b685430926046c305816902b221a46da8281121e110c2a88db512551a5e2a3818b0a861eec00787bf0d2e05dc4a68071096212b436484f702a21c444a9833525e21b9a4a9c36302a2252a4a6c5470316003c249811b0d2e05dc1b1815104b6252e116894980c24cfa496c1690c6718cc8964697801e1eec2a3818b0a8605ec1978363045a069c34b86570465244e2968e1112b9239e19792ce8f77151c0c5800f092605040b985b30f76190444dc5470ef51eee2a3818b0b6605c4007849306c61eec2a3818b0b6605c40a092111235152e93b84310a9642021d5cdb5121e0eac011486b86e221623ddc16709ce1a7c0d887ba90d324bc896485986f651123ddc22d066a4fb4375469f82820ccc12d809c8c83054445f811b126a096c14c869e8b6702bc42c41058a8e003c9c2816d0ef5034e283850517b1003e0ac8547031605a42d98641001e44b495780bb125e0e343dd810501a51b065de82e91755190600792af017616cc2a3818b0a86391c36081170c82199425b84cd0c16110c2a8884921e624bc6ad8da524ca369a383ce6d17e11ab6272845913f11a5e043828a8d0f10ec2208db081a7082c1b1815110d1003e2a3800f0ef6034c00785b3099a1622069c547001e034c3bd46338a8624bc305c38d1259034e2d9800f01a6162647382d38a562f9a094c36302ce04a4027804722ee237414540d38a8e034c0c5412b86c6054409d814102e605c419982d304b602bc9a240d38a3e11442a1836301a6039c9b886910e0e11f40b091111246464c0bd40e79c8e0d8c09d81410666096c057823281a711449518e470a860d8c0a886570ca6182c8fb838f028205cc0b8833304b602bc116828b2432089c0f984630e59003e09584b70b66039c3b685470316003c343855110a61e3c0a885430e66149449a80d30c660c44418858906c61d2434b8167015e0fec27f849b1afe0cd419782df198e32e466f943f21a1) (ReplayFast.packedGroup 6 0x23f40d584d520d1040e00780e90622150408183852069040e00781dd061603a418883910e6a0d8c0a886ab020623f42a888470fe609843ac8b93041644841a081bd04da4efc6ba8d811af2352c3048d8c8623077400783910a821cd41b1816d07f23e4c36c8f7b028618dc31d864d0c7e4a7c0d58093a5b20b8419a8093046506ae1b18311084621441418e5308ae06ac0c84423846208cc0f3887887f303a40ee86a3001e0c2c1fc90dd0ca21934094893d19b241c2094d0dd0ca215041c2852301764abc09488dd027622621fcc3910e6a0d8c0a886ab020636d449e8551108e212442588530fe643cc3c4878f0e021c0c2ef875901c2082c8908341037a09b41fc93bf1192360a1fcc83f069219dca348d4881c305b41c885410e6a18d49d992e3040220dc892820f0bf60fe407093a282071b5436783910e6a02ec9578027020623741068899073e129c0238f8a821f0544087916f0dcd0f0e1a4852b0789077600781dd07730e442a083631f261b647bd883b0286106c13841dd81d2003c0b6827509260e442a083630c6a077486e86370c7619341968851224a484c9d9432d846608c410681b303620644199825b073e115c93741dd801e03a413a816d09260e442a38759065a02bc05a85b310a20e7c0b0912500e207749d9432d8daa1b3c39a836302a245bc41b86e7041e4ad2081c227077103a600781030a820d8c07482e7053e2eb47c986d91ef64b640a182e1066a024c0b6823281d3040c5e4832d0d46003c1c885410e6a03a404f80af017602d42d9890d073e15440638161109a212c3d2878901f21c0435590dd0ca2024c14190c51ff64044827849923ce42c2074c00f02da0e441b1911101d24abc486855110961e2438086ab21ba1944837823304620c2c188833503ce4c62074c8dd11323dec46a830b008e3e447e180e91e890cb61968d571b4619fc6ce432da3be356433b8d528207040c6da800f121a154442490f3065a0b9c0b68bcb16b2069c21190e8865b040c486855110961e244238823001e09d41968bcb17822efc5e18b870a56033433b842d26161c02196c16d04ea124c2a08d931a56365c29580cd085a189c7c990dd0c6a33148c688e310a221b4892921283bb05b42a08ee70b9a21b494c416d8c1a185c41b864921b9040e05d861d231a2d62073d2fd0969003e0078a8107860cb42a3876d126a040c0c584b70eda0d8c29281510c361684073911109e1040e1e1832d02da391c2d48103001e24d4310852d03ba141457e8ad515f22a5c87c834306360bbc4038107084238aa0eec3711c4248c428e88530c4e1e3c30886230c5e077492792050b911886081800f0c4214145394621865a0f0c0b68e4708a216a4081800f1c4228ec429861b0f1e29cc31086110c460e947bd814303ba036406d85c3050a23bc086463384fe160c0f1432d87861db400781df0659184656b90f91605147651d8e2105661ac428e8adb068610f2196c5470316003c0818afb1c42214c3c7884711460f0c30888310659188e57490f915a118861b8829f0d620e5c1a18ada8c2316a4007810307861ccc2498afb14761aac1b181510c224a443108f7b0712050c87e8ef504e23e04037825a8c4314b45708ae515c60e9c13a8ac48c232bf45818275074a2b322d4c00f14e10f0e0078a810a8e0f0c0c5443d86e2211c7128852878716a401a889b0206003c1b181510a8610f4228851f1c8e133495183c308f61aac08b9371095605040b9825b22d20d042c1827e887b003c53f843d0b52226c0078103205a0d8c1a486210c221b347bd92a3028648bc1c7940709ca01c40df88510bfa1ab4118804f02cd18460078103205a16a421e834906e214b4a03802109361842310c34906e214b41b184b7147606fc01086ab0bfa0b9c24d86111ef6050c50882e100de0cd413c885104651846572878715a1126e1748a6c887b151c0c5800f0b5214b4081902d15de10f42a7884921e60da4228889b099a147c57b8ad3069e1d0c337847d0e8a17f41b192a302c2444424d45a9801e16a454043ad96162bfc1d684c30c4515f62be8a9e8b533394081889b270a003c2a385a90c42112430846218b52003c08186211135184681694070c222c2c57f83ad0c4710f48474621a05a12dc53f86119c422124879931b267a19bc2fe8dfd14cd16a644d852d02064e140078af315de1e0442388a30b51183e17d88d28b532bc43f88275158d15f656784951609126e5778af110b22b1c219888a878714b481683c3283622b441083ab0a9d0f0e2968aef15be2bc41bb8e11206d0eae8df8a7286d32bcc57b8e6d15a50cf6588867f15b50cb619681dd0fe229d2197c5b30315077e0ef8a76865b14b45798af515de2bc41d38ac6853f2344466427184e60b92081c5470206062a113c6210c220642082c623005d040e05d8105255e202c081875f0cc9077e2628a7c83bb2b0c87c8acc82ef141c2818b0a820b151c08282710a8e062c0ee822700e2151c9578177020a009c8b488dd0d9247b20eec2270a8e04140c580710a8e4abc0bb8543006a07740ef91690bae4dc20efc1df255d089e2a38227031508d601380e2844f151c9578177020a02ec1b18543046a013c14f889b044e1ab438784b4853f150c34886ad09590a5636d86d312ad08d62a392af02ee041405d83631136)) (q (ReplayFast.packedGroup 6 0x187c2bc852080471ab404f800f0ee21dac2fb857f0a8e008c02286c90b9a05f40b0807b090a110c040806b00d2144c03e46c9801e15fc01186c7808a46aa011c09f1b6a110ca1189450a4214b401187910a9e4f1c424817d0f6e37a419746ad801e1dc46da876b0afe110c37d89450a4222cc4a1469f81721a3a34bd3a309ee12aa04ec39906b216cc0c3820d013a150c88384fb274648b22c7cf7b030e21440b0813d827a163a347c0b3017616ca2dfc28b017616fa03ed06921524124807807d1fe9037636980dc8d0f1934100466d84b61d6a2a0cd130a823162289d3c71286251406585128257449c095822e804b009400b929f073d19ae4ad8f5e8ccb4794255464180de0194100463b835207f231bc20b06b2487c893463580c2104a311d11f04160804101824f039a06a4461833b24120642310cbab12ca2e62308cb5316d222cc5ae460982e2061a2fbc39d001d17360c3839926e905560aa916c8b7f0a2c05c80b30b67061c1cc839e8b63069c96091068b53061c0b893708b43150c0bd81410b4208042d2c1fd035202022d0c54303ca47e4255447180ca11c22bfc777001d15e606480cd168515062978f150fb514862618b8c8a3b08cc2d8822c844f1f1c11344f789ee19ac1a044f98a0e141469944f18bd24b8a272c0cd019231d226fc34f069a309a26dc3ed07c23d2a254c3b10659129e89a92bc8073095401c865a887b0d2421e449989ca3b82241c145027a0382216c35d034e0be48c69317081110761078190883729ac24a8a6488130d7477743f98c9247ec45c823280eb1144255807523ed0ee626f88e8875b37546ec88851b050da69488c24867b1484368432f8986132461a432d8a560fc4219842a85873ffc26288548573114426692a2850710dc54341b38a8210220d8cc5718b6136c62741ab98ea322426d8c5282db359c6ec8de5188905966b28dd71bca310a0b1c78723fe310a095c04d2385041656c8104825311043c8411586920d1c622410f97b62eac2cb8b32820b0cf4584400f801e4f32070c105016600ba05ac8c114ed024e82482b920d1003e2a3818b0a8e003c08781510e6a1504228851f09fe0d8c1c8816d01263b54961903b015e02d41fd4093801e043c2a383f902c61b643558541072205b43b081510e6a114428f84ff1c8e024c09580e101d20c2c25b939f022a1c3441b81db154e0cbc55841159c8e0d8c0a88129022a112410580db04a6196c01c822e82c715040a8873508a2147c27f8e470dae026c095410f8a8e062c0b2854709aa003c0b281b102c606ac0b680930ec2151c3ac810f036621b433441b384ea1d8444c8f8103be151c224939f075a29f453b86771ed106ae13a8493077205b41c885410e6a0d8c86e863b0c6e193419681610506214422b9125032217340d9830f0dd643a20b1c09302ca077c007876103621a8c53e8ad902c606ac35586d9094603a418590650e021d64444888f20fa43cc410836911f2154420e8b0483571d84351816d11320e442a0873506c60e1486e929f11ba18ec31b86510c9a4abc16181ab05c20b7c037841b066a1d6a161c0e9061618d4837903d201241fc16185be82c71d84351842d0db2058a216c0e9061641da211d3ad14e10cbe2bf8ab28363024c007854702ca077c0c58363027616cc0a0816d036208cc118804f04b506c60b681430b6604ec3b0832f09ca139c3d6869f03621354351814301d20c2c0a08423095241847e090770eb22b6483a8429160506c60d8918d0d95108e2a090dd23f612aa1fcc4f9099a1b1c2a08451095601d40a887350a3e13fc723832f050a026c095818a865f0d8c1978166862314bc9e041dda12e41047a5848320b1058e0b184b08127024c0b2c765001d058e86e85a51131024e0078761012504562fb92a88127151c049818a81d3077407440e18a82054439a84510a3e13fc723812b013605c436b86910daa3f9a049c363001e1504049839101c2054439a84510a3e13fc72381150256026c36b83fb0db215e497991d924b61202095c16d07220d8c44c839f0b660834119412986c611440a88923253e026c0b884b5270e4bcc1fd4115801e024c07081510e6a1504228851f09fe391c013870d07ee1b5c9cf86d9106e0c2c0ed940881d30a7c5d640e182a2003c39a854108a2147c27f83630a8e4b0c81d818b015e0e4447a8097016b4bcc9b384808127151c0c5812901d24ee4049800f02da0e4409480e9277204546da84b70a821cd41b18151128614ac21d87f7108e208c09580e10416444431f838504120d0405a85b31f26031c2e1925b02ca116499784ad07de515a070c94304c210ec35180e120de2e4c26283111a7103862a086590ca23e4c07090dc825705b41c885410e6a0c2c7c986d91ef6050c31b863b0c9a0e3c0d5412981d24ee42a3818b04ea40d42628928822b009c95780e9096e003c2a3818b021e237409488990ebe04aa087c18b0722187495780bb0e6a4b5c08a86651132058c25886cf0daa043a0eec29f07f1040e0a2813d005d03a62a3818b01d20774049810287f32ee41778b988127003c14f82e70a820d8c0b683f917723e4c36c8f7b0286024a1fcc2ef173e2e841e18ba8862319e433b8ba08207077400783910a821cd42a3831102da040c7c986d91ef6050c31b863b0ca2193431f8129253e) (ReplayFast.packedGroup 6 0x3c0be800f003a203c2ea835904161924117888d0c9a19441fc81d38886152a0e8c38104160d641a086491175073e13d81d709c106c60ea880e82cb154442487b702ca25945dc41ab96322d9c7ff8b5e833b3efc0758f8882c72d941758b5682af1dac007410f8c964d0c94c401d801e1dc43b5801d00561842073cb6716d22c644198b5a81cb3efc0778f3e80fb15443d380f880471b6c170401d803a11c400e80e3003a05c4007817d0a8617dc2a3857f0046076c3b8876b19c211441ac807d0a3618743869161253e19b4037807103f647c494c81a7096e1aac14a84430aa2211c42488a321e60394296893b0e9e22145c2862f176103965998c0517564434601407d803a05c4007817d0bee151c0ed8ce107320d64072929f1f02470c03e40e5801e05f42a3857f0bee00740118771185605c42a181db0ed6027422191c300da47c494c84b70d560a142a885b1108e212445187b7021e24eca258885170901b603883bf22e20802011c01d001e17dc2bf8547004601b411a818680db0d6430e88bb19c20394036916103b64a7c336806f0c82386c34382e106760672072c4d510ae18748b0876b06b2038c2a1929f0cda01c432080c9896212b42f280bf88ae1b7a011c035003a17dc007854719c2008c07181db06b201b47c0839902fa470c94f807d80f21904100825b03a21d6c3e3859080f3194c2f28541046501b6036817101324d3c0f086530401008e00787710ed615fc00e85f7013a038c0be91c3253e049401181a70dd6441a011c44300fa1624290856f1285007600780e50c3a45843b8876b0046146c03c83990afe0e4c10b85470d3e02048c6801d00ce01ac1cf80bf096e105420c842f09de1544073884710921aac87790f3036102fe035806900ce02fc2588527247e1aac2178651019208948298fcf1fbe46d47de414588a2055c05f808081cb01e4011800f0bee15fc2a380e50ee23dec228839906b205140c3851f1c8e02040e7935705b613c41708335052a499c306848102c208ca0a2cf7b028a210c8d2818681cb01e403d8023001e0e642fb857f06b2151c3b5877102c612dc0e985cd0a3e391c040806900d613c4072817d093e110c2248551108e212442690ef21e61e941b4811f03560a2430f938f0efe34921b4c167013e03e414481a70812194c0fe428983560a2430f40e58a3e11440bd84b50d560a14240811f08861544423884921de228c87980e506d10a167d591d90bca23820e9c0230a8e003c2bf85f700f2058c25b87710ed60d6403388432356488c72381a9045a110c3758551108e212445188230f6e43cc0e98331050a24044a888850ade348a142cdbd0b2e359a0e9cc2b075a169460e41638ee211441cc816301020074033806900d602fc2d984f10962138c23d8479023e47620b1c4511c8e06a402281870462194c2d04157808e11ea05fc06700d647c203cc00f073217dc2a38079017e3dec30e81db22c2120c0b186db0a823be40c340bf80f2003c2a3869f00f2151c007857f0bee008c05f8651067619647598201085e187445d809d03b61dc43b5839906b208cc19a820d073e055c25b8551030e211c42492af050a43bc879847703a6255c7db86ab036306ac112852f0c3d06ae3ed81ab0362499463b856f1915055e1df800f073215fc1ac8f2502ae47c425885270d56032606482258d1e141c5ca40c983ca1e4406485071d0613246f340bf801e151c2df80798046003c1cc85f70afe0d642a380bf0ee2246c0a282250b1e073c17084a300f1089601a81db044a07448fc91f1096213cc369841d05a108960ed935705c208040fd868705b647643298225033a519c2fd4145828a163a347c54f108e228c1b441e5969e05b62b78b4282af0efc22881e500e6055c255915702da138c2c191530d4211f205fc547089202fa30fcc55189e49946294369967238fc5cb40e58fb62aaca258c8b18b6499464440bf801e0a2c3b8876b004611442bf8547017e173428f817d02c211ec25b84430aa2034c42390ef01ca1e445c5829d17090396a2181aa817f003c14585f7013a47040ed87710ed600d401183990afe0d641b480bf041a0d040728eb30ca61eca072cc2b0886027c072926708fe12dc2a888471092208c3db861f163a37a45ca461f875a37a44178ba8875b2c9c592930916650da6228851f02c202bc23d8481093a025c1fd840924ce4bca04ec0130352104c9ff81fa8047003c2a3836900463dec30f8187255e1a7c30e918d10ee4842011c61f06d2008c00785f70afe151c34f84d50c3a19648b0918d075a020404e8877255d187e1b4800f0ed615fc00785470d3e13547928521128615bc4a245a5983e20fc60c4541866a083c16f86d30321037622b80dc82db150c0b643ad80d60efc2d243698046151c224416d8276096c34b416385c20b7c13c81cf01c1008e011857f0a8e135203ecdb50aa2211c42488a30f6e43cc0b1807d24ca0eb40b68de506d1058e0b288f111ee058c480451396720a260658b8a80fb30a45d592911a8a351c2b98d0c8047003c2a380230c3a4584347861d0829008e356809f001e1dc46da876b073217dc2bf83590a8e008c7bd858f030e073c0a2816109e20b6c9ab82e1052a0cd4933860d045e01f403d803708861bf428985411fea4314144906880fb151c03c84432846))) (q (q (ReplayFast.packedGroup 6 0x1d0453f824f1d42233a03cc45102a6170c1a0827d02aa4e94947406fa8b6077c53e80b525222b6457592db150900a634f885a802f003c3b58047003a151c02a8017005201e4234806e80f301541c0835904161f1c0dc406f87022a049cd8a651d423bac0ea91bd0c6d00a61c0835904161f1c0f04017801e011c2d6800f003a011c03780c700aa1dc43b587770702082c1ac84f700f2150c06c80db02fa04ac32486530c2e183401487ad002e066203cd02d14fe2a04467837d07560c42037c0550ee21dac1c0820b06b2473440786390c920744893822f00de08ec03f406f841608bc026862700de08949c893a080df40b4540852d0756153c4b2884915d6362c542406d82861b641924069a70a061a023c00f003a1dac0238a6b02ee2a02023c00f008e0e742a1817d07061ddc1ac854700d2161c0a18f7b00de043a034c00f06b2007403487710ed6011c0be8289073a01e4a2d81c3246202640b88f810d4a01c48b88081045601b204cc01d001e150c034817d28b60a241ac87710ed6011c1ce80790386384c355923107061ddc2a3817b00da05042a181a705b6129404c91570bca3acc1b48286813307740fd4079a8b62c545478b070a56153442490f30529011e023801d001e1dc43b58a8100f2141c2be4079803a003c3bb93e30ee21dac0238a8100f250bc2a688471092228c87982eb01320df419b809d092a09141be814f0e620dfc3b8839d109e09b43fe8b05069e2b5a04ecacd159e49945614099953a2a4c9328a9e80f3011c007876b0eee1dc400e8a6b14fe2a040ab88ce808f151c00783590eee0e0c2a1817d008e0e740378f7b028600743b8876b1502516c9f1810f05c21aaca2582cd159a2b3c33c8ac280df3dec0a1854302a600d423880251f0201e48fc806f2532096c168407983b60b8414282010d0e1b6c0a3859100f20cec45c866c80db2a943178aac808f02642fb801d001e01a43b5817d1502070ca2d804702e21a941df806d00e20772023c00f0706150c0be85f706b20074a2d87710eee1dac54081c30512384c9188035004a054c1c98217090a05ec0a080e122ae160c2bb85e504fe1a841a0825b006202740d49223008e08c430e86571602000413587e70f9606844ca818f02ca428a070d45b0ed61ddc0ee8201013a19640708b011162048a0eed223010206a49ac863a824700d42e083590726085c100809d0ca6048c12d834108c609fc0ee85850cba167c2f887af0fd209aa16dc54308a216a403a84ab22e21682144c00f003a1ddc9f141c386ee0a220bbca6502af125453a412586aa0f1204cc01d14cd01a600e8a67024a003c3b8877706b2151c1ce818702ae4d740d381871d6607f4034809902ee4f249bf82730b1e0a9c883820d0c8905de0d38eb306d207f4034801b015e16c20abc547024a0074007877703be1dc40bb8157285e15344258789108e228c1c9821715021a8c53e8ad9059a0bac16d85df0cb2194c38284d503864314850826b0b3e0ffc2db87e685b70074007877102ee1ddc0ef8157150229f456c82cd0d561a8c2a3839d09aa0b6a175d23124ba0dec54842db8de2434a092c00f003a0e0c01287710eee0d642a3839d02fa0bac32984d505b646342048e071a0a0492175c7770a8e135417542cda8960b3456742eb82fa0e743b8877705d60b6c0d38eb300d202041b4c0470dd64cca16dc1df05b50bae0ef839d02fa07f40d382db8d4629f405a808915b23ff2068cacd01a22c0a14ad2150ffd0a261bd8ac4850f02040339298850b1b4c93041ab83562d9205fc0bf096109ee2728d350196314a116c5e90321026604c91d3045908ae1818eb2839f2ec45f1888517cd05961438fec82c707540e7858d06810076007801d0416151c0b1861d224e22ec77c816503d702e41c0820b06b2338434f81870dda0d020b2c163001e00742a3861d224e02e41058ef906b208bc1c0839d0d3e061c03f8165049e103c2b391750c4620a20b2c163001e007410585470afe055c30e8ef907020d64117912701720e74670869f00fe061c27b88bb0b8605549048771274a4a3c61b80290c4e44642ae838f223e12dc0b2843b03a7333c2368cd082cb30dc2a88165109243cc0d54163801e007402a820b06b20e040b187c70a8e0e7403f81b903c24e6c0e9824f03921d0431b41d38a8e003c00e816300aa082c1ac83810f8e07840dc80290c9219443269127237a489403881d283c30e041ac91cd101e16540ea858e83730e740be8f7b028604ac2c8802383ae008a0b1c00f003a0e041058359073a01fc0f08163239a00a43a0939b00de449c116863703d607340f48657127a45a42a5416383c20074007839d00fe0154105835903a2058c9cd918704fe15ec324864d224e08bc8de86410371058e2a3800f0afe00740ab862703c224f40c3839d00fe0e041058359101e1dc432486510c72449c117840f01ca034c3108163044b082c0e585db10a2482411041e1801e0d6400e805504160e041ce807f09ee055c2bf854302fa07848e6802901b603640b881990256185c3068653002f08948e191550456005c2098632844b036c1c0820b06b245dc11285c30c6e482470a8190844b005c0d486328257082c1ac812a83330e04105835906821cdc45d861726d2066425a41e1801e05f41ac801d04160784324812a83c3) (ReplayFast.packedGroup 6 0x47e412a40fb97622f041768be281c303845c340a9815202940518b1a8153298c0548a68802303ec00841dd8cf20bbc0ee43ff82fe2cda1fcc17f14c90efe5fb83a3980a14d45dd43a18a0e4cf21c1c5df0ca60e0a106c73106f6512c40186b50d72083212dc211005d00761c4836302a6082c00e41c786ba054c1c482fb04e6490c66582a925e64bc412d833f038d0e4615f860a862f0e440848898852b09cc14a42d5801e220a136c273023e40ec99482f904d90a5687987b7263906660e4881904aa0eb4109819884d717f4216420d8fba1cfa0e3c73d1d71070e13982f9272e0afc71840af8602072416a859b103211ac73c401d803a1f1c30b85910aba4c4a00ec20b07120d8c0a89111045e22ec057801d0682094406d88ee835308cc1188335041a06a415f82de837338bc628934118c90266294852b1b8d003e04c800f177e005c07fca7304c62dca07cc34906e214b4a2f88bd0746202445190f30742506a04ec1c728d1003e04c81b90ed602645ed800f02fa14b400b809916e629cc9438b24801f1dac04c8bdb0132005c3b8800f047214b448f8b4117b22dcc2b68a728133026404e40c5978229c44028bca813b005c06280f90ec21d943b5840f0a5629d404e8bc081f3031407c80ff062e14ac135881b10a61e3c23b834504c6220453f8a6f05da1db453e40ff81f2031400b85050a8e2dbc5c0836b275e1ac45be8b510bd61db45bf8f05096e11240e140f9818a005c28280f9175a2f341ff837701fe50743b6812281f30efc00b80f902fa0a5429583f881f32dc45ba817d08d903161df8505001e06cc0a180c501f20c5c295826b10a61e3c231847784c62a02231c345275e098c44086ab05ce49ac533431784c629d207cc143002e0e342828a6917022dd442287310a5a4ebc1f8884710a61aac411878f08c6112c400831711020b9c9358b50818b0efc7bd80c7001e06cc00b847714e22f345e083ff16e2211405283f1108e21244268823103a1e9421580c5079a03e223bc3bf001e06cc00b817d052a14ac23683f98ee20fe2236c52b04d621243db8a6916364af43b88b7e88d31db45f142958a0a2f9c33a829488c7150c0bd84b5018e12a2227c1531ef6050c21fc22b049237aa219c6490da10ffe295852d1b350efe1df83ff167e005c5328263166d0ffe3b583bf169e14b400b8a65166e0ffc3b88b4c883b206c5b343bf801e0efc297876b0366232c3b080170132103e282854f01fe214c3c7840f10360d1460094691775103e5bf8b7d09222dba204cb7d1cb62cba1dfc3bf19c9100e3b68c04877f1ddc3b880170a5e0efc5408c0517020ffe220881a877f005c007852f0a0a0efc04c881b14fe218c5f243bf86fa14145348b7f16fa1104422941d108e212435890f316de20fc1df8e1887f314142a7881b10924f6459843bf85ee2db21d6c63d13e90ea61c391b6874b48ac61e439983b209521c1c9190ae90da6030801c86cb1ccc0a88367070e09cc1a08211131e14940eb81d50da20aec03786450c2615aa1a3c32b0ae90cee17d91e283130d542828188864b377c6e442eb8992152213ec52d11be1d3a007c00f04fa2e22143c143007d09f600b800f14e6097c5b9416386a60f12053c62f086e1c4a007c099001d01e65be84c516ed003e143800f002e01e2007c00f0eee003c053817d002e058c295826b108e43bc45188670fe21dac0f28aa082c714145a1816306f21e7c18841638a0a1e4412f8c4a814f005c143800f090a058c13e80cd014e2afc588879d1515029e53f80a714c509f65ba8b270f3a2f920b1c76b05b609f40b142db96ea097c53a42d1a4a62dd2166cb4d24a62cda121c8a3039d08fe2648b4a847b08f4121823f1f750b0e34e81210fc50a862648b92852b2c9c72d8b7485132e049448be6850f1dc4007423da09a08f47ed428586c620d213fc35d107509f61bd843e84db0d84483426b8a0a40da0edc4f503b5096e1508948848b12e442f423b866a13b2115c37f0bf108961a184de83f7005c44141eb841620620f0c3550f3507761a388f2819f12e406741db89ce11ea0e8c36526c5071e87388848043141c1a48020813311041d5400f8132003c0dccbcf087629ca04cc00f086611040dc80170131070e1a484028377494c5b841b9801e2efc2198bc083432ccc72d8b808333071c3248574831f35bc9298ce8822743cc47d40ff977e2f2c40d8b70801f003c07f8b88801f003c08980ff00f32dac5c58079172903fe00780ff02ef09741308a6882271d8407f800f02262e245ed8bcf04ba15bc55d41138226003c07f8165a75229aa089c00f0ec2044c07f41639502097c5c04113822614141d2815584ba2e02089c25d16e903fe5df815517962f04295881b001e2dc2053c72f029a0fc42958505058640dc423884910021edc8798de91ae620fc3ea80a701fe044c3388785089d05565df850517822e1c3b08bcd06f6222a087c10f14e104ae29683a882472eb43588bc8821f097c5b840e197260bb45c2409d84c62dd204ccacb04ba2af203cc52b103501be32288be809f06ec027804d117d011e022893e805307f48cc8200803b082c0b14017801e011c2a38017004e216c30e88bb03d6003c02385ad0a8e003c00e8047002e00a41ac820b0c3a08bc45d885b0172009c3b8876b0eee0e04540806f00f2)) (q (ReplayFast.packedGroup 6 0x17c4451882128361fdc32f86bb0fd90aa624181770a0e07ec71788a7115e43cc3c782610552299a207c26114d9102e10c87de87ff17f497043f19e7e3d0c1ee8f3a862b0c54192c32509b611b2192c3db07ce0fa47a743159ece3d7a189c40f22d1013e1b3852524aa013a162c74927050a7e2e581fe851b0ba4146419585de193a0c9c193032a1ff214ec5790a2509ae35e8bb884cf0dc44309220842f1ac45da415b90c248ea02cc30111ad000e001877900b1048e5c58b85053a29aa089cb7d0d5e2de2070cb2f0d5e2caa062cc010d5e2fda001c059018a03840018bbf00aa1dd45388769179a1dbc5e58bc902262cfc0bf8b231782028c95e853718161ed43de85fd1146228445d8f13221a2eb487e8b9a82271dbc5e58769179a2f2453885110226048c74180cb1781044e1058387064a099c5cd4003800601543ba876917b60dc43b78bd917ae044c5a0817f164a2f3c0ee8537173a0c4c5d7931f16b5044e5eb853b06262ebc92c811280071dd402a82c50816000c0ad8b6514ce09ac0ad8055058a102c001837114ce085c58c80a310fe302c31285fd11764cc210bc01d1669056e02a82c50816000c1b8820b02b6085c1358b4b177205fc59780a310fe302c14f85fd0f6509ae1b8826b02fe0c5418982ed0a6e21fc593431586e22ec45908537261a1bbc3ca426b84d62cf210bc37104164c7c92788190c4e031c97a8b43173e05fc59381dd17c5000e29d800307fe044e10583871bbe201c18a893080070dc41a485110416085c92c811314fa25045f18bb9086a032c1f892eb20aa4c6c99e86290bfa000c3d98ba68227496429d83490416241418984a917322ec498387b302261f02205c2c50a221da46018a8117ce102c5a7817f16664c343db87bd101222840e0910d177a2da498f8baa8817300c98389050f8243bc5d590f3100e4c6c99e89310cde17f41738e5916d10b163b4876f14fe30146008be5086a0dc41f882c5169a05fc598887f05da0bbc5dd8b67263e2ea2162cc0506e229fc16280cb0c4e41521ffcb6506262d5a18ac62504cf0d74133426b8a220dc4532831305da2444299910b10fe19bc33c82f104d62c5a162cc0518020b145dd925916cd0b1629d836f0d620bb47419249018e22a445782550fea1e3c0de8315058903860708b8914e609845df40e180b203845388b8717821da42b98bcc87f3128c5e6433186aa1c92070c059018a1dd407042a986921d143a18de10bfa19bc6fe849a81c303842528b5284d72cec4998b4481c30ffc1b8876f05520cc45ca8b93167229ac0bf8b1d0146077443f8c0b170609ac0704331881609840adc34906e229f4532817f14c60774536835d034e0cc44538809244251a42aa82f114de0b9c7bd827323ea056a154c3710a760fe45ca8b9314d61444482831317062e141ae81a704e60be4154866f2636225487790f117150fe61fc8511069209847218a7d107e37b43a2874314da29dc2fe866f22ca16aa252c26114cd102e3b783f887ff0ffc3b48b9687ff1da424143f984c229fa0adc1a7220e16c43fd86ea81ff12d459040c580b2056c06280ff177d03161fc8b710ede03121fcc7750ed21dbc1fc8b8114d22df45bf83710a220ffc58d930d081621fc0ee87b5166e0b9c1768b6d11462d445b792210392161c17843ff8a222d4425283fe896b14dc18944a58a76241418984a516d90fe63b7876908ee12d41fc826314c61e7453f44b584c629f21fcc34504c6299c1fc84a98952201c87c946914da0c6453744a9a1de228c71f88ed0d620724537430986122252235c46b23d5102e29d890506262db45b7831916a1056e0ad8165170d056e0bb810e811f097c531405997aa01640ad808f0ee22ff453d84a90ed62ffc2058be1000a2e94288883f112a227c451878d200e4af45db801d165912a602c815b011e1dc45fe8bd50a2229ec0028ba504160e045a4876b17fe0c94205408f80b22f540478bfd0952102c53d8005174a144441f889f0f1a4af49af44a997aa2e4402c8b4914f61dac5ff92010f861e2c9848be082b7137c02c8bd5011e2dec5fe8a7b02b6102e3bb8bfa82b719e43a3889d103e102c5f0408f8ee201665ea8bc7095212d42708bb709ce1db43b28bfd17fe2f8429b84df00b22d241c683490a22082c1b582e900ae245433f8107100e19bc5f586271146095c7178a7b01b2036c5f9887f00322cb202cc3490a22085c49c92eb267a4c6c2ff84df00070d2411c82e900ae016440381bd21de056c16e877f011e1aec3c1800289cf13845db84a9178e2f545bd84df0eda2ff492990f700ad13961a2943089c312d425484e1015e2d8a270c4a9096a1d945ff8b4909c249645b144e1969212a425a876517fe2f545bd84e10eda2ff2270d253112a38641808b62896b12a45ea84b51721137e5d2800514f512d63b28bff14f615cc5f044a9978e2f545fd8a7b000a2e9425484b517fa14444828679107e098c5a48915113e2dec5db878d003a165c59644b589522f1c5fd8bd514f600145d282ef03161d845ff837121f221fc4038b2d114612d45db86b12406492225ac01d245112a65e3932514f5129618c8b6e89472e1c24a8bc0893f158c8354491979a120e1308a8088db424486083e31ec111ae37c840e88c729c453e8a811cc229b2216cb23178604445cd440f8ba6) (q (ReplayFast.packedGroup 6 0x712126c4430f21043e019876b021e055c540412386f21e7c19b410f8ee21dac09187770a5e4b7c8778847021e4ef211ad0e103210796047803300c6079207ecb37169a2d1407e8b4e83cb1dac0f28a6480230d54297833717d2153489a801084332c1424a8b14838b2f9424a8c048247141c2818123092a37620aeccfb098a341a098c5070a122cc2097c5070a062fba091c5070a06370202dc6f717b900861b783490a5e053c283872f097209140108be9108e2124098812f21e60bcc47c83a10ff219cc10c81c48023016c008815c80672e0c09187770065048e0318033170e1db45ca850716722e2ca358a6a8067018c019808e8183237ca2840339672030416a8b9314d62e2422080330ed62e5a060c547030e1dc45ca8a6b17262ce42a380c116d6005c76a8235255e0d742de84d1171a0a7415286771fc103063b88b950a5e0d4c1e28b8d023e0304283852f0a9a211c42490ef21e650dc3378df702450306126835c811f3394031c08f0ed6018a047c08f00c62e0c0608b8914d62e5c0be8b1d10661dc45ca40c18ee22e542a3877109ce030429487770a0e2e4c5cb835d02fa2c74278861d06464a444248b8505ee50b2273c17d002e139a07ec35301f913c65358b1d25162daa273ca6b163a2dac9448b8a80c7023c0318b86874f160c6e5408f811e018c1d3876b1735136e9448b9e894b12fc3578598874f023c1d38a6c801b003489190dc88d32124122431f8d8a06da120c1af27bd03366f48655013e20aa047c08f0ed603320edc84921e606aa087c7f712850336047806308d21d842a3818d03b62f045ac810f0552034c5388bc9177e513c0668847104609020edc1530e6a15142a3818d0ec203040ed800f03f60c7c5e087611b3e14ac26d431fa5ae151439a8153207612948bc80b10d3a0fd418f44db8a9a2124879802d97962f0c5b8802d1791129e25f8bc883b7003c25b93b9023e076c8bc44698eca023a1a8c6b315d90bae25f84e6831f211c42488a321e638bc0c78d6885a30b445e740fd8a5a0f12047c0fd00c6023a070c17108a9023e0708771011d0a56281812a81c3023c5388bcd0eda2f24070852d14e2003c5df82f10a0a110425f88df268103865e6876d0a5a068c9dc8bc31782140c3f8843b11bd023e0478bcd14e215bc5e0408f8eee44ac070801702fa023c58d40e182fa2cbc59880e1052a166216dc6af0d7a2ba20c4c52b086e0baa0a6cb77202a2df2093ce2f175903f603180fd024e05343b88a70829b049c2b787711799049e0938189029a2a020c4c5090ade1fdc5ed84a71809049e284818915020dec31787f1114e22b43db90f3104229fc1aa874306aa14ac284812724621c4c53b820d896e10bc3be41898a12097c2b787f710922e045e68c050c3a50b41818b6881fb018c07e800f0a122f3c53a8be717be11041bd814d283a1abc234414d8a5a003c395814d14e229cc53f818911464d043bb8a7c829b053425f820d10662f5c3bb8bbe829b0dec00785092462512c315862d0d6a05345e587770189053629685090a9a21243db928b257a053207ec50900c62f9c29680fd0c321dc43b68c7315e2365c9dc928b289633bc35781fa81fb2f9c1fe80fd097a07ec16d43218eee2f8a07ec37b0a1248c4a25862b0c5a03f40fd8a750a5a14242a6884921e61edc0ac928b09b60d543a1865f029903f6284837b246218b4315944b0d5e1ad41908b0501fa0532190c52d251605346cc87771b9d053629685090a9a212487992310e6205341aa81bf0e863484190420d897e2f2c103c777180103f61bd8731040e0d44284814d064648c4a2581bf108e2124429862b0d7a180c3fe87b71a42083407e815c881f1cac29493f7251629fa1b0c59d0c0d09f625f86af04f9068e1b081a286bb12fc5c742a18c921052126c24d05410a5625f8b2a850b396c5bc427f8dd20e4c07d41c78a5215c20e0c13908a905de25b877c80c705dc0318b8283471a6c9be406380c605dc535406382ee071c0d1876117264e9c0fd9459126a1a6c0318b891a622e5c22086af275d068e0bb81c717264e9c0fd8529097e068c39a9459172a0d2446d88530f1e51a45a982851709068e0d1827f172e12fc1b886af28be384c27c85031daa34e20d1c4bf06ba0c8c423884910a6228c3c781a30382350c6568d25034e0a5213fcc1f04fe30821d3cb9f0ade2eaa0bbc177081d09fe28380f882ef098413f81c7072605dc00b82f10a5251643b0941500c629cc53a8a7d15020e9c53b44ed8a5a2a02273c6af1c25018e30d80bb255e463403144e1808a477226fce2117cd09fe0e3826128b205dc00b872b0a520db453e8a7f0a0e005c23980f900422a0453382ed04fe29ba26dccf9251a30ba254cd07251a3102252c45125864a3a24dc34516fd093634a824c838f071c3b68a7f172a1d94602856f17c90aa630e9322838f0aa439d85470eca126c5c18a6b172e183c06084a5109243cc47c866f038e4ea2252c52d0a0e2114710854f048a2e2425b842f171a02543be8b1c8937098453684a5109243cc47c866f093512962a3873b0c1e03041228a770d2a126e0e3817685531d941548b8514de2ef42b78bb085531d941548a6b172e126c42388a31c5e128e0fd93a8893729ac28387f7171510d6296836b0692141c7478de11222041c2ce8807101a) (ReplayFast.packedGroup 6 0x1a64344855d04ae095419a819b06ca0eb40ec830f0c8a06da01cc17d0dca308c96b852306be0e340a98175057e01444c781ab052e09540398645005e059c08584ff012e196c01c87b1054d0a5e31f863d0c920cf43bd41ab98464b5c291835f0ca209540398645052e00ba047c28100661bd40058485071a151c0c683570ed60e74047817b09c613bc0d5837f04e639e418b91d686ff12142948547031a1dc41bf829b186e153426886e102ba10ec1cf437f853630dc2a6884921e61edc087837f013e105c2fe865505790e7e24281dba01e431c247846b2151074e0e984850536076a0d5c28100660e34047817b09de138c2a3818d073a1dc41ab800b090a0a6c37a842f0cae196432892951e320cd40d581da862f3ae40eb86dd246e15ec95c41aba54e06ac0d680bd083106ae1019211054d023e0058529090a0a6c2a3818d0ee230dc2a6884921e60e7414080330ed60d5c26886f5071a06ac04780c900a212cc551815d234202f4155866f062e10ec37d4317821e1f5453f408f801614a4242829b186e153442490f30a8e06341ab84d1050200cc1c6808f04e604fc66683a51a0a332c792866f021e1f5415ec40f158106ae0058529090a0a6c2a3818d0ee230dc2a6884921e6134414080330cb211ac0d580c9096646aca1042a1a5ae1a02073c0e714cd0a5e0b3810b2205030e17c8e788153030c2a384d1053641a47d090c7201e02a415e8bae8487030c2a384d10536090a141c52510ba15d2125c33504e60c5a121c6fb1f4202a45394109866a09dc2e3825281bf2aa47178ab481930c0c1ab82732892072440c8255042240ac226408f89663334028c3350211002e441800b001e150c06f828100660e340a980c9006a45e41fa8051060605c422a85c3024206b415886eb0d3a1a2c2ae8e290321014600781530016150c1408033019200d48bc83f507de037c22780c70a361dc40be876b010e01440b884550b860484047913f096e19bc34e868b0322090c22184ed28b60a0c2a6884921e61f5421b8b048487151c2a888471146208c0e7852b08560ec494c85cb0a95078e2a384431149014600782810066032400580df010e054c2a1803522f2146c3b8801706ae05f4217840d02e211541ce85c30242023c89f8051052e35dc011c02303c50326007800b0a36037c3b882810066005c1ab817d0a861dac1c681531ef60e7401a917907ee0fd41cf8121011e44fc25b866f0d3a1a2c2ae81911e3209541d685cf066a021c9c980c9085e196c14585fd09da0a0c44b8a7e8193154442490f30192516c53f9437150613b4a3141e3963238dc55940c98aa221240648131024b43cc3db8125286e303c60a9291182d032642487b7251a38dc5bf40238f6e2c649468e371935002e1408033001e037c00b85430ed6151c011830303c6092c06d81710016135412191710191090e06d824282471edc61b928d1c6e048a143c30306ae18d4197424b81be005c0be876b1ef60a1c21b80df050200cc3b5835702fa005c7bd82870a560e349ba814100460eb42a381e30606077c3b88c370a86054c26a91691dbe3b8c7ea90a9084a10a480e90c30896193425580290dbe092c64c4125a87212a2091c1250245078e18185430ed60d5c1c686590ca2135401a92a7089e00a48fc81cd017e05c409d92951e3200bc19a81ad054e48442094023850200cc06f8017001e1dc40be80230ed6078c150800b03a50dfe6f4943315810a1e0ef8771186e057426f41d383be30dc0e9843b14cd008e06f801702fa077c3b881da80171dc41ab827305ee0a1c0a1844f00461b4c9c684e909f60bd400584168543037c00b817d03be1dc421781da83c70a0401980df002e0d5c0be800f0ee20e349ba8f7b073a05049d08335199a341466593c903c6095432882a083b7076c2a8424384860de68fc8028865f036c06c838d02a6080c1bc820083bf077c03c894325120cba1bcc249035a1a0a121c543095a12c422b845926d20b3c2e140bf817e12b20aec243108d05265e9815d165504a618781b681bf0a04019854705e2003c034818c811f11446314069871a124c96b85c318460e7a019c08f0eee023c034803300c605241bc82f704e60dfc24285470ee20f141d18847042a04a406f8177826205da094c529090a034c2a6944f08e604a45eb43c596962d342528b4e874743bc4278f0315010a7614e879e83732d3471b8b168293018c0198069011e0de42a38149108e22540dc8186838b07145a241b9890a14a43b88215048a10bc0dc83a30a0e1534a27847311fa12dc2838ed5276e0d4c29c41b9969613ac5a64149a1de228c0a481b9169d0de63b5808e86bb247453f4177848a10bc294944f0a9a30040bb8b2e848b14a486f854f0a0e300210ac2450a52121414d854d0a0e2fba0a4cdd30fb629ba06fced50ed60bdc139851b06ae054481d811f23aa02c44328061045608542c084d3246e00fc06f80730292042c23d42198eda0862179cbad0a6a2f3210ccbc904322f0c3b081a3179a2efc152c50505d5086628182eb0ec22f320f2cbaf0a6a2f6a0e2cbb30a6a2fc20aecb790f3a2fda034c06911050496683815d252233b2091cd0b182e34240928cfc821f2a345448a8302c62a2a034c1e5011e018c019876b0ee2151c08781c50432141c091806927c507163b8824d0a0e))))) (q (q (q (ReplayFast.packedGroup 6 0xe340a9835f0d7e263c16340a980924f3a04bc35f01b2036c322831e811f0cd41938cca81172dbc7178b8080ff049c5e6406f8d4e0352018c2d117c9008e8e4826b180500361d6835f0062094412b863904421a742e2400b804609cc006800b090a0a04019838d02a6151c03f827506be02540be898f05361b941d482110386022c06d817902e20924322810d07f609c42a8884921e601bc069877b005a16e404781b50211023e157866f11f22d9a037c76100de4f9ca0c845c81170d7c0a986e5075208440e1838d04e6263c13a808b01521dea045c52506ca095431e843280ff008c139800b090a054c14080330a8e06341ce807f02e210fc8eb85d9007d01fe2a3818d073a008c139800b090a0a04019807f019238c2011c00d001612141408033071a054c2a380230116023c13a817d0a3e40ec3728223012e03640bc91d123de06b4058838512f247a41fd866726a221ea058c77b0dc231cc9ee865310f60caa04bc3ad1132025a047c547011e063204bc77b0dc231cc9ee832a811f022c011800d001612141408033071a1dac3b8839d0dc24f7404780c702e2043422a82450b86211c42482b11146208c879866f039e025c59287d517b1025e1d9832c811f0d5c1d6808f0062095c32480970ab9022e011800d050200cc1c6854700fe09d40be903b061e321411d93a126564784a02407f8a8e0634006876b0ee2039a028c40917ad013612d93a0804700340058485050200cc2a384d10536008c372808b00fe09d41af805101b2036c0bc81710c8a04340268761070a47a489e80b1055e06b4084d1d10d5102c61c68153066a198c084404d81b603641af82750dca12141c681530ef61b8403791d1008a0134058832f03fe09240e68c9906560a4a058c4850cb211840584051890a0e341d680510a8a18fc1c28899254e095494a85f50966006c0f386f280a30eb4242829b0a8e13441c6877b0dc21494028810b03b6043649e83aa8217195c32886d10426095a028c525075a0d7c13a838d02a601445518223131e01bc3688649254d02c68638093a01e123c854408b8046002c242829b001a0a04019830f00fe0d7c04580d901b605e432280930ec20e149e2932a81170a04019808b0153151431f83850fa22262045c35f050200cc13a830f0a8e1b940058485071a1dec292808b015202c4642816701be042c13b8299068d042e1c68153131e0b1436840df8c7a0e62058d3a1066a084416b86a881530d7c1c6815302ea0144551898f058a0fec141409399922d5c5b4929116c9022e1af80150026046c9d0806f066a4e4a03fd3cd004700340058485050200cc2a3817d0ed61dc41ce86e1042a01fc42388a3011605c40e78023089202a2045c00b001a1dc410a884711460a04019839d00fe05f43b58485039e022c2a3800d0891022e121802388760eaa006c00d00460254139800b090a0a040198547031a0e740458e3102e20322045c00d0046070413982810066002c24281530a8e0e744b084d306ae09cc1408033006a08ac108802f0242024c68290228073228c06f4023801a0a04019800b090a151c01180b1031a4b5c81d80390b86022c22a40b1871a1dac1ce86e127ba02c40b884550b86048416181ad0aba1bac12981cd05ea08d2058c357075a023c17a803104a2095c31c8221012f1a742da4031866a09040cd4023801a002c242828100660e342a3802302fa40ec01c86e5061e02c406d823b0541008e2a3818d001a146c14080330dea002c242838d06ae1dac1ce86e102324f7401185c302420b0c2ae8093012e408c8a49247008a341427a86eb052210448b393b50ca600c204bc4850a8e134a049c2810066151c32c93b509a611ac043942080471b849ee839d050200cc2a3802309a611ac043808f276a00c2047c3570c9a3c6412a83350426173c9fe81908063078c9eb40238ee20d5c1408033085e19449da8f190aa20cd40118848801b0a04019808f01b6036400584850536151c268838d02a605c4018835f0a464b5c322817d0b861b1408686e5131e13d43408297049200340e18271273a024c04b877b0b7618549f440978ec218649be87090cb5024e32c805f88d65082006c2810066023c1c680db01b200c496b854702fa1b94340824902a60d7c362898f052e170c0b88645021a116c29181790016121437a812900be024c3bd8385001a47a4371913d26a20abc0f984850536151c268942081271d8430c86d10dc2179423585dc80bf4b5c362864506be006c96682bb0bca00a2018c08f02e20a04019800b090a054c2a3818d073a00c4139843f23ae176475c4031850200cc0478547031a0e743b8876b06ae0e4c0b8800b0dea0e340a981d30062025c02f8249039a326417a865b21c202b40a3405f8a52121414d8c370a9a057442482810066094c19a805f0876043c71b82bc80bf1214294829b186e1534424854709a2403c86180932092017c3f281231641025e06d864d049e00a2018c28100660e3400586f5011e036c0b88547031a0d5c3b58771073a074c24286e10a520a6c61b854d10920e4c26881530472195c32c865108d600a4143824903d207340409211193243841568501006206443378593034a1f343f4826904ca4a2c092408f811e0a04019800b090a151c01ccc2325ae0d7c37a838d02fa00e444c877b26fa) (ReplayFast.packedGroup 6 0x31fc00693b70236006c25f8bd71802206c2208472803700fc16a400d807e003c0058c7f0042151c006801b01a6153442490f3012a04040c5401b801a0084136801a801b00fc007800b18fe151c09980d30a9a211c42490ef21e6025404b800d1ba604645fc402180421d940164051801e071c5e98b79063a2f7a018c00f038e1534423884921de43cc04a8031012e374c070402d807e003c14080330042071c31f88d900160a6c2a6884921e6014404880d50ec200b493e80c724e62d9c1a483a1029a18145ad40e1801e2f4c5fb838b16f10356048800b007e0084028800f038e236414d854d10a61e3c42490f3108e43bc3b0802d012e048c6e98bf4812300fc007829b0ee203f2028c00f038e236414d854d109243cc3b08094804300fc007800b05020144374877701222d3c5e68bf917022fc4010840281230a0401980510eee00fc007800b18fe23642a380c30bc202443b693f701aa0e1c13982fb109e211ca12854e81ab003c04880e101ce03165bc84e51769030e14080330eee00fc007800b18fe15344238849114643cc3b6809506fa2fa471f812d0d560cec06a8097087a0efa028c03f001e002c63f88d9050200cc11c829b018a0144090854d108e43bc0898b4f17f20dbc93e8be91ba6031c0968bbd01862da2089c03f050200cc11c800b001e0a6c06280510242006c63f88d906e2044c08c83652462384c19b889117d1046600780e10a0a153470988470046228c4398bf48227003c5a58b4712120baa028c03f001e0a6c14080330472002c3b880c4803700fc007800b18fe04642a688490f6e00ac00d877102420dbc02882eb03422f6a073c4b9038902465a284b9168d00fe01f854700161ddc0c5405f829e153442390ef10920df49188e130efe320469085f10b821ad424687af203a109c04883f2807f151c005818b0ed6017c0d1803f096e039c6008b7d18060d4c9da81a31802141c0058b4b0a36114408990f306621d0c597866f023e11f2089c52f114e1f04424925d0efe153c2108be281cf132401f405f8b4600fe2a3800b03161dac2a3800b007e062a008c131180a2f344a78b3306de004201fc0e700be068c01f8101850200cc13982f70202141c0988c051dd605aa080c2f704e60a0401983570a5e153442388491c3243cc6028b81286e38dc33791d5166500fe0d1800d007e141c53f8e8917c900fe006803f15023a245f340e78a8e017c0d1800b1696039c5a7876b0315039e0058b37169a0d4c283852d2522039c2a68b3d06ae212413982f721e606e4963874280bf046c02f800b19ca03f60058281006608e43b580c5825e03f463f814f0a9a0494424873106fa43cc9188e1317d20cdc2e080c502260d4c0df87431a4218042ce865f0ece1d8c4388631084e4074080848d0fd640545fa405f823604bc00582810066049c3b581b30252053c297805f0a9a2fa4424885321e61e3c016812318022df45dc872f069224c41d082b50815048e297812305da51a4498849a82532d2c59f8b4d168a0f0c5a141278016151c0c5811b001603f42978125025e00fa092cc03180a2e040b18bf0807f14bc2a68847114643bc1be8c810efe38fc92e812d0d5600fc0e78e89084229bc0958a7c82472eec5d9816316dd03f607e8b4a8243002c59f8bc504320df45e6411b8016043e2a3813281cf002c672400d86fa0032070c00f03ca2f4a06ac2f31789025e5d78b6f24a62eea04ac2cd1681017e1b78375175900ae0078bd3050a2caa00dcb41162e396c59b400d86ea2ef2005c00b001a0a0401983050a8e0352006c00b00360c1c3b6800d0eee017a00dc02b00161ddc2a3809500161ddc006800f05e214a43b680d30eca151c086818d01ce153c00d818e80bf003c1788529021a017a006c00b0eee00ac34a800d279a047c23f400d80161ca41408033001600ac34a80970562038404b800b050200cc3bb802b071a054c2a3818d06be4e5400683351931025e14080330056002c2a38777012e025604a818c812f146c34a838d031a047c96b823b012e0adc08741198a121414592410f9876120204cc52d0131006e015903b190a003c395852901a6002c34a828100660e349ca9405187e006c125929512ea039a070c0e10b85039e0738b808193003c0a4402b850200cc1c68153019200ac085c20b0f66183417f402b8056003c005828100661ddc1788529019202bc3b2810d0eda034c2a78847114601fc04580e71c5e04261318a6e81cf2f6c40d8c0481bf0cd419380a88193002c14080330eee151c06480d584ea0632064c7770163299c037cb5104c62d6202fcb51083a2d6a015c00b0eda0a04019838d02a600ac2f58307006a03241af852325ae017c040801f01b6037c0e592a7244a019c0fe83350c1606bc03782ab09de05841ca405fa5ae0c1c1c681531da2080c10081cd0396017c037c685054601ba02fc3730cf6006a01ccf6b1e6a123c7ab402b81920d7c14080330dea002c01585e70bc61c9c326871905224ae2015c00b019200ac3948087050200cc03485470bde0a04019806900bd00ae14080330192002c058808725ae1bd404b8069110614a43b68765071a151c01585ef0a9a035401c884681ab035414582d7066a09dc12b855d262a1a4c267872c81ab194426782571e4a0cd416b40c980161ddc9e640b184e6)) (q (ReplayFast.packedGroup 6 0x29e3b6806380c6005c5408a7d02c629fc29692650a0e03e444a889f14e205f487788a3104229943bf925d0a9e108453a406380c6058a04bcbc31cc22fb2031c77102d629c453e8a7527c6025a02fc61b03a2082c9278d7e807f00fc0808063002e017c5cb8b8b171e14b400780a702fa2c742848771172a47fc5c6851b086e1e5c2a780c31725029e01f805f170e128c053405f807e0404031848500be1dc43bb812880bf0404242803f00c6005c08f8b1d171629ac09385090fee1db402f411f8202121401f8063002e151c5cb8b8b14d62e1c093812508760d0c1c4876d172a141c38b93af27ca21249d493b30d56189c87983630bd60c043a285fd0352196c05d8448814f29ac01fc03f0202018c053811f024615bc59387710eee2f940a38be303f619e49698b748247047c053803f0202018c0aa837b28b629d4531862f0fe20d340b687132462229c21784b721e614e40914155823e029c080815500c505d65988de517dd05b61bd800f14f21ddc0d1415594c629dc8ff81238ee229fa08fc03f0246029c01f810100c629c408f8a7502aa298a0acc76d09922f8a0aac62f092d029e080817d007e029c091c56f04c22f02053c1230a0e00fc0538a74824704040be811f824607ec08f4123807e04040318a7f14e21db47308a7c823f29a412e8a70811f07ec144403f802e00fc047811f0eee2f3208fc0170202018c283873b05020694601889f104206245f3408f811e005c0808063007e056459991ff17e2146c283836d023e048c601815517f20264191820d0a9d05560808063069e0a0400b845103c2133440492a30d820e5a01fc159002e023c602803f02da2f341b68155002e2f3459985090202018c3468c0321a22f9c406852b10423cc42a6416d802e1dc4602403f802e05645998c050202018c5f8803f0eda300a047c1590202023c031412182423792047c16d002e003c5998bdb15020264047416d802e14242828c2c82b3040400b848302b205a400b912c82af005c599410182022ce4080815702da04040ba415782022992048c52f01210406087815714d604041be8b950a0e00845c5410182ae040204ac34f0e6214bc0a788471092228c04a819321e61d543a981bf0e861ae435a85f10cfa1fb20abc10f0a5e055c3ed90ef108e06ac24a8be50a0e09320d5c0170886153c2838c04834b005c6028bab24ca300a099c0170265068e53e82a514e5068600b85090a0630e20bac017169d055e0ab816b802e2a02080cb97002f002c0ba8101002e05ac0cbc26316d9040608080170342018c3b581a28203065c283816b002e0684031876b001e2e7453682f104c614a45b681010d860d8c58f41a38a8e009c0c641978ec2005c5d44175802e29b20b5c76b002e2e6a0b2c5051739005e3b2801681ab1e4c22080d482431edc23440178ec2005a00dcb7125162c8a00bc01b032e0d8c09082810ed6005c0fd816b11fe2f240d086c304c204a2090c01b02ca2e541058c010ed62f2c1a18547002e08240638121169a1d74361416580361dac5e58c0106da4344406882103f605d486f401b8ed6006c5e48a7d0213098c5be401b8036141c47f86791106068c08f891506da05940d9810916dd068e00d9265113e20843b58a710e2e2f020d0c76b19c9006e3b5801a832f1dac9e6419584f20e42073c0e71a0d063e5bf928917c901561058359224e0154113416b82d629b20bac16b08760d7447f8be282d729fc47f8a7c826304c45318b31165e20945934163801629b20aed2791bca33f20a6c351162505261fc8b3e8063141c39785290061051e5f188ff17c904ce60288ff180504ae3bb8b4a82532e3c5ca88ff172504965c78b87172e00cc5c2405f908e212442988a30f1e04a402f8bcd16660494602405f844a1fc45938bc100be2f92094c8530f1e21241128b87163a2e5c02f8b94824f2e3c5c38b971cc22e4a092c36d02470d3442491c710a50486297836f0329047e86890f724c9046e1a1828c823312dc192410d821a000a069c0d30005044e29d856c8203110494292bc81fb10bc2a780cd90921edc87980cc81cf039c58840cd819a0cc2060c52f097e0302073d2891b9d038629787910ad9035621d8c6a819304b41738e78818b072412c408f8882023a048c8a70f822124048854c8187078442440a786f6029a04bc4370635025687788a301231eac640408f91ca153a02fcd871101014680990c7091242ca01fcde50f6e212426283b9045100ce71790e700ad00c60df860300bd00b61318c94804310ec0658310802315141c2400d97ea085c5fc400b8016151c0c5800d050216b4019400d807e00343b080210eca0042010c03f004200343b080d3001e0a0401981c70c7e002c2a68031108e212442982730ed643bc879878f012a00b4028893111f2154c93e82e70cde04b406382091cf20b049f084552582023c0cb405183762efa016c76100372f2c5bf826314fd0046008800f038e4edc25f8bd718020c745f14011801e01445fb400d807e0084006876d003626ec06484bd001600fc010800d0eda006c4dd802d01a60a043bb845f01860042016cb41169a2cdc3ce8b16803700343b68777007e002c00d84bd001e2d1c5e98bf917ee03145e2401b807e00343b680d3001e002c63f80c30a9a2d3c5fc8fb31779003601f800f0016) (ReplayFast.packedGroup 6 0x1e600b8c0480bf00b43bb805f0a0e008429680778a9a2124879883f000e2cba02fc03100b7001c598405994e2015c537402b802e14a4540928b170100660038031186e00fc00c852d0a9a212442987b70f1e00ac1a6882f289a379404f8175016a06fc6c38ecd0bfa15545bb9127085900ae0038031003200ac594404f82a60e1c1058359224e0d0405c80b304f2170c0d8802e8057001c61b852d0a9a21243db878702e900660188021003200ac3de88a1002e1c1c60240479c5e2c82019c00714c5006600b801880631dc4016c007279900ae0fd80070342005c0ae8a808043001c0ab401982422fc200ac00703f600aa003c03f0062002c003801517360064013819680330264023800b000e2ea42838015173600c401f800f173a220c220826327ca4ebc5b686270d7a2d549278b98802b011c00580071752141c04c803102fa2cec1be8021173d001e04c8031007e001c00a80190a0e00b40138033087600fc11c8bb1124e0ba421a40338a5a153c131885300ee2dba016c099002a006428380f90686001c00580310a8e003c441803301222ebc220884527ca212431390f316ae1d142f585fd0cd10066023835d002a02642968007008e2eec02b880711464924355803100660d0c17481070c4e203441090ef0e5609bc1b88731007e153c2a884dd025e12dc3fe8451040a2f9468e8b4d071a150c9b884ab23f24d5200ac031000e006421d801501322f0419088c51761006600a834f0a0e011c04c852d006200fc2a7884921e649943a18e6d0cde00640fd872b001e00b4027817d0eee016a027c52302a22f245e18b3f26ee150c01a8117023a45e430583f7066500b6283852d0a9e211c398803f0472053c1be80210326044c5ba4019908e228c00a8507000e0264018803f0472005c717807f02fa2cf41be8021012900560238bcb06ba011c003817d169a00fc1c08bbb013200545bf834b1f72081a00ac09906ee011c01f81fb004e1af4069941c800f0264018803f002a0064027850701f2016421d8be3000e2d0c057802c800f0e4c003405986e200fca0e871304c601f4355862700b22df2027c0470062098c5bf4019802a0264018804f00321ddc0be805b08762d0c01880190eee026400a804f02fa016c21d8be300620264932889521de03c43bf405b8a0e14b42a7884921e649945be894100bd0066018801908762f0200cc01516e2245c018804700b61cac027834f0a0e0264296803f0472153c0898849167e43cc7bd92650e8639b406d80d9179219bc00c8bc280b700c4221804f11fe141c00a80990062016c3bb8b7d128205f402fc0e11695016e00a804f11fe0264018803f0472245c5b88bc902262cfc0578b58809f011c04c803f179605f45a68eeb16cd005601f8387008e0264296820b004e0074069810d0a9e211c4248ddf21e600545a6926502562cfa023c0990a5a002c018803f002e011c027816f00be1db403c8807101a43bc451882124921aac011888300b61f640e78d1d0876154425b823f26e20e3c2e18c230665016e0058079101a208404b843b00b5025e296854f014e140c1a28bb3013a2fb202fc03f0062013c0b780470132002c3b680790886017a02dc52d1286016a03cc26316fa43e45b6405f80be1db402380990a5a00c4403880d21de228c41092490aa21aac25b93b502b23474463823e80bf00fc018804f02de011c0058197009e1db401f803102de011c04c826316fa01e418d404f808e0264005800f1106013c02f876d01232e9c0198bb880bf02640238031001e220c02783670a4a1db402f407d84c62d4202fc371001600fc5eb85050882098c3898b7d0c4e017a027c371001639840b282ea808f0d9c04c800b00fa1dc49be876d173619bc5e48047175a132445a40478ee21db45e484c9007e043c018809900fa05bc3b8836726fa1db45e0843b0122220c7bd80d90286150c5e4800b0aa2212c3c48b590cde013c0e480470d561c0437f82e70bbe0962023c1c9070e0b94170819505ce011c1c181fe81232f24337800b007e129c35790df10961e2438086ff05ce177c0628b5880fb1dc43b6803101322efc2208505001e220c048800b17360d9c292803f094e2f2413e80c10c4e2cfc02f804f16e20294061809716b200fc1c3800f0a4a1ccc0a880170332072412980c701b205c40bc8335042601f41fd84ff05ca01ec229829f0db9030e35780cf1781029e5be8b6f00f20a545bb4091802e01fc0488bbe813300c401f80170132030c01380d48133005c0538b4f124a005c5ed85050062003c04c84410a9e214c3c780a7169e002c5d5803f00ae2ef400e80d584c62e02061c0171242029e2a38169031600c40538777002e002c60281a5113e208438b8be6814f05a4087406385fa39e200ac371007e082c1b18151070e03543898627249e4484031874103aa075c00a91770a3a3ab2048d18f1089018e10583870f8e44840eb83690b2208ba018c0630eee005c0318a8114e2029c53f803114f229d404884cd086e3c142f58a668123005c540816314ee501c3c3403180c6005c5408a7102c600fc0198a6f006229940578a668063029c53f8a710a0e005c54080c314d212140b18343012243cc92994030061030e53880171502058c0198a6f007e030c00e8a648187005c5408163006629bc01f925914cd))) (q (q (ReplayFast.packedGroup 6 0x3e12025c447071a4dd40a08313007f01e493a8f3b07a6415a019c38d0a864dd408c84470a320604034804d075a0504189813b02a6049c074814f051603ac2f4803f0066115c27f83f7005e06b402586eb2481053e1c69375023206040a08069088e049c074804d1086020491181ad0dd610543248256824f005c911819d01e203d47b8411982320632034c0690616060408dc17d02331dac077c0c3012101a6173804d071a4dd40a0831302a6042c18181070ed2111c3b7806914e229f453a8a8114de4eac60640eb888e15841eb40778b4e0f1c1ee8f9f043600f2034c38d26ea050403480eb010101a61c68069020e14649ba8153051601dc05e83f7042209443d8811b0f92127203bc1ad00ed03ae02281f901ca03ac0788f9d1f460f2c7cb40e5824e3f1c7e683cb1fad01de08c87b104aa191c03b80ef01ee3cf47e3407781ca01dc7968f2f078e3caa03bc0f100023d2c7aa84051e710136026830f061a0604083404d871a4dd415b820b009a111c02f801b02fa1dac0618076809b0e349ba82b7064e0cd4043813b02820134189807d0ed206040bf876f029e03a400b8088829f341408c814d8ca61052044c089026e4cec1ad414b815e01f204dc15309fe026c0bd413d80be000c05c813d018a05bc0a3c263019904f605c826100bd04ce28d851506aa1edc879833102be195427a83fe8263050c7bd8691128e4dc2097c2f9029504b629d837d21de228c640875328a204b435585f305e1044604b80a70222030208dc8b70f6247e41eb40e7877a1ec416483d703da40c201fc38d075a00fa061c09d00be039c04c80970d620ddc02d85370ea6229c879910d0167017c04a80a5800a000c3b880b9013a029c1318261019a031417185c90cde067c08d87ef00ad023e0528263016500ae0618263011d006e015801a82530e1c17e81c902520cd413c8253030e170c095c64d059d04a630482fd1c61049e0938fcb078e3f42093c3dd07a23f12092d16722d1048e2bd8814803b00740c6412183fe080c1658cf2823f17941164105820a0f641e88f64820b432c1e98f6c816b02d408290cb078e4292082c3d10796426205ad0b3211a0f7485e40898d46022405a81051fdd01e682c905f079a3cfa003c00700f1047608e905920b60f9c82e411d823a41a41ee9072823b0f841ed906a823304642a584310abd04662a5811907be0f1c7ac41199e9e0f4c8424117907211ba089c6af06e24c12087c2bf228600ba086d043213e091c7e44107800a017a080c0c504be033207ec25d018903e605c809100be0bbc073c005014d03967a88f63078e3d6a070c7770121001e003914481a7001c22240cf800e2d22066c00716f503160038b908187001c6b640c1800e2faa05cc007178d02ce0038ce6814f001c5d240a5800e3552051c007127102860038bf2813b001c5db4099800e2ffa04bc007165902560038bfc8123001c5fd408f800e33aa045c00719e101fe0038d0080fb001c5b14079800e2aba03bc00719ad017e0038a7a80b7001c5f040598ba211d409e85c70db9015630b92e6809f0dc43b940478daa190a01fc55d0336095a019c7370e720642001c007000500c630e9160805b209c10e821f1ef900ae003921680430c5408c802108da0f7c84d402187d6505a00dc0071985005e07280f101ee3ca200ac00719ae336c3588cbc800b001c002400f85b60532005ccf7000f002c0038017002a003c26d8b6c802b00b400781fb0a52001c00a801b007e12dc25c8163174220cc0238b9c8037003c01687711751006645d804e802f003c0b14007801e001c58f4015802e2eac007c031002a006400d852d001e0084284802b006612f439580550a36078402c4055897a07ec8ff8b7725122f72023c51b0a1203f43be403380420054018801b001e00ac8ff852d0a1212dc53b877d0a3603f2015ca7f097a07ec0c74021801e006c018801500b60d3c01984bd0e56141c29684b7000e130c2218b290a9e146c228884921e61d0c3378478801f00c400a800f097a1caa00dc015002e00840b584bd011d00660188015096e00ac28480470a5a006c264805503f61cac00c851b08a2039c19893e300b32124221854e80ab142425b8007090a0a6c600851b019a05da00dc00f00361caa023c0171e6100ae0038130803711cc25f88eb17ad006600381de802b00640188055005614b402385090a9a211c42488a30f6e43cc00d8059007e20fc02f872b002a146c0f0809114f9017e00b8e2f01164a3453740598a5a14242a68847114629fc5dd928b1c5e07ec5bf401b8a5a14242a6884910a61e3c42388a3000e005c02c805f1b0e162c00d807f03f5017e5e58bbb05d2162a023c02b0a5a0064018805b0a0e0d3c2a688490f6e43cc3a1866f008e1cac00a845100be13343a8405f8a5a016c2838076808f00c402a802b00b6141c296854d108e228c0038046805700640188017005a0084284807900fa00fc015872b001e1144266851b06622124169854c80ab00c4016805f0eee015201fc03f03f60d642b4832280ab0d34284803f00aa01f429681bf0a9a17f442487b721e620bc41f809f14fa449c048d28b16f901f609981fb002e2a046018dcd17010156284803f070e01e4296854d108e212445187b7105e29fc600809f0142028c5bf8bd903f6015442081d70a15) (ReplayFast.packedGroup 6 0x46060805f0e9a011c048876b098e1d34023809100ee19dc28680f901725174355801101070984062401d80be016c3a68047012201dc00c80a101f202e400280a7010619e4298801d0d560ecc26087210e02136444340838e9a011c048807700be001405386790142016c26984390766130486290a9074e47aa03bc769012900663bc807700321dac3bb80990106040402f4083813a0284001800b010501de08380770ed6005203bc0a10ee2025405380e100b601dc3f8945110820314067862702fa01f4094927280ef19e402d88a7115a43cc3e287d5012e05f40678d1d00bd0066034805f000a02843b58099014e016c044817d012e006404e83771c2e038200cc17d012e000c3bb8019012201dc062408980be033c06591cf01c1020e29a80ce80ff14dc1b888071012228c3db90f324921d5435b85c10c521f5432a8ecd06c1011e3b280158106300c03f8c0501122a0404c808b169e14fc0238bcd0006098c003826117022e5c0bf86f516662eac28a828f0029022604c80890ede3012044c08b169e023c0238bcd1502000c0448bab0dea0352044c08d1666011c5e68bbd06d602640ee8088811f2a04023871a811b022c5a7817f0131022e023808b17022f341b78099000618743b78775180a300c0468b970416009c59981dd175643a40d38b68811b011c248408b808e11dc5e640898eea300a041c775013101fe3b78098808f1de404c401d8ca2437200dc233041e0c0419f8046800f01fc00d9409003a001a03fc3c100fa1dd4a04800300fa2d645b2876904c62da45a8837102fe1bd458c81dd16a9014609988a6802f005c078802980a2024c24584872019005e00b80290916123c7e7402999ea3ec200bcfd31fc612247da4007800600a4003818b002e0632037c0bb030900a6037807f010e111c3ba830f005202ec0c2800b281101fe9e9877500f901e67cb8fa307c23e8203bc37b1c2d008e0968806801b008c00640738d5e1d5a034c771012901761ed8f4080b3016402e90970792431202ec3cf078e428202cd0b921160f6c8584053a1460f6c869404d8a66044a025c389021d011e1c481a8807f14541984039a03251540104033a3ee1144332403181ba1b4c8d1927f07ee040a016c27b01a22a7200cc61d003100ae0948818802f017c0be8027003500561c680af0392493c0f5800301b603640b8861d22c223bc172860b24c6048c02c400f801e29e2005c0170ac2005c00a844703020e34185876f061e14fc3b4800b01b605c4015802d22e247e47f381250bae0cd419385f3071e4f242e181ad015207fa016c38d096202fc8f884ad0c7a172c0e693c908b2094c1eb80df0b8500ae005801702e2111c0bf801503020e34185876f02a60c3c085876901b645ac39586e1005600b40fc81ef0c9a1794129819b27ba00cc3708039080e00c40078068806712ec2608bec806300e407b8406805b1b843958023016900ae2f4861507ae138420a4017802a00ac3b58016805700540158017820e0c2a00ac015071a054c00b8769030203a49e9810b0ede05fc211802d01f600c45988b3301fe2c8a018c03105da098c5b7403197962dc45e68bad1c5a401a016c1091791005e08d80f8802b00b402f8015002e002c06d8087244610540188653138e03d47c683d11f0d00c68b88378805b005c00a800b01b6488c20a86530061005600b800b002a1da40c0802d0ede29fc53e8a8114e229d425a8a6e8063158408e402d81b600b407b803f20b245c41f2849e805b036c01f917107e100560058179002e036c00a805e805300a479f80f51e3d00a607b80f31f11005601f917123f211ac7f383f10402011c2eb80f7002a41c200bc0170cb2111c059800b01b600b43b5805f031a009c00d802923f22832016c73b0ef600ae0be80ee802f195c22380b30e76002c06d80170ef605f41cd80c30102488c888807f009200b200bc44700be001400580db02f2195c32c86510ed60e143559223002e021c0408029009206f4016802b011e0b740454017871a44840418230801700c400b81810ee21dac395846b00161b8402d84d310fa024200bc031071a054c00b80f901d2108c9e9810b0099005e018846b05e20ff41c681530472005c02f87690a7e111c0bf86e1001e05ec55184b300a60204019804b061e0c2c08580bd00e601dc03c83b700ba411a03bc4a101cd01ce85981050f6201da029c031071a005c02f853f02f612cc55182f10ed2003c370817f088e11ac1fe823900a6019c0398251041602f4025807700f301a47ae8f27083e02340694077a16641447d383b3076a1e82034c3d307be4232025cfd31fba0f4c799401780620e340a9804b002e0c2c0858005009b14fc223817f02f62a8c25980bd23560a2a00bc031071a013429f844702f6205c00b404d8062012c1d6815301661cec372877b0a8a18fc44c8209070a0954953818d064e084c8f482d9024e148c333840d02cd012e043830f002e111c03e403380620e3402f87690a7e111c370800f02f641c47a387e107a6419a018c38d26ea04ec0a0831300d200c40bf817d0a4602dc02f813d01f2049c3bd865904120c9c0b39211141900c6034804d071a4dd40a0831307fa04643b48181088e00cc211804b1086020491180310092105430c80890dd609440568a6901ca1e8c4e3821b00ee)) (q (ReplayFast.packedGroup 6 0x390c70c8a6a8047000c008807700462cfc1318261166e009c59c4023809a020c008807f002a008c3e087c5115a4974313803721e6018a01bc003002201dc034805b0b7a009c1549175006e0142031c04700c62f245e58b7127022f0a031c04704c62dfc5be8ded16ed0136001804d011e005c043404d800a020c0088077110601bc042843914ca29c453f834900c6011c53e84c100d214d403991cf00e201345378a6b018e0322042c06f110600140018047002201dc02d801900fe005404490a909822f2453e808504c6009c5be408980d2016ca2a86f923d640641d6829d01463f52004c05b0072000602d80010011021e02d8055004205840a64071822e492a034c06d00d100fe02d803e80d30224034805b010e00640c2838d011a012c02fd1e522e201c402f408d80b6021c01f408b8fc21be402f4089800601a401380b080d30224034940914cd0226002807f0112106c55a408980da01fc9d98148810b2d2c24a8b9280fb016c03cc019001101be44183b30009018e03f801480a3038c037828a807f006401040239a3a0012003c001000500160238be300da2f04011805b003201b4041807f000a220c03b800317ca2f9c0038b2700a2492a002c2f1000a2f045ee8be504ce2f9a002c88314ea2f045a18be70a6a00141308bb1173e2e2c18c8b5c804701fc0368079004600fc0c28a7500062d0c5f38005173e098c76a8b74807f016c00c807700c6008c228807900fe020c098827f007e000c5938be5026616ba01fcdd1022a30c46be803f1215008e03c808300da01f403b800797ba29d45938be5004619dc8ff8bb125a62e7c003812f16e901f653a808317ca01e403f8b4317ba2f9c1b7815b04c237b48858bb106122e2a03cc06d1781005e0478016804b01e401283e707b63e6a02fc07d02f500be1fa83f703220eec017405984e60ef492f9356807b3fac7fb8faf1fe63ddc076803c808b011486583ed1ec901161f383e91ed9010e4a3809480833fc41f08ff6807b169c10d8401007900b610d9020804b3e641ee8fa8803b119c8474017812202240a24009811a0072000c04b00fe05340238045204a015c32686530116220c00b8001001201dc04387cf01021c7c0fb8067007605ea004cc1304aa002485480ab2876035c7e7400987b613040168fcc80030ff402583b70012021c1e483c7009607e40f881f700be412400080430b4e009486391b90fa6204c3e583af2436010422f8fa123fa3fd2012c6e10e120acc042805880130f241da83c7009600a480785cb02461c242f6805903f207c40fb805f209200040049206802f012c0238883002e19343298415008a40943e782550102019c012908f021a04d47e44025879e1224805401791060294841807f00c2012c02b86530132126420a9467013a46243848843002e0092052c0a52102420c44184c1097636fc21c8b08814b420484183e7210a194c045c04b0122126420a86c70959012e045804b011602947a683c71ead02963d4808a811b02941f3808c814b02941e783db2109029684883c92155023600e83d507c2420202ac4510139014e02a805307ce0f74850405d811a02941ef805c814b3cec1f4905a81473f5c1f68f2e80bf028c05283cf00bd029682c83c920bd028e8309069078e416a00ec01d211e420c1e8909a803b007485483cb218100761e383dd2169001600e80048037006c00240a1a8ca001204ed0390009026e89d8004813321d4002409786b6001204ac5f30009024e09b8004812314f4002408f89960012044c5170009020e3b7800480ff1da4002407d8a7e001203bc17f000901b63bc800480d3060400240638ab60012030c5190009017e1ed905680b7158c00240578aae0012023c775000900662b080048023060c002c05f000a029c02380cf00ae05f404b805b0032029400880990166027468180910eee015e05c8147008e033c00c80b3014a004404c80b9013a000c1fe80a30106001404b80a700b601fc02b404780c21d3402387610122025400280a7069e016c0658063011202e2031c76b00c3456404c8061013a016c24a8077018901863bb8091269a032c02d4055a192425c1f090c480970fa41e783db1e9100ae6699210804b051453c84c114f9008e1b587b8803b008c87c401b80ce023a00cc01d003601b400c80a90037006c0be807d05fa009409481c9005649cc0318211027e04e4095802e804b000c00d807d05fa007400c851b071211440a18f7b004a3e04238804b06721cdc39c806105be047c090404b9ef6050c2a1838902a613fc04d83f5009600bc369811f0c81006e05c801b027a4de200dc77b003a0ae400c814b0172006c07e80cc809749c4025401b8006063430e809306c602ec02a801a803b041c050809700d2007406040a182fa0282034c0690143041c05380b9020e028405680c1012a02643b6813d01f2025c088850e815b03040c5805f23fe000c04b826301060332050c76b03160284054c011027a0632050c7710021020e02f817d0172009c041409382fa05fc003805e811f145c04084b309960512046d05920d20f8c79f400980860022045c08b211e1c547a5408b81160f8c391408b9eaa0f247af408985de2684482880709ae3bf203bc08b1dd601f200ed1ff014d00463b58003003a1d34023801100da017c05c800b0105) (q (ReplayFast.packedGroup 5 0x6400382e70022061403f807105e2118c1c480590001000e00c80090016000600080028017001c008818500e20e24045400980fe001c023805b0032002437080170096001c03f804700121b842eb8fab012d002602b800700320024049807522e2005c02d80208013016c002807f0032011c034806f05e2003c005800d0052419c85d800907ce07e485e400da032016ca2a80451ed6431c1f590d48017015c03f8005008e003c037805b000e0064008818502e6006c0458009a16642ec1f48f5c800f00140038a76800b020c02b8011003201fc01a8329000e011c02d8003000a2fb46008b2f001a45e449b9466800b004c04f801100fe00540038069000a00745e1400580ae00440c280190012000c03d807f002a00d419480050872007c8bc807107de519c00580510ab219bc5ca87d71639007e002843900b601bc17884c119221be48544013802201fc004801500f60064003805b003e008c178800d098203dc335400d802a0bc42998003030a011c034805b00190026008807f000e000c00a8013003e008c004400d98022cbc5e48133114e2024924855504c21aac00682e7046e2e4a004c0190011008e008818500b6005c14581710085007e001804717862fb45f78b2906e207741318ba116ee187402a4013802201fc00a8007008e01a404f801317862fb400ecbef16520dc402781dd04c60bb45d08b77025e2eca009c0570006006401a83290026005c8bc946707ea00fc01186610065004e0088185003201fc023805b00de0bc4009800508723d7c7aa84c123f21be480b846b047a2e4a009c05700de011c02d92230aca0194033817b000a0e2421c86e1001a42ca003c013003a016c00c80068027016c00980190071004e0018057003a009c01b801108be011c034805b00c245c490591e5003e004c6698025082a126404c942909fa00bc041806d00320614257803100be44f401d806303ea03a402e40258ca6007600180050022117c01f802b008e016c026809b082a186430e807d241601ac4379019279202040368049030a00f4012801900a6119400e8052804b004422f803f00560014026805b0136105430e807d10de406403580810092482c03681850c32011c9e4803d087229a400c802500a6119c232802c807b016c020843914d20064012927f02e200f410d83e71fd1010602d804100323fd2026c05b0aca01e2021c0430099002e023800a80e3023c09840639dce01a202ad18d00d101460478054809b023c05040378bd201a2013c5e500d1008e08f8068802301340088077008e020c03f80150046299453b8a7d14e229fc1be910b069240541738423112a) (ReplayFast.packedGroup 0 0xda011c00280030846)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33037 : (runProg 6 (evenMask 217) (s33037,get4 s33037 0) p33037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h36 h64 h72 h76 h80 h88 h98 h103 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s33037 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,Z7311,(R u1 Z5 1)⟩,⟨(R Z1040 u88 88),Z4527,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1937,(R (R Z5054 u12 12) u76 76),Z1937,Z1937⟩,⟨Z2743,Z6004,Z2743,Z2743⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3855,(R Z7733 u98 98),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1307,(R (R (R Z4750 u12 12) u72 72) u76 76),Z1307,Z1307⟩,⟨(R Z2187 u98 98),Z5304,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2970,Z6408,Z2970,Z2970⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4062 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1448,(R Z4875 u72 72),Z1448,Z1448⟩,⟨Z2329,Z5500,Z2329,Z2329⟩,⟨(R Z3075 u64 64),Z6648,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u80 Z813 80),Z4248,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1581 93),(R (R Z4965 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z5690,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3320,Z6957,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3677,(R Z7524 u98 98),(R u65 Z26 65)⟩,⟨Z1114,(R Z4623 u103 103),Z1114,Z1114⟩,⟨Z1987,Z5114,Z1987,Z1987⟩,⟨Z2779,Z6078,Z2779,Z2779⟩⟩,⟨⟨Z261,Z3879,(R Z7751 u98 98),Z261⟩,⟨Z1350,(R Z4783 u72 72),Z1350,Z1350⟩,⟨Z2222,(R Z5329 u20 20),Z2222,Z2222⟩,⟨Z2994,Z6502,Z2994,Z2994⟩⟩,⟨⟨Z505,(R (R Z4086 u12 12) u76 76),Z505,Z505⟩,⟨(R u29 Z1483 29),(R (R Z4909 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2363 109),Z5529,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3093,(R Z6721 u98 98),Z3093,Z3093⟩⟩,⟨⟨(R Z904 u20 20),(R Z4338 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4984 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z5737,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3385,Z7009,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R Z7589 u98 98),(R u1 Z44 1)⟩,⟨(R u24 Z1156 24),Z4667,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2045,Z5190,Z2045,Z2045⟩,⟨Z2828,Z6140,Z2828,Z2828⟩⟩,⟨⟨(R Z296 u72 72),(R Z3990 u72 72),Z7797,(R Z296 u72 72)⟩,⟨Z1376,(R Z4811 u72 72),Z1376,Z1376⟩,⟨(R u36 Z2250 36),(R Z5367 u20 20),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3023,(R Z6554 u98 98),Z3023,Z3023⟩⟩,⟨⟨Z556,(R (R Z4109 u12 12) u76 76),Z556,Z556⟩,⟨(R u93 Z1499 93),(R (R Z4928 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2420 109),Z5584,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3180 u64 64),Z6832,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z958 u20 20),Z4402,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z5004 u12 12) u76 76) u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2586 49),(R Z5821 u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3462,Z7121,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,Z7698,(R u1 Z103 1)⟩,⟨(R u24 Z1209 24),Z4732,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2144,Z5251,Z2144,Z2144⟩,⟨(R u113 Z2921 113),(R Z6256 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4038 u72 72),Z7846,(R (R Z349 u72 72) u103 103)⟩,⟨Z1410,(R Z4840 u72 72),Z1410,Z1410⟩,⟨(R u45 Z2312 45),Z5422,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3048,Z6602,Z3048,Z3048⟩⟩,⟨⟨(R u80 Z708 80),Z4172,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1533 93),(R (R (R Z4946 u12 12) u20 20) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z5630 u103 103),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 (R u120 Z3292 120) 128),Z6857,(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨Z985,Z4450,Z985,Z985⟩,⟨(R u36 Z1832 36),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2650 u20 20) u56 56),Z5866,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,⟨Z3528,Z7155,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,Z7350,(R u1 Z12 1)⟩,⟨Z1065,Z4595,Z1065,Z1065⟩,⟨Z1946,Z5070,Z1946,Z1946⟩,⟨(R u120 Z2762 120),Z6012,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3859,(R Z7737 u98 98),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1323,(R Z4761 u72 72),Z1323,Z1323⟩,⟨Z2198,Z5311,Z2198,Z2198⟩,⟨Z2979,Z6418,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4067 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1457,(R Z4886 u72 72),Z1457,Z1457⟩,⟨(R u45 Z2333 45),Z5507,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3080,Z6660,Z3080,Z3080⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4264 u20 20),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1591 93),(R (R Z4970 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),Z5700,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3333,Z6984,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3704,Z7533,(R u65 Z30 65)⟩,⟨Z1139,(R Z4628 u103 103),Z1139,Z1139⟩,⟨Z1996,Z5158,Z1996,Z1996⟩,⟨Z2801,Z6086,Z2801,Z2801⟩⟩,⟨⟨Z267,Z3883,Z7769,Z267⟩,⟨Z1355,(R (R Z4787 u20 20) u72 72),Z1355,Z1355⟩,⟨Z2235,(R Z5337 u20 20),Z2235,Z2235⟩,⟨Z2998,(R Z6534 u98 98),Z2998,Z2998⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4091 u12 12) u76 76) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z4914 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),Z5535,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3097 128),Z6737,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z921,Z4360,Z921,Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4989 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),(R Z5789 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3413,Z7016,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,Z7605,(R u65 Z64 65)⟩,⟨Z1186,Z4686,Z1186,Z1186⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5207 u20 20),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u128 (R u120 Z2868 120) 128),Z6154,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z308,(R Z4002 u72 72),Z7805,Z308⟩,⟨Z1394,(R Z4817 u72 72),Z1394,Z1394⟩,⟨(R u36 Z2259 36),(R Z5383 u20 20),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3033,Z6570,Z3033,Z3033⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4114 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1504 29),(R (R Z4932 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2456 u64 64),Z5591,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u128 Z3195 128),(R Z6839 u98 98),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z967,Z4414,Z967,Z967⟩,⟨(R u36 Z1820 36),(R (R Z5009 u12 12) u76 76),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2602 113),(R Z5829 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3488,(R Z7130 u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,Z7705,(R u65 Z117 65)⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R (R Z4736 u12 12) u72 72) u76 76),(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,⟨Z2157,Z5257,Z2157,Z2157⟩,⟨(R u113 Z2934 113),Z6352,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z354,(R Z4044 u72 72),Z354,Z354⟩,⟨Z1414,(R Z4846 u72 72),Z1414,Z1414⟩,⟨(R u109 Z2316 109),Z5443,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3052,Z6608,Z3052,Z3052⟩⟩,⟨⟨Z724,Z4196,Z724,Z724⟩,⟨Z1553,(R (R (R Z4951 u12 12) u20 20) u76 76),Z1553,Z1553⟩,⟨(R u49 Z2493 49),Z5654,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u128 (R u120 Z3298 120) 128),Z6866,(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨Z1018,Z4478,Z1018,Z1018⟩,⟨(R u36 Z1836 36),(R (R Z5036 u12 12) u76 76),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u120 Z2667 120),Z5954,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3547,Z7208,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7374,(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),Z4604,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1971 u98 98),Z5093,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2770,Z6030,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z207 1),Z3866,(R Z7742 u98 98),(R u1 Z207 1)⟩,⟨Z1335,(R Z4770 u72 72),Z1335,Z1335⟩,⟨Z2210,(R Z5316 u20 20),Z2210,Z2210⟩,⟨Z2986,Z6428,Z2986,Z2986⟩⟩,⟨⟨Z478,(R (R Z4072 u12 12) u76 76),Z478,Z478⟩,⟨(R Z1465 u76 76),(R Z4901 u72 72),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2337 45),Z5515,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3085 128),Z6676,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4308 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1595 93),(R (R Z4974 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2521 113),(R Z5717 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3341,Z6989,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3715,Z7541,Z35⟩,⟨(R Z1144 u88 88),(R Z4643 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u36 Z2031 36),(R Z5171 u103 103),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z2810 u56 56),Z6118,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z282,(R (R (R Z3973 u12 12) u72 72) u76 76),Z7773,Z282⟩,⟨Z1359,(R (R Z4796 u20 20) u72 72),Z1359,Z1359⟩,⟨Z2239,(R (R Z5344 u20 20) u103 103),Z2239,Z2239⟩,⟨Z3006,(R Z6541 u98 98),Z3006,Z3006⟩⟩,⟨⟨Z531,(R (R Z4096 u12 12) u76 76),Z531,Z531⟩,⟨(R u93 Z1491 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2393 45),Z5552,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6741,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z926,Z4369,Z926,Z926⟩,⟨Z1765,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2555 113),(R Z5795 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3427,Z7059,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3763,Z7610,(R Z87 u98 98)⟩,⟨(R Z1195 u88 88),Z4702,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),Z5223,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u128 (R u120 Z2874 120) 128),Z6180,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z320,(R Z4016 u72 72),Z7810,Z320⟩,⟨Z1401,(R Z4826 u72 72),Z1401,Z1401⟩,⟨(R Z2291 u76 76),(R (R Z5396 u20 20) u103 103),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3038,Z6578,Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4118 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),(R (R (R Z4937 u12 12) u20 20) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5600 u103 103),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3233 u64 64),(R Z6843 u98 98),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z971,Z4424,Z971,Z971⟩,⟨(R u36 Z1824 36),(R (R Z5022 u12 12) u76 76),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2612 113),(R Z5837 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3498,Z7139,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,Z7710,(R u65 Z127 65)⟩,⟨Z1278,(R (R (R Z4740 u12 12) u72 72) u76 76),Z1278,Z1278⟩,⟨Z2166,Z5283,Z2166,Z2166⟩,⟨Z2947,Z6368,Z2947,Z2947⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4051 u12 12) u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z4851 u72 72) u103 103),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2320 109),Z5459,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3060,Z6616,Z3060,Z3060⟩⟩,⟨⟨(R u80 Z755 80),Z4220,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1557 29),(R (R Z4955 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2502 49),(R Z5672 u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u128 (R u120 Z3305 120) 128),Z6890,(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨Z1025,Z4490,Z1025,Z1025⟩,⟨(R u45 Z1873 45),(R (R Z5041 u12 12) u76 76),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2682 49),Z5976,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3566,(R Z7249 u98 98),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7514,(R u65 Z22 65)⟩,⟨(R u24 Z1099 24),Z4616,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1975 u98 98),Z5102,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u120 Z2774 120),(R Z6062 u98 98),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R Z7746 u98 98),(R u65 Z232 65)⟩,⟨Z1343,(R (R Z4776 u72 72) u103 103),Z1343,Z1343⟩,⟨Z2217,(R Z5322 u20 20),Z2217,Z2217⟩,⟨Z2990,Z6440,Z2990,Z2990⟩⟩,⟨⟨Z495,(R (R Z4078 u12 12) u76 76),Z495,Z495⟩,⟨(R u29 Z1472 29),(R (R (R Z4905 u12 12) u20 20) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2357 109),(R Z5524 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3089 128),Z6684,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4320,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z4979 u12 12) u76 76),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2525 49),(R Z5730 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3357,(R Z6994 u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,Z7550,(R u1 Z39 1)⟩,⟨Z1148,Z4655,Z1148,Z1148⟩,⟨(R u36 Z2037 36),Z5177,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u120 Z2817 120),(R Z6132 u98 98),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z292,(R Z3980 u72 72),Z7779,Z292⟩,⟨Z1368,(R Z4801 u72 72),Z1368,Z1368⟩,⟨Z2243,(R Z5351 u20 20),Z2243,Z2243⟩,⟨Z3016,(R Z6546 u98 98),Z3016,Z3016⟩⟩,⟨⟨Z550,(R (R Z4101 u12 12) u76 76),Z550,Z550⟩,⟨(R u93 Z1495 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2397 45),Z5570,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6810,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z933,Z4386,Z933,Z933⟩,⟨Z1791,(R (R Z4999 u12 12) u76 76),Z1791,Z1791⟩,⟨(R u49 Z2576 49),Z5805,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3455,Z7093,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R Z7689 u98 98),(R u1 Z92 1)⟩,⟨(R Z1199 u88 88),Z4724,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),Z5244,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 (R u120 Z2883 120) 128),Z6200,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨Z340,(R Z4026 u72 72),Z7825,Z340⟩,⟨Z1406,(R Z4831 u72 72),Z1406,Z1406⟩,⟨(R u45 Z2298 45),(R Z5410 u20 20),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3044,Z6588,Z3044,Z3044⟩⟩,⟨⟨Z671,Z4132,Z671,Z671⟩,⟨(R u93 Z1528 93),(R (R (R Z4941 u12 12) u20 20) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2474 80),Z5606,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u128 Z3242 128),Z6850,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z981,Z4436,Z981,Z981⟩,⟨(R u36 Z1828 36),(R (R Z5027 u12 12) u76 76),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2616 113),Z5852,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3505,Z7147,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z139,Z3830,Z7716,Z139⟩,⟨(R u93 Z1292 93),(R (R (R Z4745 u12 12) u72 72) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2183 u98 98),Z5295,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2959,Z6384,Z2959,Z2959⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4056 u12 12) u76 76),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1441,(R (R Z4868 u72 72) u103 103),Z1441,Z1441⟩,⟨(R u109 Z2324 109),(R Z5486 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3067,Z6630,Z3067,Z3067⟩⟩,⟨⟨(R u80 Z759 80),Z4236,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1567 29),(R (R Z4960 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),(R Z5684 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 (R u120 Z3310 120) 128),Z6921,(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨Z1035,Z4508,Z1035,Z1035⟩,⟨(R u109 Z1917 109),(R (R Z5046 u12 12) u76 76),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),(R Z5992 u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3582,Z7267,Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3596,Z7312,(R u1 Z7 1)⟩,⟨(R Z1041 u88 88),Z4543,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1940,(R (R Z5055 u12 12) u76 76),Z1940,Z1940⟩,⟨Z2752,Z6006,Z2752,Z2752⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3856,(R Z7734 u98 98),(R (R Z190 u72 72) u100 100)⟩,⟨Z1309,(R Z4753 u72 72),Z1309,Z1309⟩,⟨(R Z2188 u98 98),Z5305,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2975,(R Z6410 u98 98),Z2975,Z2975⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4063 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1450,(R (R Z4880 u72 72) u103 103),Z1450,Z1450⟩,⟨(R u45 Z2330 45),Z5501,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3077 u64 64),Z6654,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u80 Z819 80),Z4251,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1582 93),(R (R Z4966 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),Z5691,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3323,Z6960,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3680,(R Z7525 u98 98),(R u65 Z27 65)⟩,⟨Z1120,(R Z4624 u103 103),Z1120,Z1120⟩,⟨Z1989,Z5133,Z1989,Z1989⟩,⟨Z2780,Z6080,Z2780,Z2780⟩⟩,⟨⟨Z262,Z3880,(R Z7756 u98 98),Z262⟩,⟨Z1351,(R (R Z4784 u20 20) u72 72),Z1351,Z1351⟩,⟨Z2223,(R (R Z5332 u20 20) u103 103),Z2223,Z2223⟩,⟨Z2995,Z6504,Z2995,Z2995⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4087 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),Z5530,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3094,Z6723,Z3094,Z3094⟩⟩,⟨⟨(R Z906 u20 20),(R Z4340 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4985 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z5750,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3390,Z7010,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R Z7590 u98 98),(R u1 Z45 1)⟩,⟨(R u24 Z1158 24),Z4668,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u36 Z2048 36),Z5191,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2831,Z6146,Z2831,Z2831⟩⟩,⟨⟨(R Z297 u72 72),(R Z3992 u72 72),Z7799,(R Z297 u72 72)⟩,⟨Z1380,(R Z4813 u72 72),Z1380,Z1380⟩,⟨(R u36 Z2253 36),(R Z5368 u20 20),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3028,(R Z6556 u98 98),Z3028,Z3028⟩⟩,⟨⟨Z557,(R (R Z4110 u12 12) u76 76),Z557,Z557⟩,⟨(R u29 Z1501 29),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),Z5586,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3181 u64 64),Z6833,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z959 u20 20),Z4404,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1815 u100 100),(R (R Z5005 u12 12) u76 76),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2588 49),(R Z5823 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3464,Z7125,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,Z7699,(R u1 Z104 1)⟩,⟨(R u24 Z1215 24),(R (R (R Z4733 u12 12) u72 72) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2151,Z5253,Z2151,Z2151⟩,⟨(R u113 Z2927 113),Z6260,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4040 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1411,(R (R Z4841 u72 72) u103 103),Z1411,Z1411⟩,⟨(R u109 Z2313 109),Z5429,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3049,Z6603,Z3049,Z3049⟩⟩,⟨⟨(R u80 Z710 80),Z4180,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z4947 u12 12) u20 20) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z5638,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 Z3294 128),Z6858,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z986,Z4452,Z986,Z986⟩,⟨(R u36 Z1833 36),(R (R (R Z5033 u12 12) u76 76) u103 103),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u120 Z2659 120),Z5867,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3531,Z7156,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3616,(R Z7354 u98 98),(R u1 Z13 1)⟩,⟨(R u93 Z1070 93),Z4596,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1948,(R Z5073 u20 20),Z1948,Z1948⟩,⟨(R u120 Z2763 120),Z6016,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z194,Z3860,(R Z7738 u98 98),Z194⟩,⟨Z1327,(R Z4765 u72 72),Z1327,Z1327⟩,⟨Z2199,Z5312,Z2199,Z2199⟩,⟨Z2982,Z6420,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4068 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1462 u76 76),(R Z4887 u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2334 45),Z5508,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3082,Z6664,Z3082,Z3082⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4266 u20 20),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1592 93),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),Z5701,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3335,Z6985,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3706,Z7537,(R u65 Z31 65)⟩,⟨Z1140,(R Z4632 u103 103),Z1140,Z1140⟩,⟨Z1999,Z5163,Z1999,Z1999⟩,⟨Z2802,Z6093,Z2802,Z2802⟩⟩,⟨⟨Z268,Z3884,Z7770,Z268⟩,⟨Z1356,(R (R Z4788 u20 20) u72 72),Z1356,Z1356⟩,⟨Z2236,(R Z5338 u20 20),Z2236,Z2236⟩,⟨Z2999,(R Z6536 u98 98),Z2999,Z2999⟩⟩,⟨⟨(R Z511 u76 76),(R (R (R Z4092 u12 12) u76 76) u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1488 93),(R (R Z4915 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2384 45),Z5539,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3098,(R Z6738 u98 98),Z3098,Z3098⟩⟩,⟨⟨Z922,Z4364,Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4990 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R Z5790 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3417,Z7025,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,Z7607,(R u65 Z66 65)⟩,⟨Z1187,Z4688,Z1187,Z1187⟩,⟨Z2083,(R Z5214 u103 103),Z2083,Z2083⟩,⟨(R u120 Z2869 120),Z6156,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z309,(R Z4004 u72 72),Z7806,Z309⟩,⟨Z1395,(R (R Z4818 u72 72) u103 103),Z1395,Z1395⟩,⟨Z2269,(R Z5385 u20 20),Z2269,Z2269⟩,⟨Z3034,Z6572,Z3034,Z3034⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4115 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1505 29),(R (R Z4934 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2457 u16 16),Z5595,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3209,(R Z6840 u98 98),Z3209,Z3209⟩⟩,⟨⟨Z968,Z4416,Z968,Z968⟩,⟨(R u36 Z1821 36),(R (R Z5010 u12 12) u76 76),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2603 113),(R Z5830 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3489,(R Z7131 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,Z7706,(R u65 Z118 65)⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R (R Z4737 u12 12) u72 72) u76 76),(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,⟨Z2158,(R Z5277 u103 103),Z2158,Z2158⟩,⟨(R u113 Z2939 113),Z6360,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4046 u72 72),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1417,(R Z4847 u72 72),Z1417,Z1417⟩,⟨(R u109 Z2317 109),Z5449,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3054,Z6610,Z3054,Z3054⟩⟩,⟨⟨(R Z746 u16 16),Z4200,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z4952 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2495 49),(R Z5655 u103 103),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u128 (R u120 Z3299 120) 128),Z6867,(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨Z1019,Z4480,Z1019,Z1019⟩,⟨(R u36 Z1837 36),(R (R Z5037 u12 12) u76 76),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u120 Z2672 120),Z5960,(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3555,Z7209,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,Z7375,(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),Z4611,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1972 u98 98),Z5097,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u120 Z2771 120),Z6046,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R Z7743 u98 98),(R u65 Z221 65)⟩,⟨Z1337,(R Z4771 u72 72),Z1337,Z1337⟩,⟨Z2211,(R Z5318 u20 20),Z2211,Z2211⟩,⟨Z2987,Z6430,Z2987,Z2987⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4075 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1468 29),(R Z4902 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),Z5518,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3086,Z6681,Z3086,Z3086⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4310 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,(R (R Z4976 u12 12) u76 76),Z1606,Z1606⟩,⟨Z2522,Z5722,Z2522,Z2522⟩,⟨Z3351,Z6990,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,Z7542,(R u1 Z36 1)⟩,⟨(R Z1145 u88 88),(R Z4644 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2032,Z5173,Z2032,Z2032⟩,⟨(R Z2811 u56 56),Z6120,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z283,(R (R (R Z3974 u12 12) u72 72) u76 76),Z7774,Z283⟩,⟨Z1360,(R (R Z4797 u20 20) u72 72),Z1360,Z1360⟩,⟨Z2240,(R Z5345 u20 20),Z2240,Z2240⟩,⟨Z3009,(R Z6542 u98 98),Z3009,Z3009⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4098 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1492 93),(R (R Z4920 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z5557,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6746,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z927,Z4370,Z927,Z927⟩,⟨(R u36 Z1770 36),(R (R Z4995 u12 12) u76 76),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2557 113),Z5797,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3428,Z7061,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z88,Z3764,Z7614,Z88⟩,⟨(R Z1196 u88 88),Z4704,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),Z5232,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u128 (R u120 Z2877 120) 128),Z6182,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z323,(R (R Z4020 u72 72) u103 103),Z7820,Z323⟩,⟨Z1402,(R Z4827 u72 72),Z1402,Z1402⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5398 u20 20),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3041,Z6580,Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4119 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),(R (R (R Z4938 u12 12) u20 20) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5601,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),(R Z6844 u98 98),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z972,Z4427,Z972,Z972⟩,⟨(R u36 Z1825 36),(R (R Z5023 u12 12) u76 76),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2613 113),Z5845,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3500,Z7143,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,Z7712,(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z4742 u12 12) u72 72) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2174,(R Z5287 u103 103),Z2174,Z2174⟩,⟨Z2952,Z6378,Z2952,Z2952⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4052 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z4852 u72 72),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2321 109),(R Z5473 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3061,Z6620,Z3061,Z3061⟩⟩,⟨⟨(R u80 Z756 80),(R Z4224 u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1564 29),(R (R Z4957 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2504 49),Z5675,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨(R u128 Z3306 128),Z6893,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z1029,Z4494,Z1029,Z1029⟩,⟨Z1894,(R (R Z5042 u12 12) u76 76),Z1894,Z1894⟩,⟨(R u113 Z2708 113),Z5980,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3572,(R Z7251 u98 98),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,Z7517,(R u65 Z23 65)⟩,⟨(R u24 Z1107 24),Z4618,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1976 u98 98),Z5103,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u120 Z2775 120),Z6066,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3876,(R Z7748 u98 98),(R u65 Z233 65)⟩,⟨Z1344,(R Z4779 u72 72),Z1344,Z1344⟩,⟨Z2218,(R Z5325 u20 20),Z2218,Z2218⟩,⟨Z2991,Z6444,Z2991,Z2991⟩⟩,⟨⟨Z502,(R (R Z4079 u12 12) u76 76),Z502,Z502⟩,⟨(R u29 Z1473 29),(R (R Z4906 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2360 109),Z5525,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3090 128),Z6704,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4324,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z4980 u12 12) u76 76),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2526 49),(R Z5731 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3373,(R Z6995 u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z7559,(R u1 Z40 1)⟩,⟨(R u24 Z1153 24),Z4656,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2039,Z5184,Z2039,Z2039⟩,⟨(R u120 Z2818 120),Z6133,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z293,(R Z3984 u72 72),Z7780,Z293⟩,⟨Z1369,(R Z4804 u72 72),Z1369,Z1369⟩,⟨(R u36 Z2244 36),(R (R Z5355 u20 20) u103 103),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3017,(R Z6548 u98 98),Z3017,Z3017⟩⟩,⟨⟨Z551,(R (R Z4102 u12 12) u76 76),Z551,Z551⟩,⟨(R u93 Z1496 93),(R (R Z4924 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2398 45),Z5572,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3158,(R Z6829 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z934,Z4388,Z934,Z934⟩,⟨Z1811,(R (R Z5000 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u49 Z2577 49),Z5808,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3456,Z7099,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3771,(R Z7690 u98 98),(R u1 Z99 1)⟩,⟨Z1200,Z4726,Z1200,Z1200⟩,⟨(R u109 Z2128 109),Z5246,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6210,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z343,(R Z4028 u72 72),Z7830,Z343⟩,⟨Z1407,(R Z4835 u72 72),Z1407,Z1407⟩,⟨(R u45 Z2299 45),(R Z5411 u20 20),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3045,Z6592,Z3045,Z3045⟩⟩,⟨⟨(R Z692 u16 16),Z4136,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1529 93),(R (R (R Z4943 u12 12) u20 20) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z5607,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3245 128),Z6851,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z982,(R Z4440 u103 103),Z982,Z982⟩,⟨(R u36 Z1829 36),(R (R Z5028 u12 12) u76 76),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2617 113),Z5854,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3506,Z7148,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3842,Z7725,Z141⟩,⟨(R u93 Z1293 93),(R (R (R Z4746 u12 12) u72 72) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2184 u98 98),Z5298,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2962,Z6388,Z2962,Z2962⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4058 u12 12) u20 20) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1443,(R Z4869 u72 72),Z1443,Z1443⟩,⟨(R u109 Z2325 109),Z5492,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3068,Z6632,Z3068,Z3068⟩⟩,⟨⟨Z776,Z4243,Z776,Z776⟩,⟨(R u29 Z1568 29),(R (R Z4961 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),(R Z5685 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 Z3313 128),Z6927,(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨(R Z1036 u88 88),Z4510,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1920 u103 103),(R (R Z5048 u12 12) u76 76),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2731,Z5996,Z2731,Z2731⟩,⟨Z3585,Z7269,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,Z7313,(R u1 Z8 1)⟩,⟨Z1042,(R Z4591 u103 103),Z1042,Z1042⟩,⟨Z1943,(R (R Z5056 u12 12) u76 76),Z1943,Z1943⟩,⟨Z2754,Z6008,Z2754,Z2754⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3857,(R Z7735 u98 98),(R (R Z191 u76 76) u100 100)⟩,⟨Z1321,(R Z4756 u72 72),Z1321,Z1321⟩,⟨Z2189,Z5306,Z2189,Z2189⟩,⟨Z2976,(R Z6412 u98 98),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4064 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,(R (R Z4881 u72 72) u103 103),Z1452,Z1452⟩,⟨(R u45 Z2331 45),Z5502,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3078 u64 64),Z6656,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4252,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1583 93),(R (R Z4967 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2513 113),Z5693,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,(R Z6982 u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3684,Z7531,(R u65 Z28 65)⟩,⟨Z1127,(R Z4626 u103 103),Z1127,Z1127⟩,⟨Z1990,Z5136,Z1990,Z1990⟩,⟨Z2785,Z6082,Z2785,Z2785⟩⟩,⟨⟨Z263,Z3881,(R Z7757 u98 98),Z263⟩,⟨Z1353,(R (R Z4785 u20 20) u72 72),Z1353,Z1353⟩,⟨Z2224,(R Z5334 u20 20),Z2224,Z2224⟩,⟨Z2996,Z6512,Z2996,Z2996⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4088 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2365 109),Z5531,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u128 Z3095 128),Z6724,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R Z907 u20 20),Z4343,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4986 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),Z5751,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3395,Z7011,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,Z7597,(R u65 Z62 65)⟩,⟨Z1164,Z4671,Z1164,Z1164⟩,⟨(R Z2054 u56 56),Z5192,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z2839 u103 103),Z6148,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z299 u72 72),(R Z3994 u72 72),Z7800,(R Z299 u72 72)⟩,⟨Z1382,(R Z4814 u72 72),Z1382,Z1382⟩,⟨Z2254,(R Z5370 u20 20),Z2254,Z2254⟩,⟨Z3029,(R Z6560 u98 98),Z3029,Z3029⟩⟩,⟨⟨Z558,(R (R Z4111 u12 12) u76 76),Z558,Z558⟩,⟨(R u29 Z1502 29),(R (R Z4930 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),Z5589,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3182 u64 64),Z6836,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z960 u20 20),Z4410,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1817 u103 103),(R (R Z5006 u12 12) u76 76),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2590 49),(R Z5825 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3465,(R Z7128 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3797,Z7702,(R u65 Z115 65)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R (R Z4734 u12 12) u72 72) u76 76),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z2152,Z5255,Z2152,Z2152⟩,⟨(R u113 Z2928 113),Z6270,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4042 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1412,(R Z4842 u72 72),Z1412,Z1412⟩,⟨(R u109 Z2314 109),Z5434,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3050,Z6604,Z3050,Z3050⟩⟩,⟨⟨(R u80 Z712 80),Z4184,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1535 93),(R (R (R Z4949 u12 12) u20 20) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),Z5651,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 (R u120 Z3295 120) 128),Z6861,(R u128 (R u120 Z3295 120) 128),(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨Z988,Z4458,Z988,Z988⟩,⟨(R u36 Z1834 36),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u120 Z2661 120),Z5868,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3545,Z7165,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3618,Z7362,(R u1 Z14 1)⟩,⟨(R u93 Z1076 93),Z4602,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1954,(R Z5083 u20 20),Z1954,Z1954⟩,⟨(R u120 Z2764 120),Z6020,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z195 1),Z3861,(R Z7739 u98 98),(R u1 Z195 1)⟩,⟨Z1329,(R Z4766 u72 72),Z1329,Z1329⟩,⟨Z2205,(R Z5313 u20 20),Z2205,Z2205⟩,⟨Z2984,Z6424,Z2984,Z2984⟩⟩,⟨⟨Z455,(R (R Z4070 u12 12) u76 76),Z455,Z455⟩,⟨(R Z1463 u76 76),(R Z4895 u72 72),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2335 45),Z5509,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3083 128),Z6668,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4278 u20 20),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1593 93),(R (R Z4972 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2518 113),Z5705,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3337,Z6986,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,Z7539,(R u65 Z32 65)⟩,⟨(R Z1142 u88 88),(R Z4639 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2001,Z5164,Z2001,Z2001⟩,⟨Z2805,Z6096,Z2805,Z2805⟩⟩,⟨⟨Z270,Z3885,Z7771,Z270⟩,⟨Z1357,(R (R (R Z4791 u20 20) u72 72) u103 103),Z1357,Z1357⟩,⟨Z2237,(R Z5339 u20 20),Z2237,Z2237⟩,⟨Z3000,(R Z6538 u98 98),Z3000,Z3000⟩⟩,⟨⟨Z512,(R (R Z4094 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1489 93),(R (R Z4916 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2385 45),Z5540,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3102,Z6739,Z3102,Z3102⟩⟩,⟨⟨Z923,Z4366,Z923,Z923⟩,⟨(R u36 Z1723 36),(R (R Z4991 u12 12) u76 76),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2552 113),(R Z5793 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3420,Z7029,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,Z7608,(R u65 Z67 65)⟩,⟨Z1190,Z4698,Z1190,Z1190⟩,⟨(R u45 Z2084 45),Z5216,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z6160,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z310,(R Z4014 u72 72),Z7808,Z310⟩,⟨Z1396,(R Z4823 u72 72),Z1396,Z1396⟩,⟨Z2271,(R (R Z5392 u20 20) u103 103),Z2271,Z2271⟩,⟨Z3035,Z6574,Z3035,Z3035⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4116 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z4935 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5596,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3211,(R Z6841 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z969,Z4418,Z969,Z969⟩,⟨(R u36 Z1822 36),(R (R Z5011 u12 12) u76 76),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2604 113),(R Z5831 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3491,Z7137,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,Z7707,(R u65 Z125 65)⟩,⟨Z1254,(R (R (R Z4738 u12 12) u72 72) u76 76),Z1254,Z1254⟩,⟨Z2159,Z5278,Z2159,Z2159⟩,⟨Z2942,(R Z6362 u98 98),Z2942,Z2942⟩⟩,⟨⟨Z357,(R Z4048 u72 72),Z357,Z357⟩,⟨Z1420,(R Z4848 u72 72),Z1420,Z1420⟩,⟨(R u109 Z2318 109),Z5452,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3055,Z6612,Z3055,Z3055⟩⟩,⟨⟨(R Z747 u16 16),Z4204,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z4953 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2497 49),Z5658,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u128 (R u120 Z3301 120) 128),Z6872,(R u128 (R u120 Z3301 120) 128),(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨Z1023,(R Z4483 u103 103),Z1023,Z1023⟩,⟨(R u36 Z1838 36),(R (R Z5039 u12 12) u76 76),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2678 u100 100),Z5962,(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3559,Z7240,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z7390,(R u65 Z20 65)⟩,⟨Z1091,Z4612,Z1091,Z1091⟩,⟨(R Z1973 u98 98),Z5099,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u120 Z2772 120),Z6050,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3873,(R Z7744 u98 98),(R u65 Z226 65)⟩,⟨Z1341,(R Z4772 u72 72),Z1341,Z1341⟩,⟨Z2212,(R (R Z5319 u20 20) u103 103),Z2212,Z2212⟩,⟨Z2988,Z6434,Z2988,Z2988⟩⟩,⟨⟨Z491,(R (R Z4076 u12 12) u76 76),Z491,Z491⟩,⟨(R u29 Z1469 29),(R Z4903 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2339 45),Z5519,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3087,Z6682,Z3087,Z3087⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4314,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u24 Z1611 24),(R (R Z4977 u12 12) u76 76),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2523 49),(R Z5725 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3352,(R Z6992 u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,Z7543,(R u1 Z37 1)⟩,⟨Z1146,(R Z4647 u103 103),Z1146,Z1146⟩,⟨Z2034,Z5175,Z2034,Z2034⟩,⟨(R Z2812 u56 56),Z6128,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z290,(R (R (R Z3975 u12 12) u72 72) u76 76),Z7776,Z290⟩,⟨Z1363,(R (R Z4798 u20 20) u72 72),Z1363,Z1363⟩,⟨Z2241,(R Z5347 u20 20),Z2241,Z2241⟩,⟨Z3011,(R Z6543 u98 98),Z3011,Z3011⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4099 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1493 93),(R (R (R Z4921 u12 12) u20 20) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),(R Z5563 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6772,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z929,Z4372,Z929,Z929⟩,⟨(R u36 Z1773 36),(R (R Z4996 u12 12) u76 76),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2574 u98 98),Z5800,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3451,Z7066,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,Z7625,(R u1 Z89 1)⟩,⟨(R Z1197 u88 88),Z4708,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),Z5233,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2878 120),Z6192,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z324,(R Z4023 u72 72),Z7821,Z324⟩,⟨Z1403,(R Z4829 u72 72),Z1403,Z1403⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5403 u20 20),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3042,Z6582,Z3042,Z3042⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4120 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),(R (R (R Z4939 u12 12) u20 20) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2468 80),Z5603,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3235 u64 64),Z6848,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z979,Z4434,Z979,Z979⟩,⟨(R u36 Z1826 36),(R (R Z5024 u12 12) u76 76),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2614 113),Z5850,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3501,Z7145,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,Z7714,(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2175,(R Z5289 u103 103),Z2175,Z2175⟩,⟨Z2953,Z6380,Z2953,Z2953⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4054 u12 12) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z4856 u72 72),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2322 109),Z5480,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3062,Z6622,Z3062,Z3062⟩⟩,⟨⟨(R u80 Z757 80),Z4228,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1565 29),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),Z5677,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 (R u120 Z3307 120) 128),Z6894,(R u128 (R u120 Z3307 120) 128),(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨Z1030,Z4496,Z1030,Z1030⟩,⟨(R u109 Z1905 109),(R (R Z5044 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z5988,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3575,Z7265,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R Z7522 u98 98),(R u65 Z24 65)⟩,⟨(R u24 Z1108 24),Z4619,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1983,Z5112,Z1983,Z1983⟩,⟨(R u120 Z2776 120),Z6070,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z244,Z3877,(R Z7749 u98 98),Z244⟩,⟨Z1347,(R Z4781 u72 72),Z1347,Z1347⟩,⟨Z2219,(R Z5327 u20 20),Z2219,Z2219⟩,⟨Z2992,(R Z6496 u98 98),Z2992,Z2992⟩⟩,⟨⟨Z503,(R (R Z4080 u12 12) u76 76),Z503,Z503⟩,⟨(R u29 Z1475 29),(R (R Z4907 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2361 109),Z5526,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 Z3091 128),Z6713,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4334,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z4982 u12 12) u76 76),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2527 49),Z5735,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3375,Z7001,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,Z7585,(R u1 Z41 1)⟩,⟨(R u24 Z1154 24),Z4662,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u36 Z2041 36),Z5185,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u120 Z2820 120),Z6136,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z3986 u20 20) u72 72),Z7785,(R Z294 u72 72)⟩,⟨Z1370,(R (R Z4805 u72 72) u103 103),Z1370,Z1370⟩,⟨(R u36 Z2247 36),(R Z5358 u20 20),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3018,(R Z6550 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z554,(R (R Z4103 u12 12) u76 76),Z554,Z554⟩,⟨(R u93 Z1497 93),(R (R Z4925 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),Z5574,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3175,Z6830,Z3175,Z3175⟩⟩,⟨⟨Z936,(R Z4391 u103 103),Z936,Z936⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5001 u12 12) u76 76),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2578 49),Z5816,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3458,Z7100,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R Z7691 u98 98),(R u1 Z100 1)⟩,⟨(R u24 Z1203 24),Z4730,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2133,Z5249,Z2133,Z2133⟩,⟨Z2893,Z6212,Z2893,Z2893⟩⟩,⟨⟨(R Z347 u72 72),(R Z4030 u72 72),Z7835,(R Z347 u72 72)⟩,⟨Z1408,(R Z4836 u72 72),Z1408,Z1408⟩,⟨(R u45 Z2301 45),(R Z5415 u20 20),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3046,Z6596,Z3046,Z3046⟩⟩,⟨⟨(R Z694 u16 16),Z4156,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1531 93),(R (R (R (R Z4944 u12 12) u20 20) u76 76) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u128 Z2478 128),Z5623,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3263,Z6854,Z3263,Z3263⟩⟩,⟨⟨Z983,Z4442,Z983,Z983⟩,⟨(R u36 Z1830 36),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2626,Z5855,Z2626,Z2626⟩,⟨Z3519,Z7150,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3845,Z7727,(R (R Z162 u12 12) u20 20)⟩,⟨(R u93 Z1299 93),(R (R (R Z4748 u12 12) u72 72) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2185,Z5301,Z2185,Z2185⟩,⟨Z2964,Z6392,Z2964,Z2964⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4059 u12 12) u20 20) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1444,(R Z4873 u72 72),Z1444,Z1444⟩,⟨(R u109 Z2326 109),Z5493,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3072,Z6634,Z3072,Z3072⟩⟩,⟨⟨(R u80 Z806 80),Z4244,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1569 29),(R (R Z4963 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2509 113),(R Z5686 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3318,Z6948,Z3318,Z3318⟩⟩,⟨⟨(R Z1037 u88 88),Z4519,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1924,(R (R Z5049 u12 12) u76 76),Z1924,Z1924⟩,⟨Z2734,Z5998,Z2734,Z2734⟩,⟨Z3589,Z7275,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3614,Z7318,(R u1 Z11 1)⟩,⟨(R u29 Z1044 29),(R Z4592 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1945,Z5061,Z1945,Z1945⟩,⟨(R Z2757 u56 56),Z6010,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3858,(R Z7736 u98 98),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1322,(R (R Z4760 u72 72) u103 103),Z1322,Z1322⟩,⟨Z2197,Z5310,Z2197,Z2197⟩,⟨Z2978,Z6416,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4066 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1454,(R (R Z4882 u72 72) u103 103),Z1454,Z1454⟩,⟨(R u45 Z2332 45),Z5506,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3079 128),Z6658,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4258 u20 20),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1590 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z5699,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3331,Z6983,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,Z7532,(R u65 Z29 65)⟩,⟨Z1128,(R Z4627 u103 103),Z1128,Z1128⟩,⟨Z1993,Z5146,Z1993,Z1993⟩,⟨Z2787,Z6084,Z2787,Z2787⟩⟩,⟨⟨Z265,Z3882,(R Z7761 u98 98),Z265⟩,⟨Z1354,(R (R Z4786 u20 20) u72 72),Z1354,Z1354⟩,⟨Z2225,(R Z5335 u20 20),Z2225,Z2225⟩,⟨Z2997,Z6524,Z2997,Z2997⟩⟩,⟨⟨(R Z508 u76 76),(R (R (R Z4089 u12 12) u76 76) u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1486 93),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,Z5533,Z2382,Z2382⟩,⟨(R u128 Z3096 128),Z6729,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z920,Z4346,Z920,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4988 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z5752,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3399,Z7014,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,Z7603,(R u65 Z63 65)⟩,⟨Z1167,Z4682,Z1167,Z1167⟩,⟨(R u120 Z2070 120),(R Z5203 u20 20),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2867 120),Z6150,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z300,(R Z3996 u72 72),Z7801,Z300⟩,⟨Z1391,(R Z4815 u72 72),Z1391,Z1391⟩,⟨(R u36 Z2256 36),(R Z5372 u20 20),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3031,(R Z6564 u98 98),Z3031,Z3031⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4112 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1503 29),(R (R Z4931 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,(R Z5590 u103 103),Z2435,Z2435⟩,⟨Z3183,Z6837,Z3183,Z3183⟩⟩,⟨⟨Z962,Z4412,Z962,Z962⟩,⟨(R u36 Z1819 36),(R (R Z5007 u12 12) u76 76),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2591 49),(R Z5827 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3467,(R Z7129 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,Z7703,(R u65 Z116 65)⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R (R (R Z4735 u12 12) u20 20) u72 72) u76 76),(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨Z2156,Z5256,Z2156,Z2156⟩,⟨(R u113 Z2933 113),Z6272,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4043 u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1413,(R Z4844 u72 72),Z1413,Z1413⟩,⟨(R u109 Z2315 109),Z5438,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3051,Z6606,Z3051,Z3051⟩⟩,⟨⟨Z722,Z4194,Z722,Z722⟩,⟨(R u93 Z1536 93),(R (R (R Z4950 u12 12) u20 20) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2492 49),Z5652,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u128 Z3297 128),Z6863,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨Z1017,Z4466,Z1017,Z1017⟩,⟨(R u36 Z1835 36),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u120 Z2665 120),Z5872,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3546,Z7207,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,Z7370,(R u1 Z16 1)⟩,⟨(R u93 Z1077 93),Z4603,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1960,Z5090,Z1960,Z1960⟩,⟨Z2769,Z6024,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z206 1),Z3863,(R Z7741 u98 98),(R u1 Z206 1)⟩,⟨Z1330,(R Z4767 u72 72),Z1330,Z1330⟩,⟨Z2209,(R Z5314 u20 20),Z2209,Z2209⟩,⟨Z2985,Z6426,Z2985,Z2985⟩⟩,⟨⟨Z459,(R (R Z4071 u12 12) u76 76),Z459,Z459⟩,⟨(R Z1464 u76 76),(R Z4897 u72 72),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2336 45),Z5510,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 Z3084 128),Z6674,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4296 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z4973 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2519 113),Z5707,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3339,Z6987,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,Z7540,(R u65 Z34 65)⟩,⟨(R Z1143 u88 88),(R Z4640 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2030,(R Z5170 u103 103),Z2030,Z2030⟩,⟨Z2807,Z6114,Z2807,Z2807⟩⟩,⟨⟨Z281,Z3886,Z7772,Z281⟩,⟨Z1358,(R (R Z4794 u20 20) u72 72),Z1358,Z1358⟩,⟨Z2238,(R Z5341 u20 20),Z2238,Z2238⟩,⟨Z3005,(R Z6540 u98 98),Z3005,Z3005⟩⟩,⟨⟨Z525,(R (R Z4095 u12 12) u76 76),Z525,Z525⟩,⟨(R u93 Z1490 93),(R (R Z4918 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),Z5541,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6740,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z924,Z4368,Z924,Z924⟩,⟨Z1737,(R (R Z4993 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u113 Z2553 113),(R Z5794 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3422,Z7047,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,Z7609,(R u65 Z69 65)⟩,⟨Z1193,Z4700,Z1193,Z1193⟩,⟨Z2107,Z5222,Z2107,Z2107⟩,⟨(R u120 Z2872 120),Z6164,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z315,(R Z4015 u72 72),Z7809,Z315⟩,⟨Z1400,(R Z4824 u72 72),Z1400,Z1400⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5394 u20 20) u103 103),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3037,Z6576,Z3037,Z3037⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4117 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),(R (R Z4936 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5599,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3232 u64 64),(R Z6842 u98 98),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z970,Z4420,Z970,Z970⟩,⟨(R u36 Z1823 36),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2605 113),(R Z5835 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3495,Z7138,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3818,Z7709,(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2165,Z5282,Z2165,Z2165⟩,⟨Z2946,(R Z6364 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4050 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1426,(R Z4850 u72 72),Z1426,Z1426⟩,⟨(R u109 Z2319 109),(R Z5456 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3056,Z6614,Z3056,Z3056⟩⟩,⟨⟨(R Z748 u16 16),Z4208,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z4954 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2500 49),Z5661,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u128 (R u120 Z3304 120) 128),Z6876,(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨Z1024,(R Z4484 u103 103),Z1024,Z1024⟩,⟨Z1871,(R (R Z5040 u12 12) u76 76),Z1871,Z1871⟩,⟨Z2681,Z5968,Z2681,Z2681⟩,⟨Z3564,Z7245,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7493,(R u65 Z21 65)⟩,⟨Z1095,Z4614,Z1095,Z1095⟩,⟨Z1974,Z5101,Z1974,Z1974⟩,⟨(R u120 Z2773 120),Z6060,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R Z7745 u98 98),(R u65 Z227 65)⟩,⟨Z1342,(R Z4775 u72 72),Z1342,Z1342⟩,⟨Z2214,(R Z5321 u20 20),Z2214,Z2214⟩,⟨Z2989,Z6436,Z2989,Z2989⟩⟩,⟨⟨Z492,(R (R Z4077 u12 12) u76 76),Z492,Z492⟩,⟨(R u29 Z1471 29),(R (R Z4904 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2356 109),Z5521,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3088,Z6683,Z3088,Z3088⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4316,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4978 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R Z5729 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R Z6993 u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,Z7544,(R u1 Z38 1)⟩,⟨(R Z1147 u88 88),(R Z4648 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u36 Z2035 36),Z5176,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u120 Z2815 120),(R Z6130 u98 98),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z291,(R (R (R Z3976 u12 12) u72 72) u76 76),Z7778,Z291⟩,⟨Z1364,(R Z4799 u72 72),Z1364,Z1364⟩,⟨Z2242,(R Z5350 u20 20),Z2242,Z2242⟩,⟨Z3012,(R Z6544 u98 98),Z3012,Z3012⟩⟩,⟨⟨Z538,(R (R Z4100 u12 12) u76 76),Z538,Z538⟩,⟨(R u93 Z1494 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2396 45),Z5569,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6798,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z932,Z4374,Z932,Z932⟩,⟨(R u36 Z1774 36),(R (R Z4997 u12 12) u76 76),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2575,Z5802,Z2575,Z2575⟩,⟨Z3452,Z7087,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R Z7688 u98 98),(R u1 Z91 1)⟩,⟨(R Z1198 u88 88),Z4723,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5239 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 (R u120 Z2880 120) 128),(R Z6196 u98 98),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z325,(R Z4024 u72 72),Z7824,Z325⟩,⟨Z1404,(R (R Z4830 u72 72) u103 103),Z1404,Z1404⟩,⟨(R u45 Z2297 45),(R Z5409 u20 20),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3043,Z6584,Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4130,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),(R (R (R Z4940 u12 12) u20 20) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z5605,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3237,Z6849,Z3237,Z3237⟩⟩,⟨⟨Z980,Z4435,Z980,Z980⟩,⟨(R u36 Z1827 36),(R (R Z5026 u12 12) u76 76),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2615 113),Z5851,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3503,Z7146,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3825,Z7715,(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z4744 u12 12) u72 72) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2178,(R Z5290 u103 103),Z2178,Z2178⟩,⟨Z2958,Z6382,Z2958,Z2958⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4055 u12 12) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1440,(R Z4857 u72 72),Z1440,Z1440⟩,⟨(R u109 Z2323 109),(R Z5483 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3066,Z6624,Z3066,Z3066⟩⟩,⟨⟨(R u80 Z758 80),Z4234,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1566 29),(R (R Z4959 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),(R Z5682 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 (R u120 Z3308 120) 128),Z6911,(R u128 (R u120 Z3308 120) 128),(R u128 (R u120 Z3308 120) 128)⟩⟩,⟨⟨Z1031,Z4502,Z1031,Z1031⟩,⟨(R u109 Z1906 109),(R (R Z5045 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),(R Z5990 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3581,Z7266,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R Z7523 u98 98),(R u65 Z25 65)⟩,⟨(R u24 Z1111 24),Z4620,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1984,Z5113,Z1984,Z1984⟩,⟨Z2778,Z6072,Z2778,Z2778⟩⟩,⟨⟨Z247,Z3878,(R Z7750 u98 98),Z247⟩,⟨Z1348,(R Z4782 u72 72),Z1348,Z1348⟩,⟨Z2221,(R Z5328 u20 20),Z2221,Z2221⟩,⟨Z2993,Z6500,Z2993,Z2993⟩⟩,⟨⟨Z504,(R (R Z4085 u12 12) u76 76),Z504,Z504⟩,⟨(R u29 Z1476 29),(R (R Z4908 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2362 109),Z5527,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3092,Z6720,Z3092,Z3092⟩⟩,⟨⟨Z883,Z4336,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),Z5736,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3382,Z7003,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R Z7588 u98 98),(R u1 Z42 1)⟩,⟨(R u24 Z1155 24),Z4663,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u36 Z2043 36),Z5186,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u120 Z2822 120),Z6138,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z3988 u20 20) u72 72),Z7789,(R Z295 u72 72)⟩,⟨Z1375,(R Z4810 u72 72),Z1375,Z1375⟩,⟨Z2248,(R Z5360 u20 20),Z2248,Z2248⟩,⟨Z3021,(R Z6552 u98 98),Z3021,Z3021⟩⟩,⟨⟨Z555,(R (R Z4104 u12 12) u76 76),Z555,Z555⟩,⟨(R u93 Z1498 93),(R (R Z4926 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2412 109),Z5576,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3179 u64 64),Z6831,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4392 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5003 u12 12) u76 76),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2579 49),(R Z5820 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3460,Z7120,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,Z7697,(R u1 Z102 1)⟩,⟨(R u24 Z1204 24),Z4731,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2136,(R Z5250 u103 103),Z2136,Z2136⟩,⟨(R u49 Z2895 49),Z6224,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4032 u72 72),Z7844,(R (R Z348 u72 72) u103 103)⟩,⟨Z1409,(R Z4838 u72 72),Z1409,Z1409⟩,⟨(R u45 Z2302 45),(R Z5416 u20 20),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3047,Z6601,Z3047,Z3047⟩⟩,⟨⟨(R Z695 u16 16),(R Z4160 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1532 93),(R (R (R Z4945 u12 12) u20 20) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2479 80),(R Z5629 u103 103),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u128 Z3291 128),Z6856,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z984,Z4446,Z984,Z984⟩,⟨(R u36 Z1831 36),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2628,Z5856,Z2628,Z2628⟩,⟨Z3525,Z7154,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3854,Z7730,(R (R Z188 u72 72) u76 76)⟩,⟨Z1304,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1304,Z1304⟩,⟨(R Z2186 u98 98),Z5302,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2965,Z6396,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4060 u12 12) u20 20) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1446,(R Z4874 u72 72),Z1446,Z1446⟩,⟨(R u109 Z2328 109),Z5497,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3073 u64 64),Z6640,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u80 Z807 80),Z4247,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1580 93),(R (R Z4964 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z5688,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3319,Z6951,Z3319,Z3319⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4523 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1936,(R (R Z5050 u12 12) u76 76),Z1936,Z1936⟩,⟨Z2742,Z6000,Z2742,Z2742⟩,⟨Z3591,Z7285,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33037 ok33037)
