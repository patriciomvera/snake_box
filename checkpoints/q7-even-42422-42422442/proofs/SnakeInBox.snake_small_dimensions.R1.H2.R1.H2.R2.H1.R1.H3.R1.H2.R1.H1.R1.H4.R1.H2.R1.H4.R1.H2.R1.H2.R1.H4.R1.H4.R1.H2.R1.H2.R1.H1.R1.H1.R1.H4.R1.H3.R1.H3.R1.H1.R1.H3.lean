import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s25745 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408241) (lf 57349) (lf 57349)) (node (lf 57728185999399) (lf 711654508668895260) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114947084) (lf 1144037459110920256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 9445705818034183798792) (lf 15906726091) (lf 15906726091))) (node (node (lf 9740205152082650513412) (lf 810734798842003486) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9002857884217955877012) (lf 963857187447603230) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 1130481581190922252) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798700558169410289718) (lf 107764488110136) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 86321931657363) (lf 112155286855744) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227824150015983770) (lf 112155823800360) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 15973179502) (lf 1663131) (lf 1663131)) (node (lf 141304291885280) (lf 7969885260326791331908) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 7969822186296669536392) (lf 7895909108658213191704) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8486466154191170060422) (lf 12080119860) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876163) (lf 1130537661385048152) (lf 1876163) (lf 1876163)) (lf 3440961))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856059404) (lf 10469343260) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7449747527) (lf 13690896460) (lf 7449747527) (lf 7449747527)) (node (lf 1135037413930598604) (lf 7305793436785970806798) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 24740957888517) (lf 2953117731) (lf 24740957888517) (lf 24740957888517)) (node (lf 135801968320663) (lf 918821190502973470) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 936833944174329870) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072827) (lf 114362497499206) (lf 2072827) (lf 2072827))) (node (node (lf 47830836371475) (lf 1135017070347386952) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564735) (lf 1144052852273938472) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 1130522264866586662) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 9445795923012080205892) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663780156267462668) (lf 819738698689380376) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57730333745221) (lf 138550545711156) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258149) (lf 1153059509691744372) (lf 7047258149) (lf 7047258149)) (lf 3408201))) (node (node (node (lf 10000375941) (lf 918841536568459288) (lf 10000375941) (lf 10000375941)) (node (lf 12282405043) (lf 918820090991345692) (lf 12282405043) (lf 12282405043)) (node (lf 663625) (lf 16912449620) (lf 663625) (lf 663625)) (node (lf 8657936489) (lf 7969822183543728963604) (lf 8657936489) (lf 8657936489))) (node (node (lf 10671480971) (lf 112163272884268) (lf 10671480971) (lf 10671480971)) (node (lf 31339638497305) (lf 1134993975838146590) (lf 31339638497305) (lf 31339638497305)) (node (lf 12691792317210438467608) (lf 1153059503249293332) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9445872513900345000124) (lf 134154915053656) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118209782210711) (lf 123158389325908) (lf 118209782210711) (lf 118209782210711)) (node (lf 1441222253865320508) (lf 123151745286188) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 15101321375) (lf 891820486613844036) (lf 15101321375) (lf 15101321375)) (node (lf 3440925) (lf 9445777915210640457808) (lf 3440925) (lf 3440925))) (node (node (lf 999886538786652302) (lf 83568521379864) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 119310502125705) (lf 9371864823832450269238) (lf 119310502125705) (lf 119310502125705)) (node (lf 15369543845) (lf 129751499767816) (lf 15369543845) (lf 15369543845)) (lf 3359063))) (node (node (node (lf 4765048839) (lf 85766403784732) (lf 4765048839) (lf 4765048839)) (node (lf 101716973740181) (lf 117658213859356) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369477) (lf 10402988040) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724936101522781798452) (lf 101166076067876) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 114358739894408) (lf 1008905279020367907) (lf 114358739894408) (lf 114358739894408)) (node (lf 417835) (lf 963869282075574312) (lf 417835) (lf 417835)) (node (lf 778315) (lf 13288128539) (lf 778315) (lf 778315)) (node (lf 9408965512754617893054) (lf 8707610890496253411364) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 48932092846101) (lf 15033172035) (lf 48932092846101) (lf 48932092846101)) (node (lf 97926681079912863791333380) (lf 1008923970718318636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961617) (lf 1130533262130511942) (lf 123709890961617) (lf 123709890961617)) (lf 3391789)) (node (node (lf 125355399856260) (lf 1134990677303263256) (lf 125355399856260) (lf 125355399856260)) (node (lf 8560262142083443769480) (lf 1144024264971190336) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 7674728314962298044424) (lf 16040911047) (lf 16040911047)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3195253) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 85764860084252) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510062301381) (lf 918844280784126024) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 9445399575458545303564) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268778631) (lf 918821190502998046) (lf 10268778631) (lf 10268778631)) (node (lf 65424767508519) (lf 1144001175226777630) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748167) (lf 16845471756) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310323383) (lf 127555697705016) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99516339658901) (lf 1335360) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362575901) (lf 1144026463994478632) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 16510050422) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 9445624786226239815748) (lf 3187075) (lf 3187075))) (node (node (lf 253979) (lf 711652308303462424) (lf 253979) (lf 253979)) (node (lf 48933166964805) (lf 918833285667848244) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892547) (lf 1130534363923857512) (lf 1892547) (lf 1892547)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 1958059) (lf 7527082315773431414812) (lf 1958059) (lf 1958059)) (node (lf 5033746447) (lf 9298122895628379537484) (lf 5033746447) (lf 5033746447)) (node (lf 1135037413930598604) (lf 8560262105793049591822) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10537246859) (lf 112163272884264) (lf 10537246859) (lf 10537246859)) (node (lf 9076626847213796245654) (lf 10603724830) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 1071941932995690510) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 130855172161606) (lf 2072701) (lf 2072701))) (node (node (lf 100615582834835) (lf 112163272949836) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228309023) (lf 12080021548) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 1130537658029604902) (lf 6510338135) (lf 6510338135)) (node (lf 3326217) (lf 8560262136579375169606) (lf 3326217) (lf 3326217))) (node (node (lf 990878240020267148) (lf 963853888912719896) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933703852041) (lf 100061195796534) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852564549) (lf 7305577260705321746440) (lf 7852564549) (lf 7852564549)) (lf 3457357))) (node (node (node (lf 13221666949) (lf 1008913529116033048) (lf 13221666949) (lf 13221666949)) (node (lf 16308953267) (lf 1144000075715313692) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 138552827412566) (lf 6510223437) (lf 6510223437)) (node (lf 1657395038999380048) (lf 7674737328758622568468) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 1302671) (lf 123151745310764) (lf 1302671) (lf 1302671)) (node (lf 12416630964) (lf 9371909846634584522782) (lf 12416630964) (lf 12416630964)) (node (lf 123709622395033) (lf 1130511268676403222) (lf 123709622395033) (lf 123709622395033)) (node (lf 115457138711704186634747998) (lf 135255500439656) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 7896026202252887867526) (lf 138549404860500) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 581699) (lf 109956800512044) (lf 581699) (lf 581699)) (node (lf 1144037465621446814) (lf 972885277557686299) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3359007) (lf 8707908156658962727000) (lf 3359007) (lf 3359007))) (node (node (lf 319523) (lf 1134990677303099416) (lf 319523) (lf 319523)) (node (lf 114912455598217) (lf 8265105215404137693238) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274567) (lf 6789140484234552836104) (lf 7047274567) (lf 7047274567)) (lf 3490135))) (node (node (node (lf 13355786375) (lf 918841536836894748) (lf 13355786375) (lf 13355786375)) (node (lf 103916265447589) (lf 139648446742556) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610133) (lf 882790748243132424) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664576181) (lf 127554355527716) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161191059) (lf 13087703092) (lf 14161191059) (lf 14161191059)) (node (lf 1548459) (lf 1008906378532012072) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 13959913552) (lf 1810643) (lf 1810643)) (node (lf 70927023841345) (lf 8707908128071660404772) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 84122774184073) (lf 1144037459110920259) (lf 84122774184073) (lf 84122774184073)) (node (lf 1026932878649893058) (lf 1135030259721961516) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9445746397716005191888) (lf 1130538759688732742) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3391797)) (node (node (lf 10846928731713944436742) (lf 9298122867041077215256) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15772262603) (lf 1144026463994478656) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 9445615746041636225032) (lf 15503777959) (lf 15503777959)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 1400971) (lf 10469310492) (lf 1400971) (lf 1400971)) (node (lf 130305886822541) (lf 1144024264971288648) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478765) (lf 135249326424076) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 110511187370117) (lf 1008893184392585246) (lf 110511187370117) (lf 110511187370117)) (node (lf 101717107957927) (lf 9297969747952281223198) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 1130531059214909452) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050111280365750) (lf 108864805060676) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 810733705035423890) (lf 138551552344128) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8389107765) (lf 138546787287080) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 17181139072) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 9445669822222513602628) (lf 3293443) (lf 3293443))) (node (node (lf 1302683) (lf 86871619387416) (lf 1302683) (lf 1302683)) (node (lf 57729796874311) (lf 1008905279020630068) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925283) (lf 1153059508886437992) (lf 1925283) (lf 1925283)) (lf 3260741))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 1564815) (lf 9371756723147742019612) (lf 1564815) (lf 1564815)) (node (lf 12322848423588385046542) (lf 9371954907919625748556) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 17114718443) (lf 107762072190996) (lf 17114718443) (lf 17114718443))) (node (node (lf 13758472325) (lf 1597480) (lf 13758472325) (lf 13758472325)) (node (lf 35737953558581) (lf 9298059819944828796958) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603545) (lf 1130511268542185492) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672121417788) (lf 127557308317776) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 118208171548823) (lf 13691805772) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292319) (lf 100061195714604) (lf 12819292319) (lf 12819292319)) (node (lf 778327) (lf 1130517868027969592) (lf 778327) (lf 778327)) (node (lf 3162383) (lf 9076843028238220197958) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 7527082313574408159256) (lf 1302559) (lf 1302559)) (node (lf 114912455614661) (lf 1144014369366474806) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 90169080578056) (lf 16443580645) (lf 16443580645)) (lf 3408207))) (node (node (node (lf 1006706695) (lf 1135014318682636312) (lf 1006706695) (lf 1006706695)) (node (lf 31339638464533) (lf 8265060165114212745244) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206733) (lf 9372081019704308629600) (lf 15101206733) (lf 15101206733)) (node (lf 7986896979) (lf 108861718052886) (lf 7986896979) (lf 7986896979))) (node (node (lf 14026924173) (lf 1597484) (lf 14026924173) (lf 14026924173)) (node (lf 516157) (lf 139648580960286) (lf 516157) (lf 516157)) (node (lf 119311374549144) (lf 11007123492) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358953199) (lf 140753327095916) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 13745439023113) (lf 1008923975214694486) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630403) (lf 1144024264971190316) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 1130534361507938372) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522847) (lf 9076870068527682142312) (lf 3522847) (lf 3522847))) (node (node (lf 1368227) (lf 918817892505059352) (lf 1368227) (lf 1368227)) (node (lf 128107668971721) (lf 138550679928886) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798663) (lf 6789149491433807593480) (lf 7986798663) (lf 7986798663)) (lf 3359067))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025301) (lf 86867056066590) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762089264516544363790356) (lf 1130517864806744072) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 138554908754100) (lf 140748495257636) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 15944596496403) (lf 963877534855512118) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564843) (lf 524328) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 14496784472) (lf 1827027) (lf 1827027)) (node (lf 8658067553) (lf 8560118003799113007142) (lf 8658067553) (lf 8658067553))) (node (node (lf 119307280507017) (lf 17046986878) (lf 119307280507017) (lf 119307280507017)) (node (lf 1026932878448541828) (lf 819754092523339828) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1153045214564909264) (lf 1130533262801600592) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3178809)) (node (node (lf 12282290311) (lf 138548666662936) (lf 12282290311) (lf 12282290311)) (node (lf 1679437) (lf 138546787287104) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 8707754990291166740488) (lf 128108541542600) (lf 128108541542600)) (lf 3342691)))) (node (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 819740897712635932) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 138551887888456) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 118756785979406) (lf 7315497005) (lf 7315497005))) (node (node (lf 9597722763) (lf 1134996726899245086) (lf 9597722763) (lf 9597722763)) (node (lf 101717107859607) (lf 100066161770526) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 1153059502712422412) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372058511608756486326) (lf 129755526299716) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1237015) (lf 1008916278633300040) (lf 1237015) (lf 1237015)) (node (lf 12685058205) (lf 1135030259721961512) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 1130504672680280102) (lf 8389369885) (lf 8389369885)) (node (lf 3449251) (lf 8707908145663846449220) (lf 3449251) (lf 3449251))) (node (node (lf 10478020865789331144716) (lf 900803493189976088) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729259986953) (lf 9298122882434240004148) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 1130537662861443182) (lf 1876069) (lf 1876069)) (lf 3211591))) (node (node (node (lf 9463472261) (lf 734173610880778264) (lf 9463472261) (lf 9463472261)) (node (lf 16040386703) (lf 7896026204447548293148) (lf 16040386703) (lf 16040386703)) (node (lf 5436448841) (lf 14362001492) (lf 5436448841) (lf 5436448841)) (node (lf 8657952877) (lf 129752305074196) (lf 8657952877) (lf 8657952877))) (node (node (lf 1171471) (lf 4496818220) (lf 1171471) (lf 1171471)) (node (lf 35737953558553) (lf 8265060166213724373022) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287332377) (lf 1130531059751780372) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304224653501) (lf 140751448047696) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 100615985488019) (lf 1144026463994478659) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325151) (lf 1144014369366392876) (lf 17114325151) (lf 17114325151)) (node (lf 778271) (lf 1130534360702631992) (lf 778271) (lf 778271)) (node (lf 3408153) (lf 8560262142076933308496) (lf 3408153) (lf 3408153))) (node (node (lf 10551960982613777399830) (lf 819738699360550936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 119311039013063) (lf 7896125297933001785398) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676933) (lf 108860778528776) (lf 15906676933) (lf 15906676933)) (lf 3391829))) (node (node (node (lf 1543626759) (lf 89620666974236) (lf 1543626759) (lf 1543626759)) (node (lf 93089501971846011145191444) (lf 10469670940) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102158438002440724053245970) (lf 138003205521435) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 140747555733526) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155209) (lf 98960543318068) (lf 1155209) (lf 1155209)) (node (lf 516147) (lf 360488) (lf 516147) (lf 516147)) (node (lf 761931) (lf 13153894427) (lf 761931) (lf 761931)) (node (lf 9445881521099734106334) (lf 140753863966836) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 48929945346057) (lf 1135024762163740739) (lf 48929945346057) (lf 48929945346057)) (node (lf 46734412161093) (lf 117653516222508) (lf 46734412161093) (lf 46734412161093)) (node (lf 12987084341976316444752) (lf 1153059506470518852) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 3162407)) (node (node (lf 88255274378863047984037892) (lf 9298077831044803428376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262142083443769540) (lf 963880277192015936) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 9445480638052814864392) (lf 16577798375) (lf 16577798375)) (lf 3490139))) (node (node (node (lf 1122313) (lf 89620801191966) (lf 1122313) (lf 1122313)) (node (lf 6936804533563976614036) (lf 1144001175226744862) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 1130534357481406472) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 127554489745446) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 13087719478) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466523) (lf 109956800512040) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 16846225512) (lf 1728715) (lf 1728715)) (node (lf 141304359002337) (lf 9445777892120896274470) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 119309428007061) (lf 1144052856904466556) (lf 119309428007061) (lf 119309428007061)) (node (lf 118210990497927) (lf 918833285130879028) (lf 118210990497927) (lf 118210990497927)) (node (lf 106994141370981130044981282) (lf 1153059507275825232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391803)) (node (node (lf 31338833174565) (lf 711654505984540700) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 1135024762163740736) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638249672) (lf 8560226073697495678984) (lf 15638249672) (lf 15638249672)) (lf 3309929))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 8264852999531353325596) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939107644646129676) (lf 16912449600) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 8707908112678497615880) (lf 15906726059) (lf 15906726059))) (node (node (lf 79791760605869319544422404) (lf 86865915412510) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 9002857885867424645268) (lf 1008893184392396830) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 1130484879725854732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310421719) (lf 108863999754296) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99516071190675) (lf 112163272884288) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548349) (lf 1008918473160097832) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 16846274670) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249059040) (lf 8560181070686570725444) (lf 17249059040) (lf 17249059040))) (node (node (lf 972878684850667656) (lf 85772107743256) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1035945575395639430) (lf 1135006070465888308) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876131) (lf 1130538760896692312) (lf 1876131) (lf 1876131)) (lf 3473729))) (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 11068532865973856010252) (lf 1134992876326191132) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5436399631) (lf 1135019264605585484) (lf 5436399631) (lf 5436399631)) (node (lf 138554371817700) (lf 7969876223440722624526) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 42334217805837) (lf 109955995164712) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010591510958326464662) (lf 86867056263198) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 1130517865209397262) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089211) (lf 118760544075846) (lf 2089211) (lf 2089211))) (node (node (lf 47832447049751) (lf 1144024264971190339) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592311) (lf 98960341893164) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 1130531060959739942) (lf 14832738461) (lf 14832738461)) (node (lf 3211529) (lf 7969930297422576746566) (lf 3211529) (lf 3211529))) (node (node (lf 103914386137229) (lf 83567179038744) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166948361) (lf 139650057355316) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852630117) (lf 1153059509825962102) (lf 7852630117) (lf 7852630117)) (lf 3375437))) (node (node (node (lf 11074117765) (lf 107212584943640) (lf 11074117765) (lf 11074117765)) (node (lf 12148170899) (lf 85767544635420) (lf 12148170899) (lf 12148170899)) (node (lf 794705) (lf 17046683732) (lf 794705) (lf 794705)) (node (lf 7315726417) (lf 7305793440084505690132) (lf 7315726417) (lf 7315726417))) (node (node (lf 1171595) (lf 5637693484) (lf 1171595) (lf 1171595)) (node (lf 35737953443865) (lf 8265105202209998159902) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709622509769) (lf 10403102742) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445872513899808129212) (lf 135254426697816) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6715326495144419672198) (lf 1335380) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1441222253865320504) (lf 524332) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 17114587351) (lf 1130512371275055172) (lf 17114587351) (lf 17114587351)) (node (lf 3473693) (lf 9445795929609149972560) (lf 3473693) (lf 3473693))) (node (node (lf 999903581552459926) (lf 963853888912883736) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128106595147913) (lf 963870381587464246) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 135249057988616) (lf 1892455) (lf 1892455)) (lf 3408215))) (node (node (node (lf 9597689991) (lf 107212853215260) (lf 9597689991) (lf 9597689991)) (node (lf 134702591025331) (lf 123155772080156) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135158341) (lf 16845438984) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936101522781667380) (lf 107763145932836) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1543675923) (lf 1008905279020490804) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558540946620442) (lf 1008905279020367912) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 680011) (lf 13288824902) (lf 680011) (lf 680011)) (node (lf 2105473) (lf 9445480653445977653284) (lf 2105473) (lf 2105473))) (node (node (lf 48932092846089) (lf 15033983072) (lf 48932092846089) (lf 48932092846089)) (node (lf 97926681115941660810297348) (lf 14362001452) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345474265) (lf 1071965573368102982) (lf 141302345474265) (lf 141302345474265)) (lf 3440941)) (node (node (lf 1026919682161262724) (lf 1143997876692221976) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8560262142083443753096) (lf 112155823800384) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 7969876220142187741192) (lf 16040911015) (lf 16040911015)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3277173) (lf 1335429) (lf 1335429)) (node (lf 57728185999369) (lf 85766202261532) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323589) (lf 112163608428616) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 107761535320076) (lf 1941613) (lf 1941613))) (node (node (lf 13490004103) (lf 918841536971112478) (lf 13490004103) (lf 13490004103)) (node (lf 65424767508503) (lf 810734798640676894) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415315) (lf 1130494775330652172) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310192311) (lf 134152767569976) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99516071190661) (lf 548928) (lf 99516071190661) (lf 99516071190661)) (node (lf 8389140541) (lf 117653516222504) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 16509788278) (lf 8389402717) (lf 8389402717)) (node (lf 3195139) (lf 7969930296323065118788) (lf 3195139) (lf 3195139))) (node (node (lf 221203) (lf 7526983234382605828120) (lf 221203) (lf 221203)) (node (lf 57729259987013) (lf 7896125296833490157620) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892515) (lf 1130537662458789992) (lf 1892515) (lf 1892515)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 1564839) (lf 7896017197248293535772) (lf 1564839) (lf 1564839)) (node (lf 7449698319) (lf 9371909871923351961676) (lf 7449698319) (lf 7449698319)) (node (lf 138554371768524) (lf 9076842997451894620174) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 13758472331) (lf 123151745089571) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651826838) (lf 1134993975837982750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 1130534357884059662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889558125) (lf 135253218738246) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 118207768879251) (lf 963882483530252364) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341879) (lf 1135006070465789996) (lf 8523341879) (lf 8523341879)) (node (lf 794719) (lf 1153059504457252902) (lf 794719) (lf 794719)) (node (lf 3178765) (lf 8707836089169320017990) (lf 3178765) (lf 3178765))) (node (node (lf 990895282651873428) (lf 10200907800) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57729796874249) (lf 963870381587300406) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 7674512142180183867400) (lf 7852564517) (lf 7852564517)) (lf 3490125))) (node (node (node (lf 13221798021) (lf 10939990040) (lf 13221798021) (lf 13221798021)) (node (lf 8929043885775664726162) (lf 109961632350236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223433) (lf 139652339056726) (lf 6510223433) (lf 6510223433)) (node (lf 1657395038999347280) (lf 8560226080294565445652) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 10671480971) (lf 123158389325868) (lf 10671480971) (lf 10671480971)) (node (lf 101717040857240) (lf 123155906297886) (lf 101717040857240) (lf 101717040857240)) (node (lf 123159866687688) (lf 1130522263792844822) (lf 123159866687688) (lf 123159866687688)) (node (lf 115457138711704186634616894) (lf 140753058660456) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7896026205551489900678) (lf 138546787287107) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 614467) (lf 963880277192015916) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 1130522266879852612) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 9076843038133824847960) (lf 3408159) (lf 3408159))) (node (node (lf 352291) (lf 1143997876692058136) (lf 352291) (lf 352291)) (node (lf 128107668906181) (lf 9371909859828724056118) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 8560027915313891016712) (lf 7047274535) (lf 7047274535)) (lf 3539287))) (node (node (node (lf 10134610055) (lf 107212853379100) (lf 10134610055) (lf 10134610055)) (node (lf 103916265447573) (lf 86864371712030) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327672045637) (lf 1130511267736879112) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664461493) (lf 129753378816036) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013723795) (lf 107214598045750) (lf 12013723795) (lf 12013723795)) (node (lf 1548443) (lf 12214255656) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 13959651408) (lf 1810635) (lf 1810635)) (node (lf 8658083937) (lf 9003056033251550101540) (lf 8658083937) (lf 8658083937))) (node (node (lf 101715094462613) (lf 16912769148) (lf 101715094462613) (lf 101715094462613)) (node (lf 918844288368394372) (lf 1144037459110920236) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976714764496) (lf 1153059506604736582) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3424565)) (node (node (lf 10847144904496058220550) (lf 9371909843336049639448) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980235) (lf 117653516222528) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 7674737322161552801800) (lf 1908841) (lf 1908841)) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 1925291) (lf 1134992876326158364) (lf 1925291) (lf 1925291)) (node (lf 8707854109071898132676) (lf 117661166649416) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693613) (lf 140746884644876) (lf 7315693613) (lf 7315693613))) (node (node (lf 13490135177) (lf 10940039198) (lf 13490135177) (lf 13490135177)) (node (lf 101717107957911) (lf 7527091324072197799966) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 1130533258238197772) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144050111280234678) (lf 114362363281476) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 810731505810817156) (lf 139646432993344) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094009373) (lf 1008923970718318632) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 17180917883) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 8560262135479863541828) (lf 3318163) (lf 3318163))) (node (node (lf 1269907) (lf 9297870665461944008728) (lf 1269907) (lf 1269907)) (node (lf 44535120453641) (lf 12080283700) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990851) (lf 1130534364192292972) (lf 1990851) (lf 1990851)) (lf 3293509))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 1958079) (lf 819740898383806492) (lf 1958079) (lf 1958079)) (node (lf 12322920488879407054862) (lf 138552156323916) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17114718439) (lf 108861583835156) (lf 17114718439) (lf 17114718439))) (node (node (lf 13758603405) (lf 98966985670700) (lf 13758603405) (lf 13758603405)) (node (lf 31339772813353) (lf 9371846796239801221150) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348809) (lf 1130512368053829652) (lf 53332287348809) (lf 53332287348809)) (node (lf 114852565098911132447113276) (lf 129756331606096) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100615582834823) (lf 1135019267223158860) (lf 100615582834823) (lf 100615582834823)) (node (lf 17114325175) (lf 1008906378532012076) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 1130522266074546232) (lf 8523604055) (lf 8523604055)) (node (lf 3162391) (lf 9445777909713082318918) (lf 3162391) (lf 3162391))) (node (node (lf 34636696838159) (lf 7896017195049270280216) (lf 34636696838159) (lf 34636696838159)) (node (lf 119310502125765) (lf 7527172402059630149686) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241477) (lf 91268592222216) (lf 15638241477) (lf 15638241477)) (lf 3457359))) (node (node (node (lf 1543577607) (lf 734173611149213724) (lf 1543577607) (lf 1543577607)) (node (lf 64325255864357) (lf 112160655638556) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206729) (lf 139654889193596) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 114359276273686) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171593) (lf 138549404860460) (lf 1171593) (lf 1171593)) (node (lf 499755) (lf 109955994976296) (lf 499755) (lf 499755)) (node (lf 1008925627905540248) (lf 11006861348) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304358953183) (lf 135255903092846) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 31337759301653) (lf 14362001475) (lf 31337759301653) (lf 31337759301653)) (node (lf 1663171) (lf 112155823800364) (lf 1663171) (lf 1663171)) (node (lf 12987084341976450695256) (lf 1098986069003108379) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3178789) (lf 9445840978799563292776) (lf 3178789) (lf 3178789))) (node (node (lf 1400995) (lf 7896125281440327368728) (lf 1400995) (lf 1400995)) (node (lf 119311039013001) (lf 139650191573046) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798631) (lf 7674593206973476683784) (lf 7986798631) (lf 7986798631)) (lf 3391835))) (node (node (node (lf 13355901063) (lf 13087506460) (lf 13355901063) (lf 13355901063)) (node (lf 134702859460773) (lf 1008893184392364062) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632852) (lf 1130522262853320712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706416615604) (lf 101166210285606) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 29139004465171) (lf 1008906383028650038) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564827) (lf 138546787123240) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 14496522328) (lf 1827019) (lf 1827019)) (node (lf 8658067521) (lf 9445561719338782097446) (lf 8658067521) (lf 8658067521))) (node (node (lf 119309428007063) (lf 17046683715) (lf 119309428007063) (lf 119309428007063)) (node (lf 1630279) (lf 819754093865517108) (lf 1630279) (lf 1630279)) (node (lf 1153045214430691536) (lf 1130534362313244752) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3211577)) (node (node (lf 15503646887) (lf 139648178307096) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 139646433132608) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638249700) (lf 9076689871766028861448) (lf 15638249700) (lf 15638249700)) (lf 3178857)))) (node (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 11068316684945203691532) (lf 918820090991181852) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854107422429315212) (lf 139651399532616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 130851414065166) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476770955) (lf 1134993975838007326) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669479) (lf 9297978755151535980574) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 16845488142) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056315) (lf 134153572876356) (lf 2056315) (lf 2056315))) (node (node (lf 30238650343447) (lf 13423108168) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091061) (lf 1144037459110920232) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 1130511269750145062) (lf 15101305037) (lf 15101305037)) (node (lf 3482023) (lf 9076843027138708570180) (lf 3482023) (lf 3482023))) (node (node (lf 10478164980977407000588) (lf 1008889885857480728) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 48933703852101) (lf 123157382692916) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315726437) (lf 1130538762373087342) (lf 7315726437) (lf 7315726437)) (lf 3260743))) (node (node (node (lf 10000343173) (lf 878288798956634136) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176328683662) (lf 8264961085922410414108) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 6510223437) (lf 1135024762163740756) (lf 6510223437) (lf 6510223437)) (node (lf 7449976913) (lf 135249863294996) (lf 7449976913) (lf 7449976913))) (node (node (lf 2080497675) (lf 13086752812) (lf 2080497675) (lf 2080497675)) (node (lf 31339772715033) (lf 112160789856286) (lf 31339772715033) (lf 31339772715033)) (node (lf 48933972287513) (lf 1130533258775068692) (lf 48933972287513) (lf 48933972287513)) (node (lf 139104127525053) (lf 127557845188696) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 118208171532435) (lf 1144026468625399884) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047702584) (lf 112155286831148) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523603999) (lf 1153059505665212472) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 9445705857616602398800) (lf 3424537) (lf 3424537))) (node (node (lf 10551960982613777399822) (lf 8264961083723387158552) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107132035271) (lf 8265060179407863906358) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 114358336749576) (lf 15906676901) (lf 15906676901)) (lf 3424597))) (node (node (node (lf 2617368583) (lf 89620667007004) (lf 2617368583) (lf 2617368583)) (node (lf 93091568025198314593337364) (lf 1134992876326518812) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 1130480481410842632) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 9076680872263355498518) (lf 2007157) (lf 2007157))) (node (node (lf 14026907785) (lf 918833285130903604) (lf 14026907785) (lf 14026907785)) (node (lf 516139) (lf 138546786959400) (lf 516139) (lf 516139)) (node (lf 1007709) (lf 13154607172) (lf 1007709) (lf 1007709)) (node (lf 9445881521099734106302) (lf 140753998184566) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 48932092846103) (lf 1135024766928781398) (lf 48932092846103) (lf 48932092846103)) (node (lf 55531042086981) (lf 688172) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 1130517868967493702) (lf 123710025179345) (lf 123710025179345)) (lf 3211559)) (node (node (lf 88255274414891845003001860) (lf 9371864807339775852568) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7969930299079227113608) (lf 1008916274136809536) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 8560117987306438590472) (lf 15638257863) (lf 15638257863)) (lf 3539291))) (node (node (node (lf 40134926082057) (lf 89620801224734) (lf 40134926082057) (lf 40134926082057)) (node (lf 9002857885867424759972) (lf 819741997224263710) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 1130537656016338952) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975260759) (lf 129753513033766) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 46732801155093) (lf 1135007172595253302) (lf 46732801155093) (lf 46732801155093)) (node (lf 2056371) (lf 963880277192015912) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 15838961772) (lf 2056403) (lf 2056403)) (node (lf 141304291885280) (lf 8560226100085774745656) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 119309428007049) (lf 5829873772398985314328) (lf 119309428007049) (lf 119309428007049)) (node (lf 1035945575462789314) (lf 98961684168756) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892581) (lf 1130531064315183192) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 22542605918217) (lf 6715326497336932417564) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947140) (lf 1144031961552699456) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638233288) (lf 9445669789237164769288) (lf 15638233288) (lf 15638233288)) (lf 3342697))))) (node (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 86871887822876) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114897932) (lf 17046683712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 9445777875628221857800) (lf 16040943819) (lf 16040943819))) (node (node (lf 9740205152083657170950) (lf 900806791725080606) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1499191) (lf 10603560990) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 1130485979237498892) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310421687) (lf 114361557975096) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99516339626131) (lf 5637693504) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362575925) (lf 13690830888) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 16846323828) (lf 1810525) (lf 1810525)) (node (lf 17249042656) (lf 8707755023276515573828) (lf 17249042656) (lf 17249042656))) (node (node (lf 972878684850651272) (lf 711652306692849688) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1646665) (lf 1144013269854847028) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 1153059507812696152) (lf 1925351) (lf 1925351)) (lf 3506497))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 1400999) (lf 1144000075715149852) (lf 1400999) (lf 1400999)) (node (lf 7449747471) (lf 1144026463994544204) (lf 7449747471) (lf 7449747471)) (node (lf 130307833233612) (lf 8560172033800502018062) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 9887797112474035109892) (lf 109964249595944) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9076653869361651925158) (lf 963857187447767070) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 1130522263255973902) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056435) (lf 127556637229126) (lf 2056435) (lf 2056435))) (node (node (lf 84023517546404981246148614) (lf 1144024269602144328) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362592287) (lf 963869282075574316) (lf 4362592287) (lf 4362592287)) (node (lf 16980353181) (lf 1130533259983028262) (lf 16980353181) (lf 16980353181)) (node (lf 3260681) (lf 8560226107782356140102) (lf 3260681) (lf 3260681))) (node (node (lf 121506572181645) (lf 918817891967926296) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259970569) (lf 900819985864589366) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 81372987424776) (lf 7315693637) (lf 7315693637)) (lf 3391821))) (node (node (node (lf 13221601413) (lf 963877532842246168) (lf 13221601413) (lf 13221601413)) (node (lf 16308936883) (lf 963856087936139292) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395977) (lf 1144052852273938516) (lf 53331750395977) (lf 53331750395977)) (node (lf 8657903697) (lf 7674728321559367811092) (lf 8657903697) (lf 8657903697))) (node (node (lf 10671480967) (lf 13086916652) (lf 10671480967) (lf 10671480967)) (node (lf 11511025036863824265240) (lf 117658348077086) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622509721) (lf 16845553686) (lf 123709622509721) (lf 123709622509721)) (node (lf 9335178535360133824700) (lf 140751984918616) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7895918115861830975622) (lf 688195) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1441222253865304120) (lf 138546787123244) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 14967038111) (lf 936856480001851419) (lf 14967038111) (lf 14967038111)) (node (lf 3490077) (lf 9076870055333542608976) (lf 3490077) (lf 3490077))) (node (node (lf 999903581552459918) (lf 1008889885857677336) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 119311039013061) (lf 12214501430) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449944167) (lf 140746616209416) (lf 7449944167) (lf 7449944167)) (lf 3424599))) (node (node (node (lf 10134560903) (lf 900827138327379996) (lf 10134560903) (lf 10134560903)) (node (lf 134702322573477) (lf 9371954881531346681884) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610181) (lf 1130494775062216712) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724904574675183108148) (lf 114360215797796) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10134659219) (lf 12080930868) (lf 10134659219) (lf 10134659219)) (node (lf 1564861) (lf 12080021544) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 13288562758) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8658083965) (lf 8560118002699601379364) (lf 8658083965) (lf 8658083965))) (node (node (lf 10330573028832560988180) (lf 1135030262339436640) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 125907840344261) (lf 1135024762163740716) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345474257) (lf 1130534361642156102) (lf 141302345474257) (lf 141302345474257)) (lf 3457325)) (node (node (lf 1026919682161262724) (lf 8265105198911463276568) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663051) (lf 963882476215304256) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 8560172030501967134728) (lf 16577781959) (lf 16577781959)) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3309941) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 918820090991149084) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 13422461000) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501035) (lf 118756651761676) (lf 8389501035) (lf 8389501035))) (node (node (lf 10268778629) (lf 86867056287774) (lf 10268778629) (lf 10268778629)) (node (lf 65424633159703) (lf 8264952079822667284510) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 1130504670935449612) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805189939383) (lf 135252279214136) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99516339626117) (lf 1597504) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074925) (lf 123151745450024) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 16846340214) (lf 6510321693) (lf 6510321693)) (node (lf 3219847) (lf 8560226106682844512324) (lf 3219847) (lf 3219847))) (node (node (lf 221195) (lf 7895918115857467949080) (lf 221195) (lf 221195)) (node (lf 40136939708425) (lf 112162266251316) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 1130538761970434152) (lf 1990891) (lf 1990891)) (lf 3195205))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 1368207) (lf 8264952078723155656732) (lf 1368207) (lf 1368207)) (node (lf 7449665551) (lf 123158993305676) (lf 7449665551) (lf 7449665551)) (node (lf 1957999) (lf 82473304375316) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093899) (lf 123156241842216) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076653868811560468630) (lf 7527172388865490616350) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 1130537656418992142) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419772) (lf 140750776959046) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 87421443301511) (lf 1008918473160097859) (lf 87421443301511) (lf 87421443301511)) (node (lf 8523341855) (lf 1144013269854748716) (lf 8523341855) (lf 8523341855)) (node (lf 8523620447) (lf 1130511270958104632) (lf 8523620447) (lf 8523620447)) (node (lf 3195149) (lf 9445705852119044259910) (lf 3195149) (lf 3195149))) (node (node (lf 990895282651873420) (lf 1134990677302935576) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57730333745161) (lf 1008906378532094006) (lf 57730333745161) (lf 57730333745161)) (node (lf 6778560549) (lf 8559955857719852957704) (lf 6778560549) (lf 6778560549)) (lf 3539277))) (node (node (node (lf 7231862348606289805445) (lf 10201096216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1482805) (lf 918820091528314908) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 138553498501216) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657395038865129552) (lf 9445795896623801139220) (lf 1657395038865129552) (lf 1657395038865129552))) (node (node (lf 10671480967) (lf 1335340) (lf 10671480967) (lf 10671480967)) (node (lf 12416630936) (lf 9371954882630858309662) (lf 12416630936) (lf 12416630936)) (node (lf 1008925627905540248) (lf 1130537656955863062) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 115457138711704186097745982) (lf 134156257230956) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7896026205551422750854) (lf 138551552344148) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 680003) (lf 1008916274136809516) (lf 680003) (lf 680003)) (node (lf 70925010280529) (lf 1130531062973005892) (lf 70925010280529) (lf 70925010280529)) (node (lf 3440927) (lf 9003074076237361938520) (lf 3440927) (lf 3440927))) (node (node (lf 417827) (lf 900803493995544600) (lf 417827) (lf 417827)) (node (lf 119310502109321) (lf 123157516910646) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 8707601867903835865096) (lf 7449927751) (lf 7449927751)) (lf 3178841))) (node (node (node (lf 11208351879) (lf 1008913529384468508) (lf 11208351879) (lf 11208351879)) (node (lf 101716973625493) (lf 86865713889310) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 891797947497889800) (lf 64327135043605) (lf 64327135043605)) (node (lf 138554908754148) (lf 134151425392676) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 7748434236364146507923) (lf 918834384642531382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056381) (lf 112155286831144) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 16846028880) (lf 2056413) (lf 2056413)) (node (lf 8658083905) (lf 9445777891021384646692) (lf 8658083905) (lf 8658083905))) (node (node (lf 119307280507029) (lf 16912449603) (lf 119307280507029) (lf 119307280507029)) (node (lf 8412634141899923931268) (lf 16912449580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564942040) (lf 1130522267685158992) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522869)) (node (node (lf 88859811120682653817520134) (lf 123155503644696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772246155) (lf 123151745450048) (lf 15772246155) (lf 15772246155)) (node (lf 7047028777) (lf 7969885227341442498568) (lf 7047028777) (lf 7047028777)) (lf 3162467)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 15771984011) (lf 1144000075715117084) (lf 15771984011) (lf 15771984011)) (node (lf 8117504253868195217548) (lf 123158724870216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501005) (lf 108861181181966) (lf 8389501005) (lf 8389501005))) (node (node (lf 900803497552822404) (lf 10603749406) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 135802102669491) (lf 7896026205547059920926) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 1130534357749841932) (lf 135804116164807) (lf 135804116164807)) (node (lf 1112522164304265398) (lf 118760409858116) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 810733704834072708) (lf 918844288233209928) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389107757) (lf 14362001448) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 17181925504) (lf 8389369933) (lf 8389369933)) (node (lf 3326211) (lf 8707836088069808390212) (lf 3326211) (lf 3326211))) (node (node (lf 1269899) (lf 9371657641756916432920) (lf 1269899) (lf 1269899)) (node (lf 57730333745223) (lf 1135006070466052148) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990819) (lf 1130537662727225452) (lf 1990819) (lf 1990819)) (lf 3342661))) (node (node (node (lf 4630683653) (lf 734172511369134104) (lf 4630683653) (lf 4630683653)) (node (lf 1958031) (lf 7527091322972686172188) (lf 1958031) (lf 1958031)) (node (lf 12322920488879004368910) (lf 139651667968076) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 139654017663206) (lf 114359142055956) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 112710479093893) (lf 98960543219756) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772813337) (lf 918821191039942686) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348761) (lf 1130517865612050452) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224719085) (lf 130855843250256) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118207768879239) (lf 1135019264605519939) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564831) (lf 12214255660) (lf 1564831) (lf 1564831)) (node (lf 6376054815) (lf 1130531062167699512) (lf 6376054815) (lf 6376054815)) (node (lf 3211543) (lf 9445795924111591833670) (lf 3211543) (lf 3211543))) (node (node (lf 10551816850382935736334) (lf 8264952076524132401176) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 128106595147973) (lf 109963377180726) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 101164197019656) (lf 15638241445) (lf 15638241445)) (lf 3342675))) (node (node (node (lf 2617319431) (lf 711654507528044572) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864341) (lf 9298077833243826683932) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329734856) (lf 137998775836694) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662515) (lf 118757322850326) (lf 16443662515) (lf 16443662515))) (node (node (lf 14026924169) (lf 138546787147820) (lf 14026924169) (lf 14026924169)) (node (lf 499739) (lf 112155286667304) (lf 499739) (lf 499739)) (node (lf 123159866572952) (lf 16845684774) (lf 123159866572952) (lf 123159866572952)) (node (lf 141304358887647) (lf 140753461313646) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 48929945346069) (lf 14362894422) (lf 48929945346069) (lf 48929945346069)) (node (lf 1728707) (lf 1008918473160097836) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695248) (lf 1130537660042870852) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3195173) (lf 9445831973799331790956) (lf 3195173) (lf 3195173))) (node (node (lf 1466531) (lf 8265060162915189489688) (lf 1466531) (lf 1466531)) (node (lf 128107132035209) (lf 9372080996614564446262) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 8560036922513145774088) (lf 6912794663) (lf 6912794663)) (lf 3440987))) (node (node (node (lf 13356032135) (lf 1134992876326379548) (lf 13356032135) (lf 13356032135)) (node (lf 134702859460757) (lf 10603528222) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 1130531058946473992) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 114360350015526) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46731190509587) (lf 1008906378532118582) (lf 46731190509587) (lf 46731190509587)) (node (lf 2056383) (lf 139646432968744) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 16846094424) (lf 2056415) (lf 2056415)) (node (lf 70926889394241) (lf 8560226090190170095654) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 101715094446217) (lf 17047249022) (lf 101715094446217) (lf 101715094446217)) (node (lf 5839069255) (lf 100067638165556) (lf 5839069255) (lf 5839069255)) (node (lf 942181) (lf 1130537660848177232) (lf 942181) (lf 942181)) (lf 3277113)) (node (node (lf 127005875298439) (lf 9372080980121890029592) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928820162629) (lf 1008923970718318656) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541542600) (lf 9445624753240890982408) (lf 128108541542600) (lf 128108541542600)) (lf 3211625)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 11068532865973856059428) (lf 963856087935975452) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8707854109071898083468) (lf 963882476215369804) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 135249460641806) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7453250302387237781643) (lf 1135014319085289502) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669463) (lf 9371765731446508404766) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 1130511268139532302) (lf 122609976533143) (lf 122609976533143)) (node (lf 1024123) (lf 135253084520516) (lf 1024123) (lf 1024123))) (node (node (lf 47830836387863) (lf 13422362691) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091037) (lf 16912449576) (lf 16980091037) (lf 16980091037)) (node (lf 16980386013) (lf 1130512369261789222) (lf 16980386013) (lf 16980386013)) (node (lf 3514795) (lf 9445777908613570691140) (lf 3514795) (lf 3514795))) (node (node (lf 10478164998020038606868) (lf 10200875032) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57729796874309) (lf 9298167918430513791028) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 1153059509289091182) (lf 7852597349) (lf 7852597349)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 107212584615960) (lf 11074084997) (lf 11074084997)) (node (lf 3691421747) (lf 100066027552796) (lf 3691421747) (lf 3691421747)) (node (lf 663629) (lf 15033172052) (lf 663629) (lf 663629)) (node (lf 8657952873) (lf 140747421515796) (lf 8657952873) (lf 8657952873))) (node (node (lf 2080497671) (lf 109955995164716) (lf 2080497671) (lf 2080497671)) (node (lf 35737953542185) (lf 9298077834343338311710) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287234073) (lf 1130534358286712852) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445872513900345131228) (lf 129756868477016) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100615985488007) (lf 117653516222531) (lf 100615985488007) (lf 100615985488007)) (node (lf 11806492703664705601592) (lf 5637668908) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101321431) (lf 891820483057057819) (lf 15101321431) (lf 15101321431)) (node (lf 3375389) (lf 8781695128555888640080) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572064459407374) (lf 100065759117336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 114912455614601) (lf 112162400469046) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 118756383326216) (lf 16443547845) (lf 16443547845)) (lf 3473749))) (node (node (node (lf 2617434119) (lf 107212853051420) (lf 2617434119) (lf 2617434119)) (node (lf 93091568025198314593222676) (lf 1144000075715477532) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 1130484879457419272) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 8707908120375079010326) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1712269) (lf 98961684193332) (lf 1712269) (lf 1712269)) (node (lf 516123) (lf 98960341893160) (lf 516123) (lf 516123)) (node (lf 761883) (lf 13154345028) (lf 761883) (lf 761883)) (node (lf 9445881521099733975230) (lf 6789149506826970382372) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 31337759285257) (lf 15033172003) (lf 31337759285257) (lf 31337759285257)) (node (lf 46734412128261) (lf 138546787287084) (lf 46734412128261) (lf 46734412128261)) (node (lf 141302345490649) (lf 1130522267014070342) (lf 141302345490649) (lf 141302345490649)) (lf 3309863)) (node (node (lf 98967120789636) (lf 963853888913047576) (lf 98967120789636) (lf 98967120789636)) (node (lf 8560226109437932765320) (lf 13422362688) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 9445561702846107680776) (lf 15638257831) (lf 15638257831)) (lf 3318163))) (node (node (node (lf 9740061028098481635332) (lf 86865915248670) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9002857885867424759956) (lf 86865713922078) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003847) (lf 1130538755527983112) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975260727) (lf 135251071254566) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 29139004465157) (lf 1135007169977540662) (lf 29139004465157) (lf 29139004465157)) (node (lf 1400987) (lf 13422362664) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 15838699628) (lf 1728667) (lf 1728667)) (node (lf 17249059068) (lf 9445777902016500924472) (lf 17249059068) (lf 17249059068))) (node (node (lf 828746454143238280) (lf 702645109048705048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 963880284776317062) (lf 963869282075672628) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925349) (lf 1130533263338471512) (lf 1925349) (lf 1925349)) (lf 3375425)) (node (node (lf 57727112241189) (lf 711654507326717980) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344237589254090412032012) (lf 15033172032) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 8560262102494514708488) (lf 7449976939) (lf 7449976939)) (lf 3285391))))) (node (node (node (node (node (lf 1138821) (lf 3178869) (lf 1138821) (lf 1138821)) (node (lf 57728185999397) (lf 9371657643955939688476) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724082885) (lf 1144052852273938496) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772246187) (lf 9445795890026731372552) (lf 15772246187) (lf 15772246187))) (node (node (lf 9740205152083657170948) (lf 900827138461597726) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 31339772698647) (lf 1134993975837818910) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 9396248588) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310323415) (lf 118759604551736) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 86321931657349) (lf 123151745310784) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362575917) (lf 1135019264605519912) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 16509747227) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 9076689904751377694788) (lf 3162371) (lf 3162371))) (node (node (lf 237595) (lf 711652306961285144) (lf 237595) (lf 237595)) (node (lf 44535120453701) (lf 7896107282434980642868) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990887) (lf 1130533264412213352) (lf 1990887) (lf 1990887)) (lf 3522881))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 1400975) (lf 6715425576528734748700) (lf 1400975) (lf 1400975)) (node (lf 7449698375) (lf 117661435084876) (lf 7449698375) (lf 7449698375)) (node (lf 138554371817676) (lf 7969885230639977381902) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 9887797121270128132100) (lf 112155286634531) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653869361651925142) (lf 1008893184392560670) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 1130531059349127182) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056427) (lf 129755660517446) (lf 2056427) (lf 2056427))) (node (node (lf 87421443301523) (lf 112155823800387) (lf 87421443301523) (lf 87421443301523)) (node (lf 8523358271) (lf 1008905279020367916) (lf 8523358271) (lf 8523358271)) (node (lf 1826911) (lf 1130534359494672422) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 9445669823322025230406) (lf 3293449) (lf 3293449))) (node (node (lf 846763051944411276) (lf 83568521216024) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57730333810761) (lf 918834384642506806) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693605) (lf 7231790284410349322248) (lf 7315693605) (lf 7315693605)) (lf 3440973))) (node (node (node (lf 11074183301) (lf 1008895936929988632) (lf 11074183301) (lf 11074183301)) (node (lf 12282388627) (lf 10469507100) (lf 12282388627) (lf 12282388627)) (node (lf 5436448841) (lf 123159664394326) (lf 5436448841) (lf 5436448841)) (node (lf 1657395038999380072) (lf 8560172037099036901396) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 1171591) (lf 123156241842220) (lf 1171591) (lf 1171591)) (node (lf 101717107974297) (lf 9298122870339612098590) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441666201) (lf 1130494776001740822) (lf 119311441666201) (lf 119311441666201)) (node (lf 2089087) (lf 129757942218856) (lf 2089087) (lf 2089087))) (node (node (lf 7896026205551489900690) (lf 1597524) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 565315) (lf 139646432968748) (lf 565315) (lf 565315)) (node (lf 17114587295) (lf 1130517868833275972) (lf 17114587295) (lf 17114587295)) (node (lf 3522845) (lf 9445804936808404729936) (lf 3522845) (lf 3522845))) (node (node (lf 303139) (lf 10201071640) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 1144014369366638646) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986815079) (lf 6125057697579801018376) (lf 7986815079) (lf 7986815079)) (lf 3473751))) (node (node (node (lf 11208302727) (lf 918820090991370268) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573461) (lf 138548935098396) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972254741) (lf 1130504670667014152) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936101521842143284) (lf 118758262374436) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 12013707411) (lf 12080144436) (lf 12013707411) (lf 12013707411)) (node (lf 1548467) (lf 1144013269854748712) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 16845946950) (lf 1827037) (lf 1827037)) (node (lf 70927023841377) (lf 9445561718239270469668) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10330573028832560971784) (lf 1135030259721961539) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 112713432342661) (lf 15033172012) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345441489) (lf 1130537660177088582) (lf 141302345441489) (lf 141302345441489)) (lf 3522861)) (node (node (lf 1368103) (lf 117657945423896) (lf 1368103) (lf 1368103)) (node (lf 630859) (lf 13690830912) (lf 630859) (lf 630859)) (node (lf 16577781927) (lf 8707745983091911983112) (lf 16577781927) (lf 16577781927)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3162487) (lf 1138823) (lf 1138823)) (node (lf 3020251147) (lf 1008892084880736284) (lf 3020251147) (lf 3020251147)) (node (lf 130306155323533) (lf 1135017065582329928) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478797) (lf 127552744914956) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13490004101) (lf 1008895937332641822) (lf 13490004101) (lf 13490004101)) (node (lf 93696104730989123407855638) (lf 98966650126366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 1130517865075179532) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050111280365782) (lf 140749837434936) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 702645114753925252) (lf 138546787147840) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4094074909) (lf 688168) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 17180917787) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 8707800059272789360708) (lf 3260675) (lf 3260675))) (node (node (lf 1286299) (lf 8264852997332330070040) (lf 1286299) (lf 1286299)) (node (lf 48933703852103) (lf 963869282075836468) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925315) (lf 1153049058358591592) (lf 1925315) (lf 1925315)) (lf 3227973))) (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (node (lf 1958055) (lf 98966515908636) (lf 1958055) (lf 1958055)) (node (lf 12322920488879407054918) (lf 9298167931624653324364) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1040495) (lf 101165002326036) (lf 1040495) (lf 1040495))) (node (node (lf 10537246853) (lf 1335336) (lf 10537246853) (lf 10537246853)) (node (lf 1515577) (lf 109961766567966) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 1130494775867523092) (lf 53332287348821) (lf 53332287348821)) (node (lf 114852675792889672658288700) (lf 118761215164496) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 100615985504407) (lf 13690830915) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564855) (lf 100059853537324) (lf 1564855) (lf 1564855)) (node (lf 6510338079) (lf 1130512370469748792) (lf 6510338079) (lf 6510338079)) (node (lf 3244301) (lf 8707908146763358076998) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 1143997876691894296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99135754527527676485877828) (lf 12214337590) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 82472499068936) (lf 15906709733) (lf 15906709733)) (lf 3359055))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (node (lf 64324987412517) (lf 7896125283639350624284) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432137) (lf 139653010145376) (lf 14027432137) (lf 14027432137)) (node (lf 7986913395) (lf 101165136543766) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171597) (lf 548908) (lf 1171597) (lf 1171597)) (node (lf 12416614552) (lf 138549069316126) (lf 12416614552) (lf 12416614552)) (node (lf 123159866687640) (lf 1153059503383511062) (lf 123159866687640) (lf 123159866687640)) (node (lf 115457101795695841518534718) (lf 135255768875116) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1253401) (lf 139646433132611) (lf 1253401) (lf 1253401)) (node (lf 1614019) (lf 13422362668) (lf 1614019) (lf 1614019)) (node (lf 106390194929471084095537232) (lf 1130533261996294212) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3490079) (lf 9445831962804215513176) (lf 3490079) (lf 3490079))) (node (node (lf 1351843) (lf 109961363914776) (lf 1351843) (lf 1351843)) (node (lf 128106595131529) (lf 9371954895824997842998) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 9445471630853560107016) (lf 7449927719) (lf 7449927719)) (lf 3277145))) (node (node (node (lf 13355835527) (lf 10940022812) (lf 13355835527) (lf 13355835527)) (node (lf 134702591025317) (lf 918821190502776862) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632900) (lf 1130512367248523272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041812513980596) (lf 135250937036836) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1220629) (lf 100061195821110) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 5637668904) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 14496235547) (lf 1810587) (lf 1810587)) (node (lf 70927023611969) (lf 7674674288259443916838) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 101715094462601) (lf 16913031292) (lf 101715094462601) (lf 101715094462601)) (node (lf 1026930679425286276) (lf 17046683692) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153045214564942032) (lf 1130531063778312272) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424567)) (node (node (lf 10847144912192639614982) (lf 9371954879332323426328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1053954476615417994) (lf 688192) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13282128667113555558440) (lf 8560181037701221892104) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3195235)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 810733698323677212) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 9371954905720602493000) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389500973) (lf 114358739402766) (lf 8389500973) (lf 8389500973))) (node (node (lf 1006739467) (lf 13087522846) (lf 1006739467) (lf 1006739467)) (node (lf 135802505339063) (lf 8264961087021922041886) (lf 135802505339063) (lf 135802505339063)) (node (lf 118211661586583) (lf 1130537656284774412) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050110474928310) (lf 127556503011396) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 810733705035423876) (lf 109964249694280) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8389107741) (lf 15033172008) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 1153059504323035172) (lf 6241755165) (lf 6241755165)) (node (lf 3416479) (lf 9076770969544670511172) (lf 3416479) (lf 3416479))) (node (node (lf 1286173) (lf 819738698689347608) (lf 1286173) (lf 1286173)) (node (lf 48933166964745) (lf 1144013269855010868) (lf 48933166964745) (lf 48933166964745)) (node (lf 8929278100447367282850) (lf 1153059509154873452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162439))) (node (node (node (lf 4630814725) (lf 878287699444989976) (lf 4630814725) (lf 4630814725)) (node (lf 16040419495) (lf 819740899725983772) (lf 16040419495) (lf 16040419495)) (node (lf 1712209) (lf 9372081008709192351820) (lf 1712209) (lf 1712209)) (node (lf 7449976937) (lf 118757188632596) (lf 7449976937) (lf 7449976937))) (node (node (lf 918820095354028164) (lf 100066497314860) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 35737953558569) (lf 7896125284738862252062) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287332425) (lf 1130522263658627092) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224719069) (lf 135253889826896) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 118209782161559) (lf 1135019269370642508) (lf 118209782161559) (lf 118209782161559)) (node (lf 2089151) (lf 1135007169977434156) (lf 2089151) (lf 2089151)) (node (lf 1040479) (lf 1130533261190987832) (lf 1040479) (lf 1040479)) (node (lf 3277079) (lf 9076870049835984470086) (lf 3277079) (lf 3277079))) (node (node (lf 10551960965571011592206) (lf 98966247473176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 110514274869385) (lf 918834385179476022) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 107761266884616) (lf 16443613413) (lf 16443613413)) (lf 3375445))) (node (node (node (lf 4764803079) (lf 878288799225069596) (lf 4764803079) (lf 4764803079)) (node (lf 64324987297813) (lf 963856087936303132) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 137999849668635) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 135249997512726) (lf 16577880275) (lf 16577880275))) (node (node (lf 1712271) (lf 138551552344108) (lf 1712271) (lf 1712271)) (node (lf 1007677) (lf 123151745122344) (lf 1007677) (lf 1007677)) (node (lf 778333) (lf 12349300792) (lf 778333) (lf 778333)) (node (lf 141304358887615) (lf 135256305746036) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 31337759301641) (lf 1135024764781297750) (lf 31337759301641) (lf 31337759301641)) (node (lf 1613893) (lf 13690830892) (lf 1613893) (lf 1613893)) (node (lf 12987084341976450662480) (lf 1130538759554515012) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3309861)) (node (node (lf 29140078370853) (lf 112160387203096) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906121) (lf 109956800512064) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 8707610875103090622472) (lf 16040927463) (lf 16040927463)) (lf 3473755))) (node (node (node (lf 7305658333200028598407) (lf 1144000075715338268) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322458773) (lf 1134993975837786142) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 1130533257969762312) (lf 65426915254343) (lf 65426915254343)) (node (lf 138554908639412) (lf 118758396592166) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 29139004497941) (lf 12215148598) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466539) (lf 918844280247222312) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 15570526312) (lf 1826971) (lf 1826971)) (node (lf 8657838145) (lf 8707908129171172032550) (lf 8657838145) (lf 8657838145))) (node (node (lf 119307280490633) (lf 1144052852273938499) (lf 119307280490633) (lf 119307280490633)) (node (lf 98531217821732469624815622) (lf 9371765743541136310324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942183) (lf 1130538760359821392) (lf 942183) (lf 942183)) (lf 3359035)) (node (node (lf 1035927981061849222) (lf 711654505716105244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 14362001472) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542600) (lf 7969930263337716285448) (lf 128108541542600) (lf 128108541542600)) (lf 3260777)))) (node (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 11068532857727317475340) (lf 1008892084880769052) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436432455) (lf 1008918473160163404) (lf 5436432455) (lf 5436432455)) (node (lf 139104127590605) (lf 140747018862606) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1155085) (lf 1144021518340046878) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 900806791725056030) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 891797947900542990) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 140750642741316) (lf 1040507) (lf 1040507))) (node (node (lf 47832447000599) (lf 13423370312) (lf 47832447000599) (lf 47832447000599)) (node (lf 138551150149788) (lf 17046683688) (lf 138551150149788) (lf 138551150149788)) (node (lf 15101304989) (lf 1130517866820010022) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 9003074065242245660740) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020038606860) (lf 810731499300421656) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 44535120437257) (lf 9371954894725486215220) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 1130538762775740532) (lf 7047258181) (lf 7047258181)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 878301993096364056) (lf 13221568645) (lf 13221568645)) (node (lf 7717953587) (lf 9371765730346996776988) (lf 7717953587) (lf 7717953587)) (node (lf 6510223433) (lf 1144037459110920276) (lf 6510223433) (lf 6510223433)) (node (lf 7449944145) (lf 9445471637450629873684) (lf 7449944145) (lf 7449944145))) (node (node (lf 1215988393071165446) (lf 112161125400620) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 35737953542169) (lf 10603888670) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691760790363645214744) (lf 1130537656821645332) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9445872513900345131196) (lf 130856380121176) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118208171532423) (lf 123151745450051) (lf 118208171532423) (lf 118208171532423)) (node (lf 11806492703664705601592) (lf 117653516058668) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 17114603743) (lf 891820488761327684) (lf 17114603743) (lf 17114603743)) (node (lf 3391773) (lf 9076843033735778336848) (lf 3391773) (lf 3391773))) (node (node (lf 855771350710796430) (lf 918817891968090136) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 128107668906183) (lf 9298077847537477845046) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547813) (lf 127552476479496) (lf 16443547813) (lf 16443547813)) (lf 3539285))) (node (node (node (lf 4764917767) (lf 878300893853155356) (lf 4764917767) (lf 4764917767)) (node (lf 101716973740197) (lf 8265105201110486532124) (lf 101716973740197) (lf 101716973740197)) (node (lf 1089988771729391762) (lf 1130485978969063432) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936101522781798484) (lf 91270471270436) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1712265) (lf 107214463991860) (lf 1712265) (lf 1712265)) (node (lf 1007679) (lf 900818886352863272) (lf 1007679) (lf 1007679)) (node (lf 778323) (lf 16845930564) (lf 778323) (lf 778323)) (node (lf 9445881521099197104318) (lf 8560036937906308562980) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 48929945329673) (lf 15033720928) (lf 48929945329673) (lf 48929945329673)) (node (lf 97926090784102505085681668) (lf 139646433132588) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345490641) (lf 1130531063107223622) (lf 141302345490641) (lf 141302345490641)) (lf 3326247)) (node (node (lf 125356406513826) (lf 10201235480) (lf 125356406513826) (lf 125356406513826)) (node (lf 8560262138234951729288) (lf 1135017065582231616) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 7305793433487435923464) (lf 16577847527) (lf 16577847527)) (lf 3375457))) (node (node (node (lf 9740205143286557491204) (lf 107212987269150) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9002839869819446395028) (lf 918821190502809630) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426781003799) (lf 1153059502443986952) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975031351) (lf 140748629475366) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801187861) (lf 109964249595968) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056363) (lf 1135017065582231592) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 16846258284) (lf 2056395) (lf 2056395)) (node (lf 141304291885280) (lf 7674737355146901635140) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 972861642219094152) (lf 7526974227183351070744) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1035937878814244998) (lf 1008905279020466228) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990885) (lf 1130534362850115672) (lf 1990885) (lf 1990885)) (lf 3408193)) (node (node (lf 31338833174537) (lf 7526983236581629083676) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827885064449117683724) (lf 1135030259721961536) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 8707836055084459556872) (lf 16040960235) (lf 16040960235)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p25745 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42261a780452111098613582610601021e0e48086a117038c09250518bb60d441df9050a0cb41943ce508988220db2843c4950a05421602b906e8fdf205c3f785788f2707440fb47138e261e4a407c815101d420e2ed83b50b6617da81ac78d00fd174e0e48055010f174c81a40858bfe1892000c0850002021a840c34700560d8a7edc16b1fb541d61a79074a0bf417c310507f8e7e1d2a813c21306011e36813878c8347068c08a507d805612a283ac04920e941ee2ee85f2a0f307242ea81eca0ef17747f4507587960dba839c5b320e317642f9506f8692174423b8376a0db0ce42a381c28d03193c340506b8ff217ba3fec28704aa1d643fe50699f621e62833c271022541963ee875ca0c713cc20950618c46417e2c6866c89530d1c2d4846506c5129e25384f109513ef603a8fbca0bb194c2de8596a0b7119c1b1501d8b7a40727bbc34f1eed41662e8848106ed415e14b805720ab1fe4829c0830e4f1f74393417182e2019404a42ab8bca01a41c042a985520bbc155500d838e40323fec1c90ff941462488380a09f00140a2504d839207fc0f5902b01051ff62e5805d03d90dee1a8837a8e6f1ff439b428380de0dfa13fc28305ce09fa825c53d0ad53ebe03a8faea093123c1bd4b2b86160c141838b2aa08f13b427383330db9052e0a58e2f02be3a1a0a5c15d02c638da0a3c14b0022051a822c2bd0ced410e0e7804303b94106192852f200919de4db82c3170119c632e8a588c5719dc2bf8670815b005c0568f7c8c4f18ac2be8626a07f15b41e9856e8ecb20143b2503d8ad614fc37e85708ecf1e243b342978b9217ba0f2c5c103c90a5614b8295060140ee19782a28ff71dec3fd41d9838e00bc10c81d88edf039408946978d461a8437f46938ca619ca2b9c6930b0e1a5a2b8c57309ce15c2147c28f105a204c3b750398d221a3c15084a2853b0a7425141ad831e06b281bc5410ad5202640b8808a06b0a240f65033869201841bb480b8ffa202a818c241060140be024810ea05b07442f18596a0573dcc390502981021d563aa9027902e1c8a812cf730fe5408e3cb88150e414086237901f903e1eee40987baa03b0d3c1e6803f06dd406e2eb85f2a033000c3a988150e0d405e3f085528d5b0c2c3564361868e0d8280ac8150f2d404e0e381d88d5b1a7435650118d3a0c44356500f868e167c1ce8360a01b09442d0803303b51dc62cf83a10bdd1d661628759102a1dc2805c0e5021d40261f3850907f9401e2a383390dbd401626c8552a0071a8c2a1868b0db940060c48329023606e27ffc3150c361ac27fec55509b30d04202c7e70fd21e120e1c19103850ffe1ff84d908093fee28384b70a9d3fe6243874d8e321d327fbcff718021b945ff4ff78dda1bcc62846c38a421b0a08bc6a10d821b0c32985b70b2d04460888009022d3fd60e7803d0b7e09bc0f1470d80920daa385c0030e1a1c2a302c60507dd0e0e03983829fe715543668ff19ebe1f7a39dc8130e750e0e1a8849f0bca0e0a7f7c3370dc13fb62d983689fd716840ec4fe983a20a640fb4fe786661b6a7f2c5b10be53f8e12483009fc309041524fdf8092044a3b9cfd10ee53f7618d81e49fb703940a44fd9860e1d1637687448dc31a8c37047758ffa1dd21bec35106f93f5e1a781cf009600827eac3b51f9920367ea85ee8e271c4c4064ca9995632a42814fd59fa21fd27e9c5c100960db27e8c8170ea90df624883b906f93f3e1dd8fcd8bb63f124e6c46713993f2e07383009f93011c13b8112813b065404e422b8456089418047cf8ffa1f3a7e3c35106f93f161a8837e9f7b0d447e24f6f802e05323a4cfbd0e911ece7b787b29f8b17a41bf4fc38bce07da7e0c0e502853efe226856a9f7b20a43ef4fbb86a20e0a7dccfab0aa920461a885e907051cbe408872e8f5f20a43d74fb78a3a147c52a476d8a36105238fc71f0ed93ed628e831b1f671a843614fb1902e1e327d7c5e903ed1f0641487c09f5b1cfc3f0471b8e361eca3b0c81d0ec13eae7b387e09f531f0441488188f931fa43e447198e321f127cfc18f1f3d3e9e3c987dd0ead3e96290841a9f3f14947cf46db8d461b6a7d1c5ef1f431e3440b87f49f3f0c740d64f9d8bfe188a7cdc7ff0c913e663b58813103d209e2ec85f08bf715ec34845f98bf215ec2fd481b8b0e163431a48018af615f431a47178e3a208a326c81b0c2e1c5c400864c8fff209c41487fe9f2f3e1430b88210c92200e38d88029f0b0c4c7c24f958d3e14dc31786c89f270ab47c8c2f704753e3e0e981d506011d1634f862f0e893dee34e8f7a9f1b1dfc39fc81d0e7d3e2e7c0833c8ed320743b44f8986a60d542814f8788ae121a7b4cf690c993e1628c86170d613e0e0c3851903393e067b3877e9eff0c6408481aa9efb06b40d4831902253dee28c86ae9ef316c42f84f778b7a0dba7bac7531ee720543ac4f7190661fb619e87878e3e1e1a384c7090fda15e27b7c805105d3db619b86fc9ed7039401041c5832207127b4c8011ecf207440d4f658efa3d8e41487489ec320c43a7c7e90e9d3d7e41488268e8b0c9c29b86cd0682209c414877c8e3b1c743a24f5d88860d1629585548357063c0d54343868a0b441a14f5b830e1434184819c8ab3062429783250371155e2ac84d70aad3d6615c832306853d5e30482fd0a05) (q (ReplayFast.packedGroup 6 0x16343395153804e0e8c87d5151808607828a7c77d068144de2e09136a25f16d480d4655808e44ba125c6550495068e02081a2a29b170402581e0a297011c2df827703c545263e18482a28f01141b55145804e057440a449d893a3eea8a1c5c100960dc28a0c02b010544fe0128080a27b00940288080a27703941368112a27309bc0f1513780960dba89ac7f90e4e0202246c4070812122624684890a0541ae393906aa267058c00047e98b660f1c3f4513180923dda3f4c0450fd144462d99110a25f16d4896c26d03c544a61299128a25716b41b051178bb6445a894c5ab03b5415e2d69056a24f0f1c2fa512587d21822891c5db0be9448612082a6a23f1e543948080a23b009403e47738ee60b1288dc5cf03d540ae2e78055010240ac0f5511987a217e288bc3bb050517de2ed83bf0bed44561c285f8a227444c0fb857b03c1444e13481dca2230ed41b6510f80ce0252886c7070e56029a128c03504a2076a885c7bb0fa543c687887f4a213090419782a6a20f139c25251058af63f12881c12b01d94406032816f012943fe01e90f8a1fb13c42b550fb88ce0d8a87cc5b503c143de0aa90af08f21f3287ac03d03b943ce80685a1101943c67e881daa1df042418c8523035543b62d085ee883b172c10181ea882f105c275841c90371b4440d435f806a0d7a853c59f214e4022857c05f215d43ae2a9870f0fc143a60728fdea1cf090413c50e58426165a871c801203543862eb90e0a01f0fd4807435f88ce0d7a870c5af0be51e6e83784770f35437e28e86bca1bb0ba40d6508d80ba423286dc5e11f75436619c90d78a8e071286ac59f0bdd434e28d8412a01300c480450d18b520d8a867c11f06ed433617282aca19713cc2b7479b8f361f3c26050998bb24262863c24701d941a68348376a167146c20a90a989e615aa832c0691f8d41760348828a0b30fac04e4f93865e3e4a82bc3f706c141367b181b8a073419483c500987ee403a7ffc5b906d93fae05480209037206c8594f978a8207127c2c51f063206b234cc2850d313df628f81a89eaf17a41c048298bb60e0240ec5e72071205e02a904c902b0e6482b4813831e3df2402c69d1f2d021e2e580868fe31a9c7ab47e9869e431a3f3c39521511f762eb85f48eb301543ac47db869e41723ecc34920b1071e0e38fea8faf1a747ff47d5887640220cec187033906d60c481b4837706240dd46b38d3a1aca0edc1c703b5067e0c3819e8343061c0d04199830e06620cdc18703350d7e1a3835e837b06240de41b9831206e20dbc189036d07be0e481ee83d307240f4437786920dda367c69f0d9d1b2e34f86ca8d931a7c36447898d3a3e12357c69d0d5d1ac634e86b08d9b1a7c36647518f121d423a3c7890e8d1de63f487788f571fa43f3477b8fd21eaa38ac77b0e291ca63bd87288e231f74388479d8fba1e723d4c8050f511dae409876a8e1f207438742e3903a0b8a3d2c81d0f491ed641487b48e5b205c3964707902a1c1a2bcc7f10af113963ed84e48fa71f5427247d18fae13923dac7d109c91de63ec84e48e1f1f4c27244598f6a1162171c77905c5000e38780028e0f1c1c00147118e22000a38ac7150005418635a85b720c143262f0837aa0f3018483c5085872e4212141c351050507960e781e483b3169c0ec460586a61812361c6a10d854036103900c8e1b0d3c386437d80e60df27eec1cf1fb93fb61a78fec9fd301c47f44fb78a363eda076c19301d9196635286588db31a8c36c46dd8d461b7236fc6a30dbd0fbe1a983ee834f063c0d341a9831e06a20d7c18f035d078e0e781e283bf073c0ef41e1839e07821b5c34f06d50dc61a783708c131a9c30446c18d421b0235fc6a10d7d1af635086bc87030d441c0424b83aa092a22fc35508bd07760e781dc838306440e041bf832206fa362c6a10d893dee18b8f7a86db0d3c1b64369869e0da2148c071052142962f290a4a0ef01c483b50038666400a803c6a3200d3f4e1a78fd2a18f10341b642f185ee0bc415250c5824e0082861c54b0e0507b62e581c9054207b2860c2670601419e0729066a0b70e8482d50bf80d242f62f08fc485570f041a8848f055542262dc90888ebf1dec3af508d84024232859c5df2165409601f83cd02e13fce37b89c69f8714b47f947fd84021ff23e2c4e50f8a121a043c201010e0a8681285ee852307441508fc283ef07440fb8291045502b629180ac8f2f1e5c40a872100fd41262f29048a1771f843dcc81d0f71416e1a3859f20b51fee02a85ef0ff642c285ccf8d067542be1a490ae902301d44084363868e0d8a85bc59d0bdd42d60e481eca11b07242e5908c83d707240f550b38da21a3a7d7c1d11f5d42c6013815f010542be23c8376a15b13943e2c7c510261f527d7c2991f5d42ae0378fbaa153167414b50a79f420a5a3fdc7fb0e5142763c68082a10f05d484e449b8936421a828c07320a142961a88073093e0e02851c5db06ff0d44034837ea14312dc4ef475982ba09543ac46658b5211b4332475983fe0a243ac80868e63205439840bf812e02fa84fc177213b00ec04a50758b6641d23bbc8290eee0b8a84dc5850be54266329868ea12f16bc04247cd8f2e20543e684bea12b07447d7509382d20252848c5b120350dbe1a7836ea11f16c48384733902a1cca846c28703d9) (ReplayFast.packedGroup 6 0x49b2915c59d245548562d592548a0310dc28046b386221aca69fc43b242906de29a81b698d334fc6345199863246628c6c30f2319449e2d99126a0af00bc82b50fb806a43ea22cc34d08b11ff60a987fca4430c4c91052698a7649fa8bfc32b22fd498618b9268a25700dc895516380c2458a8dac511236941f61d1907ca1a300d4868449d8bc212727e0c16b1f81472e18a91caa33b14748ce504986a24122808cf8b2021099e2dd92608497099c125525b8b7a496a944c52523cd3d5e03a8f5683cb012c0f24ff1a35e3fc47ae52878a124a162248554a443145c91052838a2e42e491052818a2e0cfc7c69220a4ff0cb4365517f8a6645fa93ec53f06661b7293dc53b1ec63d7c0dc828b0d9549e6377852d0aa549de08d8558a4eb14a428685529ff33fe40dc52738a6a04740dc52718aa649be7f886caa4db12bc7c3526b8a8e0ce436e44e587ce143c27252698a32067a933c5230359499633f8c12a4c700f48ed52618086078a92fc02b0b3e20542e4859f052e00ac3fa87f31f6240541b184b1245d10c629884570862121292ec0290b422052125c0e70495107602a841ca4b701241b850a3879e428a92cc06501ca05a40a452578bc218d282fc5b720bd34fe1cc83a51a7d495612b81daa46716e49195253850e07b2928ccdb19e20e24671524f8baa0184829cf7303d51f661e387d884a309440ae90530ead27360af89cca2cf16b48b342518b5a0942926c59f06c1492e1d887d89f731bc47dc86b0a493010c8ed5247808e476a84dc04b23b533de2d7909b2271334634582ac98c3334463047138e061b02332c7130cc93346668820919ed48ee2ee9240a27316bc31251238b5e448a858c78d216140362df91388beb176c2da85f48eab1d5480650298b7a48ea809d029202549160fd80809ac714ec0dd4ca98a320c5c3584ca19eca0cfa280c501084a108c6b14c9f843a1d943c145018a0213dc27784fd194232a42108c9ea4872b640518b0487e70fcc3da52418b5e17d2914c5b9007e0f24914523f88ca251a911d22319b548f62c78581089e1892359c0fb0d6548ee1e28368a31716bc8c58624a47311d49174c6d8bae18d2634cc6d071631a291bc72300f948d639387f921a948c62dc9230a4670f142058368a463102c042522f80ae0dda916c34f06a20f7a3ecc5b924511e5e3cb87d8a457171c2f75161a2c20202914c40b06d9489e0ff8163010545968b281d8a44b0ee485e522399c60e2c67b508b88ea0a140298151211541be192833e836f04740db47cd88ee1f3483752218146067a90fc43b0a12028c0cf917924294876286918ca4373e7c0208ee0a43314b434f81870a1a1c3a90bc34f06a6104a90ac5092309484e334866b0b2d050619885450282070a908c5290a5a2fea907c3e307b6176c7dd412f866204bc0df520d8a8a04c40e0443188621c6c3e3520b8a8a04c40e1413d866204f40df42d38376088e3a48552843f088c169821ea4133c346fc838d1e49469634e86f323491ace288865d0d66407c8e951e7863a1b028e9c457096211ca8e4c32d23a53ba629291c89dc314948f34dcd9b9a3ba41018ee09f333e6412e51f38a4a47ca8eec31923b91f5e28491930fad481e22b87b4a34b4694358520588ca3032901c0dd1f3d48061f387b4a3ff46948da51fd8c3247ee21e91c0a3f30cdc36f51f78a3e3dfa8fac82d0d9547ce08491e6a3e302cc7cf51ef860e47aa8f6c51d0a7e1be42b751eb867a47a63be8f5f2371479e18e81aaa3cb02cc0d451e38a7a13142b551bf8a7a15b2852d0a51eae0a9240fd1bf103d4786196853b0d99477e29f856ca3bb04240d351db8b7607828aac5b722aa18928ecc6b11032475e7af91aea3ab14543584fc1853201c47e051d39ec206f23b1c30d047a0acc0eb82590ec6088a8e8c5bb03bd473e0fe8646a39b16fc2dd86c4a397186c28a86b2a3930c747d9476b8a2a1f5a3b1c76b0ec5471e0778470a3831bb48e051c58a7a15ba8e1c5b701094706193862f0a6e3e6a8dfc7bb08e546f60f8903aa3770c9c36551b98a6e466a8dbc45122ed46d6188865d0d5d46ce069809ca363114428d856aa35f14e4196919aa35b0af419e51ab848209f28d4c415234f16e41b751a58ef2208a8d1c33d23433e04358477b8ef60fea8cfc3e707f5467629f86f90ad91fbe3f78798a33718bc3665199821209f28cbc53d098a15b2219c3e7086546568548418a327208c3d5854e9f373e6c3664f97866a3e5a8c8cf610375463e2f2837a8f671ecc217518d81ee06728c5c5850be146262708400a30f20843d4918587ce10028c1c779106146063dd846e87ff028c1ff517f8cfe1b2a1ffc35922fa45e41ff517d861a143c05180ff03413e5e0648f96a2f720043ee51798f521d0a3e4c7c910610dfe2f2837e8ef71dec411517787de140a8bac7a908011ce639f8738a2e7011c0ee5171823219e4153516f88a617e28b6c51f035945ae0398fc6a2d300f40f0505d878641723b9d12904a61dca8b3c15d04a245963aa80009f4f00dc8948fa7095106960208115031e06942814f6b80d63daa8b1c5d503d5458639387f9216d457e3908f730839457602a8080a2b714fc36e515980de42f284ec02b02c64274254505b804e42c43c6905aa1a311b486851578b9617ba0d1c041034604547c78feaa2ab))) (q (q (ReplayFast.packedGroup 6 0x4e96285850717e14e8e33f8bf6a7430c241838a20a73f4e7c4e084b517d54e7e25c84af138530ee9cf89e1096a30ea9cfc4b9095e27a29ced17f17514e6e28685090a0e29329cccabf095e2b129cbc5090a0e24a2941c31325054e5662584af18854e4e18d92130d8949c6296927085130a2457552cd86324b3413e827b039e4af29c8ca81158e186c55b538f81620082881c24106660a8a121c24322054e36192834094b7142c286850714b54e2e5f38b432442291a5e4c04117914dfe39f92209e473c8c79c83991bed4d4e2dc83689eeb16e47ba529d95524dfc53a4ef186661a149a94ee582160132511c309060e0c2c51147498e9206e2111c52f044606e276fc6570dc13b76134929c9b9714a42a94dc982fe09b40c14dc79b963b746e481fd0412371a76ecdcb041608046e34dc99b92080c76e4dcb9b963b7c0fc82051b8d3b7e77881fb1bb5372e7728edf03fe372a9bcd37913ce12bc4ef52bfa57e2fda9c3c243270d4e2625c84bd18194e1e08180eca70b0c1c18588d2a7070c640c792979f1e4a5c180528f9f020d0a357c30b251e1aba933c0b324cd4e065f784b717b94dfe15b8a98a6fb271c25c8beea6f7142c284850718454afe2578bee85a714bc19282d28ca709f4329930f257d4de625a84b918714dde2948482a6eb12d45fb46958b26162434a53738022001408a5371a4423e3498a536f8b261604339536d864e0c9456651c3a512470c774536ba29a4744821841693cb063c9b549bb93ca26ea9b5c52525a12b0e2df866e84a300ac12849e59586279297dc339031e1a8c18e8f8f25f54da62a191f8a6cf061c0c48a02816b148c08380b49ee33dc48bf5365857a2ff29b1c1fd1bf14d8604f8f9ea6bf0c1412d40b5816a06a29aec30b0d6130be770921b0225093e3b082e3049e08725aacb55185e18645b44b558c2a2d529adc5bb0c414d6626b819ca6af4d0c61e534b97fa4d2c5e6535581de09629a9c24905494c7e193931ea6a30c243a2534fa6861c5c8da534d857e4c0c8c6534b85622e6a9a4c323064e2f3a95cc11d02c9198e95c82cb0cc5266e097899aa5b70ccc96d53478bb6165a989d3130e810a3e195867f051e45fa9a2c22505e14d0e187851301fe06729a0c323067d4a2e194928aa67f15ec337533d865646e299dc2091df9198e38186628ccf2f34627867f188d198e6ea8e8e8aeb199c2ba8662a6730c9c8dc5337860e087294cc63125314cd62f18634a6670c1c1105331800a043a958c31b25621b12997c04904f14cb613e804704f54cae29d832d03714ca6196927a9ac70cb46b1531ba63600f413c5327a5722ff2992c5890bbe4abc0104dd984023762991cc7b0d5631da990c20d04752b0e08f811b158516362c685850d294c7e7b886cca63b200c3235191a3c20cb429d9190a63709e498781e0a63316ec31150278d4e409a952c6a525494c5e2f187929b674b745fe4db19b7e36cc0fe8db0a5f714940c78ee925f617fc8035315860e0d02989c73b02c94c46987915104f145c629d832d1ec63d7c8b8530f84f216fc13e530d86620a92985c16501de3b82958c27b0b764ac2961d2c304414c2619386e9068137569838bfc9ba30fd48954dc79ba2371c1038dd4a5cb4b946da8e7304063a22983c6ed189d4c162a38f88a6073e3419f4ff988ae14d47fc47398e72059a97fc51325fd4c06289830925ff03e40ce52fd826646f297dc6a124d6401c2a385df25a14b6696c8bfca3a703e48e952f98b12163c31a52f7801a007c0874f83862e3e0a97ac62f1da94bce1c58deaa5e3090415152ef838601ac0e252eda03617cc2ec86e0a5c34b846ec52eb9a7636441058c7ea5d3117c2814f618a6a0cb48bf81231ec14b9e973820503fe397a973cdb303f236c2972d2e5040207fc6df52e59cf2082c6d952e380ce1e4a947d28f10493e1e2588f86a5c3373c0fe8e04a5bf0c8c15c833ea5bb1bcc62646af86161aba96dc68b0dc14b664f682c3162d4b5e1848307143d4b563818e8ea5a718cc7f752d19f12045a967c13506f2129a7b0cf61037145c6934917103714b360ea9296a5971c5c93052c98a0a3dfa862c12d21894ade95b8f82a1af0ce405c90d6a58f3d940dc52c59ece1ac2066c519062e4b140ce40cb819a032a962c7171ef54b0e3b28742a5832c5c15b8bcca57f19b413e52bd820a043401052bb8a72400295ccbcd057227b295bcf8d06814ad61a08f65037527964f28123131d0bde17b82e904f5032e06580209793040c01049bb93762f2408e8a96a567090411782a4848b091432c46658cca4342958c27b04fa011c0f048cb918e232c2cb4b558c2e2d5294bc2430041195e3449296892b1a8c7f785030bca195c24a8694a55f084411d52ad866e1a8c344868521c939d67588e6503fa39d2872cf8f21ca0c02955c32506462a5a954c04321f14a9e7c68342a54b091418052a38afe15ec34a52a19942400294fcf6506753dd6022837083b73dd40ed529d84be0c0294dc54706721b8294cc6330b2d4a5e3428596a52b0c940dd52938c624492948c77d06754a3e3c38340a51b1d44272528b824614d40dc51d58c2a475293fc2c3068549b618c81aa9f871a7c7e14ff18dd63fc292fc38b24bd27361d189cca43f0c4c90f522780aa489a82dc3a120b5429e1c890a6815b001c05652558a52) (ReplayFast.packedGroup 6 0x31d401585a501aa178c30a86ab06c2362c3c590391ee6174c69a45e38d421a8c62986ed0dd6114c5ff45d19b0e03543508c1901aa1a8c372861716a1021e62285a3010e1904a02441d8d4e1a8c99a40878d4e1a8c40086350bc6021c3f98c9901aa107414b86410406037c6324087810e10762cf859b2811021e06a90151ee6174464c8061010e10740f785d50cfe037c27f84ed0d421a8c6358c672632454481c8c770836316c99183f9186d326698c86411a4931162d182ff1b2236746ac93191b2e1a8c400859f01aa31148a88c9907f249347d887f5052e32f41178d2a997b080c06f8c7e988b008c0f045a3988a168c31b863d2632365a64dcda11ab250346604c63808e44b22d1d3190af2168c6224c5f9a6e082c63b4c4585fe35ec2bc8d910c724c646c347ef840634a22d1c6371af90bfe64d83d10b6a4c642f985d927fe0bfc27d84f506e612846ca8d4f1afa318c76742ff99360f442da93ff18be4c6480d85f30bb232f42e1907b05fe0d242fe8c451aaa352c68d8d570b460724842864f0fdd311631c86a10d46311437e8d84988b18e46228fd28ba707fc2e94c458d421a8c232862f184a18546224fd38d421a8c37e8da0997b03546a88d7f1b26366c01585a5210a1e647d884a921f636648a58cbc9937035c2da87dd1a0610b464d4c5f98be31f61ea85f898bf16d41b984f509f631ac62f8c7b0bf217cc1e885d918e6128463e8c6388ca11dc61c4c5f8b6a4ffa06ad11501a915e62b3869685ff13fc27693192552106a0eec4ff09da1054924841281ab33e406a81dd0732318a0eec57919cd035606a80630af20e1406f82ff229a07742da87dd18be0e1c651842d1ae5317e64e842d1aa107769f881dc85ff037c2bc91690b6a17049f88d5e81ab00f42bc8385012a03541a785810b12078c06f838505da0beca0e93f118be3de46af81dd9a9a0e1c6b740d5870a00f404a82ff09fe0bb417d8fd301aa0774a0f93f703c9077627f82ff070a00f47e980d5012a15e417682fb283a427c0bd91b3262207728d9c4ff05fe46cc7e940d581b6035404e4fd3807a0e1417d84fb039e0084a0d8fd2a83f15e48a6941c9fa715e41c284ff09da498c06f80d908323f4ca0ed41d283e35741c38d6ca83f0e6c1c48d5aa83b350c6a3838f1a95506e0b8909f01d94fde80e8c5e8af315e40c6838527ee44dc6a653f78af20e149fb522580ea48929fbd13724ae44166a88637281115e6a0d83a5039e15e48b486a50d4e0d449fb859698cb4c6463b4c5fa13e05ec13e4579a8360e841d283850b7e16ec2cf8347220a013c039807500d2317c6328c7318ee31ec2e5925718f217f42bc940b18f915e60e4864f051a15e43afc75f03dd506e0c68385283631d40349105031a506c8b48c74831b073c2da818ca8370e8c1cf83851ade35ec1be941b212a495c06b82ff05ea08eaa0dd40b05ea0bec7de82aca833014c0ab9140a82f3e84868541587c63f12a09c02b201d4f1e35386a506a24f1aa08d20518f5503e24986a50d46179c347513b808e44eaa05c6a50d46502aa06c38b21a1502e2f29347891e1a3a8e4c59f074a420281cc6a50d422b0e1378ac28e231a94351868f0d2211d4142871098af14ec8e44711a07217520c6c6a70d4a0d449a3418b8316063462b81c90e21502698c8d4ea80f16fc9ff5405a632364aa01c59b102950062108d98a7ff1a94350866ca7ef17849fb8c78a7fb18dc76753fb8d464be29fcc3f906c14c6635386a12631495e35386a324ad4fde35386a10c6e4c6463b53f5870a44da8a0c3a522814fce6ac838d18fd4fc69f88391073a350a9f8cd5b0716351a9f7c57b0d1d4fb62e485cb1a394fae2cf859d1aa918163028502a3771bbc8dd4fb9889218547dc53e98b3e0e2c14b46658b6a077a12ac2550cc94f9e6d882090406397a989c0f926264bfa849c3250a5e3ff279dc3150c2e3ee276fc32f1dbd3cb6032803b212537ee6fd93e71e5a0e4c79d53e7872e0ea47934dfb9c0237ec1c78df4a48b02cc20b5033805249122eac5d520654f9614292e29ce7398473981fb1b690a8e7ab82a2a4df14b4937533180224cc29f1c61915b54f867d68550a0230c1430b9010a7bf3e0c83f81b8a7bb0c2c30b91a126294f6e32488030fc94f6619b86daa24b1874892481fa36a197440f53d7861e06720dec32d03794976104925c815b063c056529384264a4a90ac03324294f562d8907aa43b0c3c90e449d80e612728d2c30b23493ee62858fb8a14b01cc85253cf86124f3a9e9c491279142866f1839d1bf912f625e90a0a7a30c4c0cf52c586164b12932c00f000a02da5dad26517694f3e981819e8487040c12153cd8e2e1daa9e5c32524e52f662578bd8a79301cc1c053c78bd2165a7bac4111ee94f1614884a08c1308240fd8ef4842b08543044b0b96162be42578afa961712dc2598b0aa75b4eac9d653c38a5a3ff29e0c3091ff94eb66f193ad1bf94efe18d86c4a4df49bc2aa53bd880a0d0a9ddc5250d894ee61ee834f06ca165a9dbc3271f853c2e1d28f0aa5030c4c94053b5a57a06aa9d9c3550b26162434884aaa7630c240cf53aba7563c4c1c68f28a75f4eac6f193ad871637b29d5c399074a3c029d4c5090a0e2f8a984c50b0a0e253222ec30b2611090e22e8242a53b4a741a153a79fa60da438685bd04fd)) (q (ReplayFast.packedGroup 6 0xb146b9808b0b6a07743519151191e0fe4317893a85ff11b44a342c58d4e175c351863484731a9c351818b18da062c162823504710b1603081dd053a1a8435186430c8a1bf46cb42398846329a0f6c1dd0539062e2108d0281b70364649408b80c2077435386a101b635342da808b01b635340308d470d4e1a8c31d8c6d1aa1036e0308d4700be10842118d51193a08e468d820301a631aa045c6211a9d017e030805f03ba1a9c350808b26b6353a045c08b00c2017c6a686431a8d022e2da806100be351c35386a5039e18ec6a885d727f6165a02fc06103ba036c045818b0b6a036c02f806103ba4ffc35082c48317036c02f806103ba1a840c585bf03da190c162cd7508da0a6e5888615160107b66b78d8b07ea11b4580418b81b6169402f803500c207741a480d50d4e1a9435086a3039e062c6b783f5160e22a44538b0906c218342cb878b0c76170c7b98d890e1240b42ef8d231b1a19f483c418b81b6190c06d85a500c203548a88c8f031600c206dc06103ba1a9c35080db26b635c206dc05f00c20774a0380db05360a740f68d86853b1a9c350935a85370fdc580846d1b2a50048708d8a81b7017ca0380d5214e4fa4a0b80da83173ec43fa93e881b736549248c9681170fd4582405f81b601840ee805f0116062c647804723b61e646b8418b80c249246b8806103ba0dcc06a86a122a216d41ee8aff15ee186c569408b80be018404580d9191d022e02f806101b6491c6b883f9031500c601893f880bf036c0c583f507ee022c02f41ed8b6a4544649408b808e16d48a891db1925017e1fb83f501aa1aac0458af906b60d7402f81ed1922316c02b913527d1017e06a8f2d00be07b69248cfe80bf3234648805f1909022e1fb86ab2296011c030837301aa0f641ee817722e6022c80580d9191a325c6488c850b52017e02f9253084207b46458239192907b62118c808117452c023808b0b020782045c2ed09da022c96680a90359062e030818a81b7018465a80db0317077458240db87ea0fdc65d924919050186a03881d0b92062c03084ad05fe0dcc06a86a50d421a8c0e793eb053635542f787f30fee40543ba90af199207b42348cb101b60f7c63585d1210a48bc126826d1aae11d42588d2d053a0b142bd869883db12b406a81ec853720740c5806124be172406a829b08ca119c63d8cbf01b61dc466687f3202a42ba14dc18b161d07b657c80df07bd062e03084ad05fe0dcc06a86a50d42037c1ef818b1a9a31d402b81ed0b7e452c65c8675139a057c233826f03021f3469a8d8d03fe0a4469141ed85fe062c6a680df00c212b41b983df01aa48146c5418b81be062c63582031a361074882418b8316037c35286a103da2b0c98c8061095a0bfc1b980df07be0354351829b1b2a31dc23282031822349420e862f1b250a6e03084ad05fe037c1b983df053613ec3f78c7a89f703543508465181e185c5a4429b80c212b417f837307be107414d86371b310a6e06a920483db319c98c820318be346431b841d1a71062e17f8061095a0dcc06f83df01aa13fc276820b18d6319498c818b0b7e452c8a88c5d0836316c23383f91811062e63584ad06e60f7ca0840db807a0bb427681692016021e06d81ac80c30354043829b0ebe20740c58d4b1a6601841008d21045e08b46bf842d194901866998d8318b216742e483730d4a1a6c27a86a309f642dc3fa87f30ff23ec47b990150e4e50343888cb718e6174c030908d03da1754665828508ea49620c5c81d0ebe0a6c04380d50d421a8c45283d30af22b7c61b818b16a234ea0c5c59d0b921a8435190b7163e2c743fa87f30ff23ec480a86e51b46062c6ac4c378d421a8c63f8b51963e1b9458e4adf8af222941e9881d05360bfc97593190c82317a213c4270f69062e02b872706921a6ca0c871100563154a07818a914b2074043843701aa1a8435188a50ace305460d8c190dc6142c296854f0fbe1f847af8f670d961b2416886370d61229606a86a10d46306c60c8bdd0dd2345240ec2ff19f11f1606f8c748f330fe4582475fa80e3412388c5c900564204a0c922f06c2115c29883e70a1e1f122f1c057004e0574041429d9ee61a9c35288a50b2e179c8b18d1a8537021c17f80d5053a40e42f18d8b1b3e0a6c694875f0e22177c6cc85790c7a36823afc20301be31ea2f1c29d010e0bfc2f18d8d0af2368c32093191d9d0a6e35286a30bce0a6c34845e3853a0bfc06a86a50d461aac2f185c90f321a3c348847509260a1414d881d00c217543af879e903b346c6578cc721a2017c834479981aa0bfc14e85790d56178c2f385df0f3234ac31e8d268f33177c14e903901aa0bfc2bc86ab0bc61a8c40e82850ae611d43cc85d4903b0a7481c857916a220723cccadf0f312d463ad8adf9f62326c320863d2809207603085c903dd178e3518d4d197243443c58f73202a20742e185e71a4601842f1481d8d4a1a8c347869108ea0a6c2ea8d228d5709b48b9429d810e0bfc1b980d50d4a13d435184fb1af6352c6c185c9207236043558cb718c615ec347829d0d211aae1b986a509f61a8c27a881d1a420184868878b1ee640542f1c5d508ea15cc14281ee8ba7207469045d195fe2be432e8ade8b4700ac0404087810e15e467a40878b460bfc62280871a9a35ec6c493191b0e107469185d107a6) (ReplayFast.packedGroup 6 0x17f42e98e97073236dc06f8e9288f303342fe85d308f20e2c1c68dbf01be3ac223cc0cd06a217f42e98ea50742258c2ab87e108f2251a2fec0cd0bfa18361a8834f0c1a3a441c88e968c1b0e1c1ce8ea48bfb174c06645d786a20d3c74f83871d59174e1c285890b0217c2254c3a525e5119e2548f8286c74f3491042e38396073417143458a321dec65440cd868a258c1b180cd07f3119c6748ced09fe3ae2066c363123e114c75783f9032e007c006891f06a20d3c22983db0126043c2e98363002a0334421856b206e38d429e8155028a394a1fcc5d306c60fe4066894687f33abc2b28ec4868b0d8c28c834507f224c448f834f0fc21cfc7b392611952027c305844f082d0fe62e985d70fc21cfc7b3926107f232a22ebc3630a320d122e9c363069e3a4c1b1841d12c6247c2278931062e14647dc91d50c2a13843bd441d883a0d6c1a7855f0aca337c66d8f88883b0d3c7494363923e0d8c20e44ff8ac615747c4441d928e16fc20e84ff095a0c5c28c896312aa132422b884f25fe03e42e7c7410f7611c227fc4c312c5107621d85cf086e13fa1b1c91f0b7e0d8c21b85d3083a250428c85d70fc213fe7b38ca9069e1cfc27f92608baf12b42e8441d886e107449445d386c6247c23c85cf8fc2173c2df84ad0a32258c2e8c52b0aa5173e21b841d1261171e193833e8b7f10dc2d2c34f06a20f642bcc5890b0217ca20ec51b083913fe04f860b082e24c227dc43b12610d8e1fb83f506c512a638b8ca888f31cfc7b38f8308da3dea23bc6a30a7e3e22233c5671a22159c2ad85611a2a3e2220ec353069e485c20a860b013e0d8e9658ca8819b119423380cc86b70d3c74f42f58af6161431242c580ce421a155c0510756020214ecf73202a433c85a428d80ae00a4809428980a61e5a11cc3150c2e142c35840318b4a00c20b8c1711d763abc1c88ea283db17b453a41dd83ba394423d8eaa83bb11e423b8e56831b038c80c417182e23ac41ca8ea082e30e9c1c78ea481b72c5c2f68c1481ab00dc1b140618fc23d7202fd14d039e018421b80db00f2017c0c6817101aa17a484a8075278e0a142df822f045a3ef47dd83e308ea123c11c81dd051235420eed4130f16203c0ee8d99084a32b20eec1dd084a366c2e3868083bb18dc65540d582e2017c0c680db00f2018406a81cf03ba3534691802b0b4a0fd40e4805506c21e2c3ca8729010207fc69a90391b160a346c482390b9e07b2146c3510d4e1a9435185e11002165a11ccca7084a36220f6cd4d0b4a0d1c21b806f046a36242fe87090c9e36342f2940b2829077611c817180be06341a880db01aa1a9c35281cf03da353c6c3802b02e2364c2f085970b7e36540ee8d250b96080c02a916083bb07b40b8822f1b2505c60f6806100be063431f8d8680bf018421b81dd00be05c414e8d6082e3017c6a181711abe018421b80db00f20f740ee80d50d4e1a8c1fa8af70406347499a86371ac905c602f817081b7036c02f818d02e3018421b81dd0d4e1a8c14e8d610c760b1206dc06100be036c6af81ed0c86358206dc061086e077420e84a901b60a7463b40db83da036c14682ab02e207b46be81cf0d4a1a9c1a88d930bc2165c2df8d9508ca018421b81dd07ee30820f6c061086e07b2155c3510d4e1a940e78d4f1aa216ec2f08596851b18fc0304171807a018421b81dd01aa0bd417d83c105560d6c27d8171212a0fdc6628bb319aa0a3468644fb99fe492464444a9883a018421b81dd053a361a20ec23919f10d6e03483c1055602540b8817b054d0a262128c9c8473190c030c05f00c20d6c11c87c5031a107211cc35b0472017c06a84a91a86357c1a385a50b6a0a2432a90391966359c868878b0be6170c2eb85d90bba35946b48d1d0bfa193c0e487088513017c17a82fb1a5e13ec2ec85dd1ad2347415281ff051113ee0e786a50d4e16d42cb800d21f112a611c818d06b6495c6c4835d0c7236421aec6a10d461bf21adc05f06b60d746a192571aa10d761ad806106ba12a427d925718f113ee1de90bf1a0512a602f841d81be31ba1aec35b00c2017c1ae8d65005608e402f80d50c8235ac20e8d1d27da080c2548d2f102e058c2bc8d5c8953017c06a90390af2359c14d8d5c86bb0d6c92b8d0286b718dc11c42c598da359214dc4a91f421dc211cd31919fd01860ee8061191e0a746b88d470d420fe46198d4707f2022a030cd4703ba03549248043208635c40f0824d0b7e35d4030826d196a11b48688791101615d430a808b8c2e2d5a030c05f1ab606346b7804303c216fc6ba857b249235c46a3859f068e077406a86a10116018458e86a50d4608e49a38d76847348ac32785c70fe608e456a88a10c1e1c2211cc6110c36229c38440619aea351c3508d6d08ca0a6a02fc0610472017c647804303c21a8c0678ca3085a20046b9408b9a62082c06c8c7080bf01840ee805f011608e41628d6f06b60a746b886a70d460d748b9826d1a62080468f8637266a35ca1aec3f91aea1a8465a846d16a6185c611435b8d4e1a8c14e8d710c6e35cc99a8d1f040608046388ff51a610b1603081dd053a16d411c808b00c2077406a86a70d4a073c6b882c51ae617342fe835b0b2e17642ee8d771a3e0d749548c8e86bb07242d283490d460fe4018878b202a1c242ea867b18690d6e11c80611ae2)))) (q (q (ReplayFast.packedGroup 6 0x2cc20d483d9dd2258c4e6883c9177212497c483d8f2e3b42340c0cd0d011b5620792f912f212b431686e30daa20f42b18af70e0a148442489630aae1f8439f885d11a221fe2ab87e10e7e21fc910891690ff2d44580485d90c622ec9108902907b1b8c35184ad107a3e240c78cfb11fe1e5c37c89630aae1fac3c3885d11761864481485d922e217430c887e90bb0c94498931510b9245e4348931111523fe0c7883d0dc60d4c1a78b490826159c4b18af911fd103e97c8979095a18b42c785810c16188c20786f91602258a207d2f90b1e16043118ac3107a18945d98963139a3ae44b1858f0b02188c312923d081e3e7c48b88ff90ca23fa5d9d2f908a247b2443c38b1c0921964328931110d2b0e2c78581158618925a8c61910d124de2c785810c461a8c29f89370a3615843cb8eb2926f163c2c0862306a60d3c7c4841b19f61e5e3cb88d70c3224da5a4c353069e113c20947c58f8a25ba588c09f1f492c2628e8476960327349ed855695ff3c44793838b1e8122761a8834f19f2337c1c58ce690af227442b4af98b1216041a8834f0be2488a44fc52d0a5e227a57bc6d506b61c1256fc619243d2b0e2908622903b148c40e497982e2247c561844f12f12b4e2218962958725e42fe845501be15e491649cd8dee24324bcc1710b4a247a4adc30906812536185900492834f2c7b2906e922304744ad48a7914e2442478c60d06a20d3c7498ea107163ac2475d00111e20c94475493b86a60d3c21b841309f523c6800927311e120fe091883e9263143418490929253142c1859092924b4f849a14917869e15d474f480f81663e7c407486b8a1a141c435489d819a227246fc3991bc11ce697f80f90e7123161ba842e91830e1426a81709163101419f48a9a6fe1f8241ec1911079229e0668862914b063c2918f889143027c9e8486d909e12d44aa485f887a461a424c0c921b1210e1a88545026205049d9483d8d464c1240ec0b30829205e21e9184901f163c2c08353069e148c05986230835202e29c818908ae4a349e541af863a06ba3fbc54309551aee19c920a8ba7148c8f2446d863609f21adc6a1031e14947c442539f1a0672043c08704a60d6c23689170aeb0d4475685d307163b2a17dcfad0aad094e00f800d021e38f2043c253003e003408782fb1c7a021c290851d095a11ac35d8575086e155c3f0873f24421fdc07c883c8fef1aec25684370aae1f8439f9221118915d6043851d0d76148423583850d520d3c21d85571e221f8423690d10e7e210c3c8921d101615d235dc94101f22122235c92901f2210217dc08704a6148428e801f001a043c282834f10d620dc436886905f61afc3058e3d08da11ac21d8f1088d712b421b85570fc21e948cf42fb8a421604006801b1fba1aec18d885d016e217c07d8e3f1c9a08647044253869e094c74f4257819a253407c885084a7007c006810f04ae094c4354257803e003408780cd129a094e2368e3c810f021c6888f88810f0bec176805f0fee021c235825300be345c1a78d5904ae3302129c05f1a2e05e469d825311d111ae140817904f5021e3fb834f1ab2017c17682fb003e00344a3846d1982044c13d846b010e133c35185930b121a3c6d1805f1a2e0d446b5897512aa19fc24088f9199e0a644588d2b03f640fc63f446b928e0d3c6ac846b0fee12b404384c312c61a8c4ba852d0d4225bc486830b064e4012043c01f001a0d3c6ac846d1982043c48f83511ad60d3c6ac82ed070e4fcc0438d788fef0d3c6ac923f1b091fbe6e281fb1cfd1f369738e728e8f163c2c08353069e188c20944e58e8e1392374c9750dd225ba3e2c6f3121917f62bc85fc8c231474350835306aa18423afc18f0a3e11da33dc51d0a3e248406688648c2306443af45fd86a20d3c2fe845307b117f60b8858f0b1223fc3e286a10a3a467449286350dda18bc3088ed51a0217f2308c171124a18bc2c785890c6a40dc2b584f70cf6184475a47c582e223fc49086f308f11e6637289748f2f185430b88c08eeb14f42514699923e05c634c81708ee3147c2b6475f8a82140a38bc33524151a6606f86988517055c145883e8e2342ec2384699869e0d4434c85d30e134eac1cb83ad07463c0a355c389072a3792353c6eb0de225e234cc34f06a20e142c485810d324ebc2f88dfc84af11b412b88de8d3316042c4838506a21a9c1c486988d4f16042c48385069e378c1a88ddf072a17c46f2469b874237ba34cc3a10be237ba340c23910b919d608e8e2c8baf0cd40e24479819a1aa42c785810bae11e428d851f0c4221a430a843d1d6511e606686a908f2175c33a867d88ee1bf233dc477124a163c2c483510c6a18bc75446759d720d4475684790b1e1624439851f08ee18d431cc4211da918464928887084610848c8460f8a36485a2ebc453083a033423c88650a3e11dc492858f0b12175c2fe863525e9175e229841d019a11e4432851f08ee24942c785890c6a18bc6814479831e21ca20ec351069e1072066c351069e033423c841d883a183c2eb925119c60e1c1fc460f86a2339c1c585d319f1175e2eb835306aa17f40b8855d0ac6140a0b8c3510ba605c22fec35306aa157c2b285028baf10741a88ead0bae0e241fc8ec4883b10741a8834f19be3a7c7488cdb071e13fc74a447988f20d3c1a88e91019a) (q (ReplayFast.packedGroup 6 0x251c4748507087e0d3e1829092854f0b1c88441718286006c48f84cb02e1050e00d8963054e006c4b1890d12ea1bbc00a889f028610dc2aa87df1ebe4ce2169c015112d050e48689750036258c3778015001a169425684c7069e050c16988968287006c3818963121a25d437784fb02850d3e4ba890d0036258c93c87eb0f0e00541a786290a922294439434f803624344ba832712c61bbc4ad42eb8036258c153d397101e21aa144c3052359006e153890d123e1074371801b0dda25d200ac849002a258c4e6897505120054006884310e6258c435890d064e20f42e887eb0f0e256a00ac191121a00342a086110bae19d400a8f888513003417591f305124dbc41b928885d7003414488491086258c353800d0b1216042c9868f0dfe19b476d8ed90c42207412082c723310a2617582a708f2184420e8920803717f400684c500360a22153c2a700190bfe064812e85f31eec3d342eb8dc600348fb875f0a3e19d49b791e6854f13242fe428b8a661a7c22b85070a9e1f7c7af87c10d961b2424182dd084d0a2629f869484f30c9c296850b129909462869279080a007a0c5c305057e0cfa0a1c01b06a23c9c2168f46819b0c2c82040878a8a095a040c53f0db10036006891f0102258c2fe8589001a16042f88351069e227447892230ac2156c7c440818a962304006891e803f0c242e340158bfa006c1a883f90316339a006c00d010217f400d84c306a2005437183f9003e1bf435084ff01a6140200fc5fd0ac61b8c37c8086802b020400a87c50bfa18e41fc4015801a02042fe84530986184400a80d30d01005600f8015028a218c7294087819a11da040c00d12c6037c221801b06a23ad475080d30f2d0036043896310d2050c04088510d46007c006834f0da61c141ad82511d02335c7c486b7021e3a2c17f8e2e84a324344b187050da60d6c42789cd057221cc47c850d06121a2c43685d10fc21cfc97f89468103050c0438963139a21a41c285890b261a3c14484750e06006c1a8834f1daa3a7c7568dc50b9a00ac02b922f0f3e1ca403f8081058624320a1c869010e050c1288351069e0a2c2bc827907bd0a264b189cd25a909464b1801b003e005494d83330dc2150c4368145224209442678e8684a3213c48682bf11d1050e0438963139a21a400d801f002a094476d8dc31d1a1c0c94d81431cae0a240ab8845107e20ea128c08700360d4400f801506aa09440a181490a8a4a6c25082790517258c4e6870310fd09e60438963139a21a41c2801b06a20d3c1e887031d963b5474f8ead1b8a3a3c105802b06ed09460438963139a21a412882790e0610dc4e6801b253614ac427828910da155c3ef8f6311d6225a144c35106aa1fda13cce591b8a0a2c7474251810e21a41c28ad306a20d3c7508e931b76394c742802b02ae0a22043c8690b12007c00a85930bfa114c26180870d4218448f681450d1e094427f82f905e60a9c3cc425188a6021c1a8834f07ba21a42c7825105d644e477442518a3a16242c985fd098647b4347801f002a18440a28351069e0f741c2800d021e0944360936f0e8e188412090f904f11d1e00d83510e8d19f62108eb684a316242c9868f0b020d44006834f05ce0b947ee82a70c423aac74e8dc31cde3a3471d8057040a0942043c453003617f426185810b2619b433e88570ade147c04386750d2b1b7c36c83330d29215e29f867510fd19f62fe86e30ac619f4066c01f002a06440c78145019a11e442b8911198521fe31c8eb890d30d441a785890b0217cc1ee83df08a621a4428896290d30b343818333003621a43708543099d21a6166868b099d0dde02b85cd01021c8480a837708ea133a428c01b06a2273476a8ead08423ae421680d71c3d20de38287030a8e0d6a066c837019a214234cc4ad0d31219618992fe90c7213c44b811d12a9217697081fb04123be23f7c7ef1ce1210610582071b9d20f64a384af12a920764b788e90cba251a3cbc42d1c2d1a0600d86810842108c70d463980360d4431c8eac8c5313b4350858f0b02188c90b858f0d42160431484ed12761e5c6b8479980360d4431087479d6e3aac374c4211da51b562168e1c8d03006c1a88ea11c2a1094754467b98d2363a33ac79912dd188647c89750cfe2552307c51108ae03ec40f43318662070a306d0ad1f0d175e2fe84c90a3a1ba420e867a810f021c76c45758dde4eda255c43b087e2452235d29f2795103e27384aa87eb0cac7e142fb85f648721a9cde9110e37d212bc0c90bad006e12b89630886006a175c353069e207212bc01b086e4be43af82eb04ae10f443442eb8c1e47b417542579f2e4be400d8979081e15d4261875f25ee10dc1a791ed05d611ac1fa87c504ad0fd671883f51c7111ae00f8015028a222c23588410cea24aa2bac97925f2006c207875f06a20d3c2ba844708d64bdc71883871c6515d600d843d1229103e2c48581099217c4306891e85d7163c2c086210a361d1a00dc6d5081e4be44bc800d06a60d3c00d85750ebe0bac49b80b708a2434a175c51d16120bac7d9457591761b542078979095a18b44b1883d11a227342ab87eb0f0e1f847b38681114e1cfc1a7885d10fe14845a48e9f0aea219242ec353069e218c42e83130a1a2c440cf48a7914e215c46b88ff864a4c5241ec6d5081e0d4c1a7883d0a46) (ReplayFast.packedGroup 6 0x3b3c1e38bc99d922ece06f87dd8c863ada1e5cfbd1d550f1e5e483c7079638742d987dc878f2f241e38dc3079f38748518eab0b660f3c61b43c797922fb470e85b317660f1c3eec7dd21063b4c622c42d1d552ece70e8eb708462eca5f6cbc91c3a2fb472b80731d56302660485b3078e30de3ee842d1da52fb671d8ec302be2f2403c811902fe01e47618bed1cde30dc73e807703f6176c1da8999224e0ea475b4c379c3a177403a912718233aac604c4231d6d2fb603c92a917da01dc2ee912701c12fb61da913697932f2475583b522b2445c7698eb70c76448c7674bc98842035c75b4421884208d47694bb39faa3aaa2c7c0d31b860eac2c74b5187820f4c5a4c67d1d552c467678b09845e2c0631b8ed287b317ac58080df07b12c061de8eb715f239f40fe8e6f24c6190c7674af9845e2bde31f8ed295a703647084ac3801a38ea537c0051f8d29b618e93ba943f16c42d786bc8bbf07040df84e70bbd122628184890ab613324f2c3a32139052600480050291273618a86f3251e1ac2436c3250de64c5443688ea92f348747d686c890bf29dc5378a6d0a2a1bcc30a885f0d6125d61849004803f0ac400f49438416451202ec05d12851b2e25786ca86b70c141ad419b8a26066a355c3970d5525be105941889530e7425443d787ae11da4b5c6ed2671258e0b5913a837b14ec0de495f877a42fa11cc6f10471093e186824e92b71a84968495580aa457a4a6c6a113c9251e2f39324928708049294675863219d249dc20522cd24de02f91129267017c76e492b8a863fbc41e880e8493092432c491b8a162c72458c8b10aa52446123812920751e9e37c87a6918f4b143bf48b3a70a216c8f988b2913f231c484485b860e0c2442d45f192121bdc4af86ed0dc625c429f91ed233a227c229891b0b16160c22985f10a3a1b8c0098fc500161adc1b680190b220fbc35092231116122c4884921856208f49af491f864e1bbc9e149198a7e1b7a48bc45f22ed245619782ac922300742ca92e890f314347ae485990f22164456890d888624c2481c449126123e6947878891e325ac43788cd0a3223ac1928f97112511ae192846a91d71bcc9ee48e988a22272472c4c30ae1235e1849303260122ce182830711651b3629686cc91a71be494448d189721d1a463c6f312d51abe28586ae916f074408c811b055222da0d7c525035d23062208443123122fe46088d30c2a22fa460c6170c3224ca45dc96b11ca19744a148a792ca185c463414583a2004c00e81d5028a4c340a448a5904220943b2878726660b6c19e489f866e1b7244ec51b2329225e9f38db11cf207ec734488b8b2200642ad91b6910f221c4458e49073e390a445c38d07263912443cda91b4e0e1c6d5487f861e4d32439c18f0d420c747c7486d8efa135c826486b8e063eca434c5cd1fcd218e18282bd0675215e3558dde90a332840dc484f848246f2422c241058e09f2421c69d0a221c3a41fc3fd09c611c241ec213224920ee08e84b5044520de19a80c9037d06d608c81b4903f12d42a9481d8a521d1a407c6870d06165a364c4b524e9107e34f841f08421c3c41586c88fef0c2c8d083408f3f1bbc0c542538dde1e7a00fc30904a6007a3e2c6f906361b023d3c53f0a3a1b7408b86de8f3f0c9c938479b8a3e477a04cc4530ae1003604c804100191e661d191328f1b07142efc2e50359045e2ef8fb30bfe045a06ac5ad09fe1e3406a479780de3f1a3afc05122391d2620b81e51cc91d1e28385528d97115c29484848d6f146c228856e8d4f04a409983548d3314bc3a485508d2b01147ba83710d1f16f4362400d801a3daa340c00d1dbd19d600693b48cdb00349c94657801a4a5a31cc00d270518a60068bc88c43003495e4611801a43122fec00d2531032e00680ca8baf003487245cd801a195a2e3c00d255916fe0069212834700340d14117801a045a2cbc00d0b2d008600680208b4b0e7c6e842a18b9601542d0820500520a8485a85a501060ad487891568b4b168483542a18b96168410282a08b273f3c00291108b1f01548af841c8b1300b4071910c8b0305b424883b309a115e602390f88a9342c48a9454582da43a22a0c511103d140601f836a89ff00a4029808289f71e1c255c2b1268111e61bf84a288ef019c84f442780ae0e5c3cd441d80aa40ca207c3ad15f910161ae8d1486ef036420c435b857e25020cdc0f90335087e0eb821e86ab0034055938e86a300340578fea85d7267457282bf15e1050e9cf814285a700248274293801a3bc494c4171830a0a4c0bf414397da2fd425889c48037186450f4015857a0d0a006c00d0036258c4e68015112e14bc0a187850f560bac2a94143921a005400d8963112e273447f88d0801b005444b801b12c620f400d89630a5e12b400689cd121a0d441aa8543094604642ac8f630fbe050c34c85a5086e21ac2aa4143801a150c00d8963139a1a8c1ad88a5261215542df84aa801b050c34c841d080a0ddc33c82d302e224344ba83270036258c377800d06a20d544a38507044604642078f7e883b10141bb867905a624344ba83270036258c3778015113e0034435855304461f7c3f581190f0e21cc153801f24f623e2202c90d12ea006c4b186ef002a227c8dd88310f560fe6221855686ef0b4c0a1890d12ea006c4b186ef123e))) (q (q (ReplayFast.packedGroup 6 0x17439387f90406018c1c2804b24b63b5c2ce915680bb018c1c2805d083a39ba065c0e500921034204881320150176000818d009500061018063070a012c74682a11cde073c0b480cb1c22452c76b859d00ba395c00680dd1c3a0e1475b842300023aac0b183b31d8505a62e58063070a012c39387f9216e452c76b40cb80aa0e1489f40258096012468480250416082474689371cdd009662a80e91d56172403183850096012468481691d86009474689371cde032c72b8159215e408c27f40cb83a2012c02480e51f82032c36a416980c60f1433e40258096058c92e8e6f0b8245449238e111d9e0094a0140e980c60ec457c8eb6815b00347084063809601248988ed70b3a071c03180ad01d2370c89b8e6f005244a47e887f5234e3b3c31b8ed302d20a5c7558075217905a61d6839907563b0c75592251d6d03a62f080e91d8602b403181c7009644c476b8169009644c476b9129005e2b4a0b4cfd10fea1f9c1e540e9815a11dc02540ad809644c476b80630b3a39f489b8e6f01d201741508e571b8605a405640e9809603a489b8e6f1cfa018c0e391311dae09ac6e1839900523aac89485810ea6395c7b9908c84d739f402580e9226e39bc02491a71d9e018c0e38177015a395c846875b1fa2076456940ad80920dbc2c180e500ca02b401040e99d8609ac1d68395074e370c7558eb72452257c5808ece80c7012c7468063031a39ba031c0631d1902b6024870d015a402a031c0631b8603a473e826b07320f2a135c1c715f903a60318dc30052071c02591311dae167402a80e9029e05e476183ad20aa455a074c0631b86071c074840f1d8503a613580631b86012c0248d091a1a1c341b7857b01d20e641d58eab1d6e12341c040e9809601248d38ecf0e1a018c6e180550b96071c6848d0d13321f741e3840d080e10240748e11091207647558753053a039472b426b809601240088fdf0e1a043c1359266878f01247ef870d021e09ac20684090359018e025908700c630420e3c04b079a3a340c68e6f041207f46e182c51cf906362e08c6280970f1c764804b1d1a06340e383cd840e17820e3c1c71d5606343998e570b42012c74683c71d9238ec1e68ed712861ff46e18e7d045e3b4c234c0df0cf90f360c681c71d56012c7468469078e3b2471d901d1b8644dc1cc85e30eaa39ba0c6c1c71d5606340258e8d08d20f1c7648e3b070a0f341e28dc31d6e009c105815d0bc61c9c3fc90b70c8a3b5c76d88150b36418476747338e6616861e38ec90b421782399c1c71d56012c7468469078e3b2471d8943204a370a0e3c4690766071c2f0d1371cdd071e23483b300963a341e38ec91c7600cc10381c71b86407476b85e11cae1ff40a98e7d0ee617a49f245e1a7a6037c2f08af71d6d071e0c6804b1d1a0f1c76487331cfa071c150473388d20ecc7de418d878e013e2e28ec880970f1c76485c50ff611a40258e7d045e3b4c02783b3078a2d22027c04b1cfa11a40c68dc3045e3b4c1e38ec90412013c708908927f9063601f83cd02f6443a027c04b1cfa11a40278ed7203a370c0c6880d227a07261168e1c831b0f1c7648e3b031a0eac39a8eb71fa2319a027c04b1cfa11a41e38ec91c7648543a98733009e2fb40c6c38507323aac7d790951eae422c72b404f9c7648547e887f5078e43b4764404b878e3b2471d81c9009639bc0fe8c5b009e370c0c68ed7242a1d5c393841c831b06340228e110392012c73783c71d9207f462d804f1b86015489f880d878e3b243918fd103b2319c7678eb70c8a418476d418d8392012c73783c71d9207f462d804f1b8601540c68e1112aa44fa0c6c04b1cde0f1c76481fd18b6168471d818d1dae203490a418d878e3b2423485bd06e20dbc20683b31d6e3aac2c78c5e809f38ec0198469007e0f3480e80d302f6409404a80d911463b5c70e8e57009e384490a80970319316e0258e6f08d20f1c76481c717db370c01f8bec838f0f1c76481fd00aa0e641d58eab1d6e071c0228e1118b6319e23481d924663b3a0e3d24b1d9e071c10c8c5d81ba38420e3c3c71d9207f471d8033038e316e829875280974fd40254bed870a05ec04a80df00d23adc1c88eaa8097012c23483c71d922fb41018dc3079a034c0bd80951823037c70e806918212fb602585c123b63b3c8a88e11201a3b5c1e38ec91c762fb45d98dc297db167402a802d226a17ba234c4690ff745347374469878e3b242e28ec317da370c1d68e3b0b42082423487fb1cf911a61e38ec917da370c10484691d56316c7468e3b1d86057c1d68faf02fe08bc4cc8ed3076218fc75b45c58b96171262dc3c71d923b0c5f68dc3075a38ec105914d1cde0a8487985c59cfa171462ac22f1da511a671d8ec317da370c0af83c71d920eb401385c908d23a3410590f3102a39bc2cd909b1d9d11a61e38ec90b9238ec7618bed1b86057c1d680271a123154737804b201a3b5c2ce8469102a43dc1018e571cfa01c449b4c5582be49725f6cec317da39bc62d8eab078e3b242e48c550b4238ec62e8e8d18ce1e743fc85ef03fa39f41178ed30c7e18dc75b92291d9d319e1e38ec90b9200fc8578e5722020f24632c0d31d6e317e2118e1c98bb081c8794c5b9d862fb473783c71d9231541db8afd03fa31667de8e7c98ab0f1c76483a7186f037c75b4beda4c6) (ReplayFast.packedGroup 6 0x172c0008e9d006e00c401a807f1dae0a6c76183c1009501fe0128ec90b6e191476d86b51f3901e60128ec9006a18fc75b83bd08d23aaa018c0311d9e01e40428dc280f301e473e80251d923424686820b04123a3403f8e6e810b00c47678035010a3b4c0128ec900022d441ec4079804a01e47644085804a3b241178e7d00f3080c0fe8dc324c639ba018c0350002009476480791cfa080c6e183d907820f4c0184079804a2c247644035806a370c03c8d0d1a120094764820b1d1a080c73e82091cde2c4403fc5bb03be09a412f822a80f302140008e9d006a370c01580251d921fe4393807f1c22029c75b82ab00f1029e62e807f80023a7401a8dc300561fe4393807f1d5644f470e82830bd2457473e407f80023a7401a8dc3004a3b2492f93e900fe3b0a042c0011d3a0094764859f052e17bc75580251d92172c62c407f8b92015c3f987f9202a1c9c917914108ea053c268406d8d6a417a02ec05500a639f47d78e56809f0094027403580ba00d4755405d80ba3162031cbb31d9d017602e8e6f00c6498c7674063804a2f2202ec0251d9207f403187f500b9018e01a8eab00023a7401b80251d9207f47d8924d07e2018c3f98f7300fe3b3c17a806d1d6e4024569406d83ce257c1418e1d00b601b203fc0251d92000474e80371f62403c61b4063804a3b2402ec0011d3a167c8ab403581be3192012c0251b8617e41ea83c30063012c75b402580023a7401283a3073e00d47614025804a39f40008e9d00ba018c0188e3b00fe44bc737407f80aa16b40fd85488063018c02e80311d1a009473e86551cde42440008e9d1dae41f43ca87290839018e02e80311d1a009473e805500023a74015806303f639bc32a86651c7609bc0af8ed7206a4342031c0631da5019e06b8e1c80c7009473e80011d3a00ac815405d804a39f40008e9d0056017473781fb00ce018a03cc0cf1c39019e76180251cfa017473791191d6e07ec0008e9d21c23b3c2fc85a5077e1e2c9278eaa80bb3b0c2da85f71d5616d488c8eb720361ba201ad1191d6d00c60128e7d00aa000474e802b1a0e342c0ff80311cde017401a875b0eba3ec4393879d244e020c761814f02ba055c71d8e5701ca41447e48eab1dae17542d4853106c242041f3850f08c6183202ec0311cde000474e8385071a17d47554035804a39f40ff805500023a74015911f006239bc0008e9d006a3aac02e8e5720a201cc7618fcf20fa3adc76b866504ee38ec1af92a907ee384202ec0251cfa07fc02a828703d100d60128e7d03fe458a018c0251cfa07fc02a80011d3a00ac01a805d0e461c847d88fd12252019c75b8ed70b62000474e912b07e23dcc012806d010a3b3c0188c5c80db39f488d8ed280cf000474e912b07e2009473e802b0b4a3b3c84b8063a0563b4a02ec0251cfa01540008e9d006a07fc2d14035804a39f40ff80011d3a00ac1c2838d07463aac76185db20a2395c7bc8157050e1dcc76b402580ce018c02e8dc300023a740128e3b006a08b470e805100f21c8c7d8806c80f3445403f406380ba370c0128e3b02ba054474690771cad01760008e9d004a38ec01a90ff1cde0364708822d1c3a025c63e8eb707ee08bc769805d014e0864767923b0786311202ec72f0f1e18ec82b8ecf070a48ea012c067004a17740008e9d00f2370c02e83d107763b0c75581dd00ae41dc746806313ca3f9476b405d80ba4464761405d80f2370c0008e9d004a11d47ab8eab071a17749208ecf03a2077483b8e8d0af2017403181631cde38748b280ac80f3009423a83d707aa41747618f2d03b90096012806700f2370c1ea82c480f3000474e90771cae01b43c887cf22324f547618ed70746056423284be80db000474e911927aa3b0c83e8ed680cf072475b822f084a3b4a012c0250bf1017602e83ca804b00946e18e8d070a019c75583bf07763b0c2bc80631cde000474e8fa71dae370c0b18eb70f321c8c3928fb10f9e169476790611db615342604067845a017470e4063840a01b202ec42d18a900960e880670076009479680e507aa0f0c01080c31d6e317c75540258bba4b8c884802507aa0f0c75b805d1d55009687f8e6f07ae3b0c0008e9d07960dcc1c484a715f62e1c0eb8b4a8003009476480011b86034c1e740258002370c03183c91d6e0094025ceab0846034c70e40258002370c85183b700c63b22000c04b00023b24012806d8af239ba012c0011d9200948418eaa804b0004764802503f639f41168c091c3901761168c5e804b012c0008ec920ea3b0c1cb8049004a3adc3f487d91c223b3c2d382190519009621184211c3900060258063070a000473e80e91d561724012925b1dae01741e28ec300da39bc104925d0fce058c0ac87f31d1a395c80a8071053248e47ed406d804a450a02ec06d1d6d00960008e7d01d23aac02e80251d6d01b60008e7d01d23aac012c4231c3a01b4012405d80c60e1402583c5081a102c7618e111d9e0174737820922ca053c0ac80cb1cad0176204840d00c60f141b280011cfa01e40258049004a318c00880710306204c087400180c60e1402585cb0406000402e87230e423f4480a8169031a0f141d8840d08163b0c7558e111d9e42bc0ec8e5712c639ba0c6c06302d20d94000804b031a318c737418d9d6e05a403c858f0c863b3c20880e082d3)) (q (ReplayFast.packedGroup 6 0x6241a6834b08a614e41fb8901122614541e943f7879e062429f856b120a147c1fb831710c1102e1e786e3013110261e780990a721b8c4b6830b079e062437e853f080e0fdc1a6834b124e145430a91a487ef1a741a6834b0a221ed440c83f6880f146c7df43f7a3aa24ba1ecc0ef03090f5e157818487a70cb48c191b887a3146428a8866868b18541a243cf8992213426184ad068e0d341e787b912a614d41e487cb0ea24f2c1e8894507ae25cc1e988610a2603e423843d38a6a0f243e5875127960d1c1a6819711a6196c1e9846e87af14d41e487cb0ea20f5608e932a87a7143c48091f110c10f4626183cf12a612b429a83c90f961d449e5894503120d341a58843121d0f3e26185390f8612b41e48952879b0ccc13343cba3021f4a1e4c34d0692047424243c79fee0f1c37a86ef18a50f1e7fb8c030dce30121e1cefd1c0a07fc77c43bd877a3c741c68f32877b0e941cc8f088777411417543b7848211b21d8c34b069a1c3a1c0c4b9236a150441184df0f5623421b0cc7d1b790d7e32587ff23c10ad61af82b505722e021afc9b70562271a1aac51d0d890d4612f90dd01390cc6080825e85e7147416c8fb30d7a0b9418d85bd0d26456a16cc40b26a50b16183833c8557182c3718ee885430c1c48f41498292440214ec0d90537084404e429785de3e42149d1f105ea3ba2005c00b12550036005800c851b002c434426b80161a9a134c00b101d045e005811684cf002c3d3425f80160d42104c00b06a9079e005829283bb002c34041d5801619d20e9c00b0cd9074600593b8839f002c31441c9801618820e3c00b12990636005861082b7002c4a34157801617f20a2c00b0b99044e005895a81d3002c2df40e380161f6a065c00b0b2d00860058020810b46a44744083834e06a417284e7038501e619d8f65200101be182891e80cf147c8f1401d9b9a007477b81fb1c05007610481fd1bad006618d867280270c64933400b921200744258083010a007407180cb00ce23c49c28893064a0d043be8f63001614e40ab400b81d21a8c0e8800b03a6004c00c8539037206ec05c8337047618e436882cf00f222da033c11302b6044c192814510de063c2978325088601bc0ab8f630efa0d047ac830300ce23ea0abc32503a2075480093cb037223ec4ab8119066e3342089c899111e0c2c2858157022505762218ffc8107021400e80e30196020c0ae833710e6216442d818d05860d0c3c287ab038e21e442941c7888624c4437418d907220d4221850d212505a68008f651eb105760658847111e056e29c83250b22162c2c181d10b2a075419b88ad11960b0c183894110a2254408c811b19a223ca041c0cb0b16160c37c85f3010622ba042c84901c500760718849010a038c00e80cb0b22160c0e881d3039e056c44789650a720c9418583410efa1e0c7b18803037602e419b823b115a188c453862d1cf6473c735415b810a032c0ab88b306821dfc3c28f670f56056c0ae8f5d0a0e25220aec44300dd056e44c823910f5055e19288990a56110c79d887a828b143418481138682043e3c287ab1eb902160718849021e038c00e80cb0b16160c0e881cf10b217cc04280df112d043e2c885830b2a47cc8f886730c4a29b2042c58b0b0607440e785f3112e39d404988c0803b1a8c065801d0b2a021437c851d23da467468884c508be222a042c5910b06165447891f70cde188c45d8085117e3b32042c5830016114405988e90ba64914042836e81d3147c29f800b003a15bc06e881281c725c448480e3060e2332071c7451211032e2f8889e815b0bcc27b86de814f0af49414085801600742648112810707440e78e711d9607f473f407f90ba4b8477182031dd901e6484889303a20754192886d11fe23ac08c877d09ae40ec7b1884b1126400447b406f8dea24a2033c6a306663e3a031c50b232646d202ec6150a2a0c9c3fb4057866e2462029c2d90679013e3828ed08097056c0ab8dbc808313bc1804037a12a4f1201ac5210d8900c619391ea8057130c825402581c601643834001804a3b240008e9d00560e946e1839d186d00ae0008e9d004a3b242cf8031006e370c01580411d6e013c74680350e461c9c7d88fd110121fe49269413201219141f88ecf1c223b6c31386a90d6a3b5c89490b71cde15dc330824d04cd00d60128001006e00d402083e307ba3adc74e8dc3005600c476482ab1c3a01bc02980551cfa17a40254053804a00d4000803700820f741f18dc3009e3a3474e8ec912de395c248802b00623adc1558e1d010644fc0a7815d1c220514561404f804a00d4000803700820f7474e8dc3005600c402e9135004a00040278e9d00624354764404180023a7401880251d92167c0208eab0b923e8c01b8dc300823aac02b803100023a7401580530106053c0128ec924be172401a83df0b3e341c68591c9249a143c2f787f307ce4054917847508ae14c43e98719090e046408e811f099e156c53a833115d5014e0128ec900823aac2e480011d3a00c491a4041804a3b242e28067006a0ee476180251d9200c40008e9d006e370c015829b1dae167c83580371b8600c40128ec900023a74028905b1c7644f48a08e11029e058c0ac80411d1a419c72b404b80a63eec2488e56806f00947648063186e498c73780791da608bc73e80251d92) (ReplayFast.packedGroup 6 0x11c486c88fd0f6e25dc3e0867f26ed10c62108101020e03bc1a3834d06961a7421884710f6e1ef43df87c10f521c7c232809f08ee222421a887c88cb0424080810701de0264232889111c604bc32e88f51242241a232c101020e0d243658119112a13fc2ef4431813224fc44684ff025e43644778465129e19fc17c442181320d341a48431127e252c44689270a521084041890502321bd446184851f521daa218c0990862259c496889108ee02641a3834d23ba238c32e88c908de407c8e54431891a226c49a843108ef02bc054847688630d241a581a9034e020c27382e50232071405c843b08611236294834d069210848ee84cd0f86121408c80831106220437a848c899b0d1c1a687b91ece11bc32e88db11b222d437a876a8843027c05780a9084211de0c6883688430d1c1a5888310fa222437a842085570a8c1d784cd080611dc29a82ab03120d1c46a88c31dc20ff40778cdd081d100e2838509124d0aae1d782a3099a11dc29a85410f461edc3ef82ab126a10ec2a842ab868e0d341a58f9f1dc2027c0778471124e100c15585528a8314d40c4834d06961ed42a085448a930ff466e4545868e0d2466e8ce519e6321c8a183b319a64d4c10c8cfc8a830d1c1a480af19ba339467983b306d5133623b8535031202641a3834d0696259c49f892d1dc20ff428780ef08e21edc66e87b488ef14d40c48099068e0d341a5869d08ee3dfc8ee8505013e1ed43d184cd097e232421a892c899b0d1c1a588b9086a240225fc69d099911de29a8189097e0f2e04c893f0796238a151c3af0132148c0598f7f035a3e7c2e980b505ce0b94080841d054622444b38531127e238c0c483ca854703bc151896d11061bd423b441d835a0b9427f81bf0f1a04b420e818c89ff031427f412f825e04f427fc0c1004111de1a6888d0a822202151c52901de11d41a38349031212fc4a5840f19ba33946798477076615140bc82a311f912fe0c4869d0a1612fc266c6f508d111de1a6834908ed12fe48283cb11b11236288846287971a741a3834d0696144432e83ca89131bdc485440f868e0d341a58507081d0ebe1d7884c827b031409e4469869a0d2c0c490ea85f314a41a6834926ee0be438c82dd23e90b561a6834b0aa611a43ef82d705aa1ed21d7c3af128911a61a6834b11620b7416f90ea88cb252c373894e886b186c201441d89e60d421d7c3af07910ff618e85250d2a06bc024925b06e216e453643af875e107423a83fc883b141c299869f069a0d2c37590ea87fb02641a3834919de338420e8cd887631bbc19f43af875e21c41d8896d12e60ff444a441d876613321fec3fd200e18b49358679069a0d241a5853109061f1c38d90d708690ff6288869d08ea02641a6834b0dc6118c26783fd19de14a487543fd8132238c18c809906920d2c836926721b2046449680b9087a10c21e4c09912c10ec61a3834d0a4a0c741d885290a0e11a43dc87e1088615421d8c09912d22244006d06d1f3e3b8400690d8875f02641a6834b03120ebc29a811d07921f2c38c875103720b7c3e98507120d0be61a6834907610bce1fe82f908e10b6616c90290d79026648582f3125e146c228841d12e614fc2b5841d12e614fc179892f08a2146c04c891d23da15bc4b686e30d3a0c2c24488710a321194262894512a612fc2468894897f12b41a4834b21b241b405c8119088210c2232c489095a1192244c41d12e614fc179892f08a2146c2b786e323da25b4256834d0ba6499c077831911ce15044a2441d8132107448e447782464a2c3a68484883b110429b834906961072231c347069a46d432e902087630ec48a4444d8d8e0a14231440fa21611c2179c47705e61bb4192840e85e710f41a2896d05e625cc205c31d07a10d161a3834b08990bce04c83450816248c179843723d9102e22382f2875f14d41e4874d27950d1623b887112da145c30a848885e725cc23b853908ee21c428b81b107e20d141928189069a0d2c17983af0816159c67587b5097d0ebe379896c85e721c423b81b107e20d14256818901320d1c37c840b075e47b41798cdc875f145c1a3834d06920d2c38787d10f6a1e843d4873d07f6488432083af1179102e43884770612145c1928189069a0d2c689840a8983185437985150fed103e1a4834b087a14dc20791b8882329bc1b54345868a10443768973233a25b2248c309057e42e48c64411868a24bc24888750822467443b449192da467429c8490897f0c248a7449189221a7c4b944918a2e0c241928189069a0d2c20543d1866e099a1a2c0990de60d141e8869d06161bcc246c32503120d341a5853908171de4205448983120d341a5853923490d161a3834b110a222442a84470689026604c84779f2e2252015c4c3005615c4236c51d0df91196232887088d3471c0d5444d8616145430a86f3089911964a2884d068e0d3428980f90b9e4c02231c5730cfe0002226c77b23a910863b5861b10421ea420143d38f7211c21e7c60b14d902661e983cf233a25cc04c890a881b1e1c47f409981321b8c8d788330f0e23fc467409981321034226892e81330f3c04c86e308211076207896a882314ec1a4834b087a46bc207c62f0f6510361e7857088171e141a044098a3e15aa1fbc5150c2a1fda1e9c3cf12da10241e9844d0a3640f21e9c40b0d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x183a128c6ef04a117d62fe8db28a6f0c942fa441f8a6e107a339c307114919be1928850851712bc145466d8de640420e3c31d038d1996285830b1161198618d80e90d81196615f83050675195630a935c82a70c247ad815320dd192e284850713a11916910918d1645190618392de8c7f14ac2668b428c771f8439f938a8c7321945f1410d863204340d342158dd62fa20f1d31516d9011e1f682148087078c0238043035d10ce0b788968407080c253436190823812103c52b086505ae37889f0809b05bc0b5804d0b1d08060f9820683ff3a1c73b820103fe0d82314c4e720c517ee2a192da87870f841ed85b32035082e2bf85fa840f1a34154420388b61a420fcc3c3041637741018ef282c339940b0820703f23bd20b0cefb03fa3bba0a5c14b1b4a36d40b08dbc8c473a1c6de81ff1ced080675d82011ced064e0c98fca8c43142c28489d88c23143425b89248c1b0eb41d08de08c03096438f87ea8bfb1bdc3788c028bef1bac602427d84fa4cb480545e58bca17641f045f5864e0c8c54e45f18a42074a2f7d1b51f563d722f1c7e10e7e4d0c55f45e182ae002a2efc50714b1175628685071485173e25284a1026a42f22e6cba318864d0c53445cb807e01240bf45c9809204522e2c5b306e10ad62e282b5175d171615a89bd057e2dd22e0cbd1057227c22dfcb81180619745f743b1864e1f7c3f593290f0e0ec22dac4e9220d135626a8ec48b63090415645a5864e1e7a105c20b078512a690484a911be3bfa1dec2b9057e2dda1c0c0fb07010d4e1de83528b47116c32c45a1826e0a9a255c3050955163e09a858e897327cc25c8c428b3f04d4251806902fd167628385091841166e28385091569165e26392ce8b2b19745474591888a3fea2c7c12b0041162e1bc83da8b1319744ef4583a6f23aba2c0c1f3122915e63a28c4a8aef10744f345759ec60c1415f92908a9b07c47c94549a6f20eba092c73f00c1000e092873700050a8628682a0842708ec109862489f71fac18284fa8a8b18643244541861e067a26ec03f0309101e2648406899b142c2aa8fab0ed5082e1058dd8897f1f3497285b525d91236288935c89130c9c1918bca88ef1a947f143cb8a72100a041c3250795009604180248007020c001446f81061c52234c0830e0d1196041870a88c703e49ef443582b23962218d1470e1a3df2210cf670d3a4d7435684dd049d107616182bf15c1103e1888fb888070ae495043cb86462a521e4d07f24390ee63c48f8105890ebe2678ec486cf0b3c15443498a160d221a6c4430c5e15d21a5c4431e750d1e39f8f67068d0d263b58fab25090d1e04183170a323e0c0cf91d50b1104fe454928682630d9c90740838792020c0988347010604fc1e4408392160f242958082868f0d2435d83ae8107020c1848347079214340c3834d069643ac16f90048693225448583b907920d1c041850d0692424a1d7c3af12e50ee6041830912150ebe1e48347010614341a6834b243201821a4c44307910d1e24483c88227116c12240ad8d461b7c05682e50226140c3008fb281331bcc3fb40838132020c4b04345918e062a041c08310e10be62ec812f85aa17ca041c12f010625b417c813f025e3e7c7708131128a12dc48e837906610be618e9267068e0d241fe8e90822f1b4408b42d58b6216bc5364083825e020c09842798c2e2732041c90b025e020c17c8973128a242c37a850b0d3a0d341a5813f125e1aec877889511ce062429791fe810704bc041813f92a612bc4a2413b8ba602cc29180b502021072041c13b025e251404184ad055609e4373852d0a161a741a6834b0f6a04fa155c1090486477412f8135011205fa13cc189112904fe40c91b511cd04ee0978131909a12e44a2412f82760f24097890b0dce09e2097c96d025e04ec1e48871027e242c8f886ef01de14b434f8099068e0d341a4834b055604c4284854f0fbe1f843da87a507f6182c536925b1a9234f46a283b909a90aae37780ef0a5a10ec098c131124d04fe7708870825f242c09d83c90dde14b4363869f10e204bc04c834d069604fc1558ee11296141c87586ff1a1d0aae377852d0d3e03bc084813111ba0aac20191f112950aae23482d5111a0ac40a088ee82630d1c1a68130827f0d1c1a689591dc203bc49e81318a0e1c443a340838262482c90682ef05ca04fc04181ab015e13a407684fe827f041c08084fe82770f240978871027625b44b9890b128a003444a852f0a0e0d1c37b846923e2152209dc95312e60f2409d82ab121504ee1e488950d521a741a3906d027e04ec86c825f09fe2514295834501de0124086840f11ce18ac32e8d52868b142c0d3890b06321bd423188e685f311241a242ab8a5e142c25f412f825e21c2151c1290266097a097c3af05460aac1e58ee124360404201842108622234006812f129e23bc34f89050cfe1bbc17c44319dc23e7c077809f068e0d341a484710f6e1ef43e087a926ee10c43ea888888633b840808f9f013e486c1a3800d025e10c433f87d511d910c61a387d512711086770810101de486c04c8347069a0d2449f889108e2003409787b712d223d43e085330cfe120a201c099080624fc287892c87970264210850509ae13749bd8f7f0796259a210c099068e0d341a4842101de041c08084311136259c4a584ff025e) (q (ReplayFast.packedGroup 6 0x1b6c18081b70cf202e424384e30802027c0d7824b053e08ea168caa90a12054c2248a470a5e2fdc25a811d0aa21a643f082d10e7e4bfc5f743bd8bfa030216fc5f70181069e1ba8ba4831714a440f40c18316069c16f800d018214240a983bd0a5212d42a987df0fd63d8c3c393cb24fe29d21dec50916c62b1419cc30705f710ec84942df82a6081e2a59379099e1c1476241a7834e03040a98a610a1214a425a85530fd61e1c93f8a10834f03040a981a70d921f8439f930124422d6a0e4c44905f604fa0d3c3f316c5034632d83cf1a7d03060c58153040e0b7c20784b5077a0c642a383390a964364977843b018207240d380d1099e3aba207cb3f081e29141f9c6af24410b7e0a983f326ea2aa4284818910760b7c284852907ce43ac22b8bee88bb14bc1a442eb9f722db216bc54b0a91081e0c5815305ae0bac207800d0a1214a425a85530fbe1f043d7906d0232436405c82070c5a4a6c33c8f87087618fc5f8440f967e00345fc852b06910bae16b83f3081e2aa45c085090a5212d42a987e30e761f843d287690ec22d0c30c821d1a7e027c0d780ef05d611f2207c3f30c4e14a42a584430e522d1430c804e87e7054c5fb43bd8a1214a425a840e85f718648c442d7877a054c17d419b830e115c97f819b01f20b5a1dec5090a5212d42a987e10e7e1ccc5c042fb948a2df49ba843b05f5071610881f683171d74238845d0a12054c1f9818b189614a425a85530fbe1f8c3f58f630e761e1c9e583bd066a12d406481bf038a0464273926d01de18ec0b243bd9512190454e418b8ee60ef428487790a5212d445885530a6e1f8c39d8837023210ec985818a8ef312245e5833f0efa1e147b187ab24ee2b2412b8527250d1dce183830516590fce3ae847108ba14240a983f3189614a425a85530fbe3d8c9e58ad103ab032412b813d106e139c279813906a207521f9c15308ba11c43ae8509189614a425a85530fbe1fac7b1878727962b4441b8139185e0d0c16183f28ebb11c4534847102a6312c2848529096a154c3f0873f08e248845b7463b85722f4a238c45d0a120d32170c30503ae4cdc1708258881f18ec2a943f395ce103c59042d788e20b5c1f9445d82a61d7422e921117f612d428484490a9e1f843d28b470c321f5c69f9361180d11f625a92b888bb054c2968509089211f45fb421d861a0b040eb821f043a027c170845c88fb12d423e475d8eba14a43b98a49027e2d1a3b9c75d096a14a4284844908fb153c3ef87e11ebe1ebc16ec69f07ce18bc7ca91b9085e11f416e870e8ebb054c62581530a5a291409f8b3e8eaf4e8c5d74755887619fc1454753a4361dbc7704737a2fe2a620a9c1530e6a1cda3a8c32706462f023a6c70520051cde04387368e8f2d5c1838abb177a14bc201c32508051cde39b815316ae0c1c55d84430a560c942ce8ffc8e6f054c5f347358dee2f9a31ccb3b0c72290237acfab04711a960eb821c89f7186427d4693a77a3d720a9c08702a5062e295928703161fac19182b90fd9191639f86a489f70c1c9b882db0dbd071e27d928682a7054c4c886f5066e150c0a986930dc64da436e816b0c6218cc0e386448deb054c4f986eb0d27054c37a87eb0f0e1a4a388c9ab2442260a385c4430aa91a4e4d588ff138d15661939314899b1f5c56741f7865e40c20c5cbd5099a2ce20a9c54b02a6062c37181f70a860cdc9b486dd0bea18c431981c683ef17dc0c5c69303ee1fac3c3927f031629d222ed355035d07de0c58aa883c7030c0638020831714bc943818b0a5e1f7c7b190010fd61e1c0f188ff1669078e0c5852f0fbe3d8c8008bae83171bd40a981f70fbe3d8c2ac8119065e063c2a581e30d420c740c58241204e0c042a287030d1617ec11b85b0831707dc19287eb0f0e062c98a8b2883c71fac3c387e11ece152c38290030e220c9422e81e283ef054c385852f03ee4a1a2a2c5251dd20bd433041f78fca200c2a587df03ee110c60285fb0c5a15145a141f79ebe3d8c18e86a1031e1b1c9958d6323c249a43818119017218b433c8ee925123e4c17a81f103ee44248aa4729899a103c591470b8a961c148018c050a123fc2383c359233d054e0a986458dee2d0c56f8a468bef1bdc2fb415382a61914297870b250d054e0a986458a561c1c5024153865e14bc394868b0bf64a1c3ef87e102a63d8c39f938b0ab2046411785b082a71f843f5873f0f0e054c9c58325031623fc50b41538fd61e1c3f0873f0fbe3d8c284864502a61562394c6f50fbe1f843f5873f0f0e1ca49c5832506864c541618a088e533d7c8d787288e674874523470b8a5e1f7c3858f63148e49dc51e472f860e27e2394d221168e4c045af4727864a235a392c2cf1d1e1c7e1758677858219da38aca7503ae2a12388cc530ed62dba385c7df0fc23d8c39f900124422cd2383c13f15091bd629792868de312dc03146e98fc21cfc91089aa8dcf1bc461946dfa442028c96146d58a1630ca357c52b0c0f3eb494343ef8c0e0fba356c6150c3226b2353c6150c322a1a352ca3f24422ce234ac52f027d091607482448c0f181c18046938a564a1a25ed389097a273a348c44b15590ee637983b8829305bc0a446818dea1aba018c6ed006119f637988f88cab1bcc32a42078876081a33ac4af10390d2e295834a889b11d4226460f8962) (ReplayFast.packedGroup 6 0xa940f980ca839b0c6c192833b0efa3d8c29c81b9023227b442282a70cd6045a0a2c373028a2e6a0ddc53903750516192860325ae0cec3bf873f26ae298a08bc521022e20f40a241038c064b5c0778103039a298a090c33b02421df20f3d1731cc1073661e8513033a1cf4090cf63179a4a2c6234103864a180c96b8103063604841b9833a8243040c18d83730c064b5c077810306361dfc39f87610ed21df47b183250daa06ec0dc8b9b0d5201644ae8c4714c62c5c09080bb03324d0c0eb82e10142096412e861308d208fc403865e8207180c0278333064a148496b8103262a0cec37182af1f66187430f86df051a1b7427b81e702ae08dc23b41038c06013c077832525ae1df43bf8f630e7e1b540dc8119039a27b4199852102060b1c97891210bce1a1408b86df08be3ecc0e986d307d21fc20e6c3730c064b5c027877f0efa3d8c19280ef0e7e1b540dd81b913da45cc5cd873f01de0734000848102f205d42ed81d71cce11ec62345db80b22c4c4558a0f024211ec05d81990bb636f2240c0010232398437381d709022c4a0e6c7690e7e148436f86c50cb6097453181d703991b9e741881105510dce1b98b9a8dbf187430f81448dab135c29a819d14bd1ab639580a48c934c1c98a4079857201e2301c31d24ce006c61645458c3e17c200dcb67003618648fd8c4e89833f64566401b80362b2c00684c114c50f2e8008fd9179d006e1f8804f029e006c993832516ce2f3418380798a7201e210ec325079628ea00dcb6707e215149838703043a13ec301801b14c9180e350818f063a3ba494485b70c4a180c0fb8b9a8a8b087419986490dc60fc45cd84c106360904531818f204e1512324c32507e2013c3568b670bf618b430c93150f06200c21e86488d5b2d9c19293150cc71df47b19273188d08761f8804f029e0934356866307e2013c35682bf064a087428b918d0e7a3d8c94186d4843b0fc4027821d0db70cdc37181af14c6150c9b48525063a045c36e421d8d5a0c141f8804f057e0c9419f877d1ec6087436ac53920022cca10ec325060a0afc19f877d1ec61dfc3b487610c321b2410e8a628d934aec57446ad89820fc4027824d0d5a1b1e38193070d5f053c39246ad87e2013c35686e3200606be19281af188d1ab61f8804f057e053c35685fb0d160c1412686ae86cf0464117836680870c7429291cd00851abe11782cf0552046429c866e8d5b0fc40278325060a0afc19f877f0ed21d841ad8a5f16c2186410e8b128c830f9c24345ff858e17fa027c04f1859176e05085da809f017402786c70c820f1c3568bff0d5e475440c8f5f0d922a9c38b82ff17ea45fc5d646c9809e1b1c32083c70d5a2ffc35786150a2a4762357c31516811ab6027864116aa47ea34cc107035119065fe804f0c820172329c3271ee1190632986410035194e36391f30a8f1c0c2a343218a760c2437683208c831bb427d8b6687f30c241fc401b803647ea027c04f17f918fe53982b7152d18ee04480208c1f10f48cf4373a6ca2c5a027c37316aa189c96e804e8bff09047bf81090632194c823437380ba13041b943bd90922b2a1b9cb67189e298c19b88490a4a3e7c7708f7f01de0cc456583731736027c30c8bcd0ec62c5a1b9c539018e022404f8619087a0f9c15181f100ee0dcc1de88170a1e30f21dec7a30f5a1ebc3b3842f077a4cca0dac0b9036a05fa2edc465246d15d6081810b004115262928f7f0a8f3ba48aa928889830fdc5b341cda6862c320e5c1cb039a1dda23ec51708f9121e298920687ff18641ff447d8146205a238c9c90d5a47ea133c31b04cd10e629883e708722312207c18722fa115c2724401856e26f20d6c31924da041412f81ac87f34d0c15e90b887ef145c30c80a3244245e440b405d80ba27b21f9c3130dbd017602e89c707e627cc7ec89aa87e7275c1e8831d13561c444c186190e86145c05183e7087a45d21e7cf0d1e720e8c6fc43af93e6279c22689bc85a34eb43848856853f0f8c2ed83da84971bb44f9405d80ba27c437989c680bb27c402e89c7053e27541258849131d0a7e4eb89c704963e5c4c8424b864a0fda0cdc3250981017602e89ef1396276c4fa84c1064a3e5c4ca405d80ba27247ec89ac80bb066c02e89c5137e268c3b588191ebe46bc7cb898880bb066c02e8fd91349066e0cd89cb0de627d20cdc6e50dda272209ec5150ca9030608680c10e6904e606086e7021b066c09c82d1021a0304006874717cd04e60cd80c102a6309c42486d5075d047e08f811d152504360cd82d1053e043414f819b05a2054c060800d184e30cc1258b8c821b41b409e90d90272097c08684fe877b18b4990429f82a6030461384b507f2054c060829f184d0b46060815314a6309c36487e10e7e0b445f343af83160a7e3ef8f6317ce4f2c55d419b83360a7a190c62f263d0b7e286834c842b1d4c41b419b833612d4060821502a6152c38183ae842b1bbc10a42d1a602308214fc0c11869092e3078c208337054c61380c181821bdc0cd41af8aea4f2a0cdc0c10dc606bc0cd83bd25f617da0cdc1530892291c284939f17ee14a42a887df0fc21cfc3dc819b17dd06be55482df05a20ef406086e31dd24a242db860b063a063c351850902a614bc31286030bfe11245fb84b5023a154434c87df0fc20c847b187c10f4a))) (q (q (ReplayFast.packedGroup 6 0x26442ce8223064a0ca44dc4083821a054c1a382ef13ba14bc04182e28097262c4bd9221130d00be2a5802f0bea00bc371854b06361b0c290861d0cc2012c2fb800b0c66133c75f93d90bb218f475d404ba6f2002c1fc402f809612f4017804b0a961352025c02f08d100ce10880c307d602ac04e402f805e13649bc402f8a961a5c23284d9099e33c402587030e0a0c6c26b8117005e0904197831b204e07dc0f982370bae07742788244805f03d418d84d7022e33c4120832f204e14841428013049a16c473b82d303c2402c7338e37050200cc35a802f1d7a13cc2d380551b7a4404227837680ab01540fd81db03d1012e26c854b0e0a430c2a584cf08ca051c72a8cf10636135c16684db1d7e012c11690951c3210b4751404b8a96133c0ff847b0096034c2128e1880973a1c73b82870c46012a0ffce871cee0a1c06f81ff0097012c4cb44db866e055c11492a489b3152c861800b0e0907460e8848f07c5135e2bd857d0a891306286850912fd0b469d682d10e121aac34d441f821a054c20f82ef1302129e27d89a887270e4c79444a3938247044f14481862614340ce40bf9c3e371402880bf1c2509f618d827c88f7152c267858281eb148407a447794260d2c50442038406128a234c44f08863ae2232c0871092117a0a1c54b13462724285823910461eac0a1855288bf152c2fb870305ad112e086928713a1088e294855304461fac0918787137223fc4d044218dee2aa220fc0c113a50fe637584b887e3193411c43e9811a18ea1ecc34b159d0f2e08689d2877b308425b8c0a876f14ac1b9d005035e1cba1b3c50d0a0e28021a3c10d13190bc6285850715810bbe08689c285c7141c802830716c50a9e25b82a6812f090418c810923ba0a8c04b42c186120c9426c42a78a1608e42259192851b14347f8428b858e04dc34682a90bd2129a066c50b0199096e416867f0e32096a12ec587267d096e286818708ae12bc145841f0905093e2578a58847f19fc51e4221862a288210ec5290a9e12d425789e2843310dc7fe40af949e28d4526867f08860a2a050cf7f23ba02bc05480a0842f2d6c25b8b4e841f14342ef41f5895e06ba0e0c67f22fe1f2492a41bb944a45fc50c41af8a1a25d20d0c32507f100c68da865d01fe3e62012ce6523a21d2200acbfd004a000c00a8b9d0616085c0d08b2715c606bc3c48a2d027626d442481c100622e7a0d7c8191ebe21244b58b9e804b0dcc0124197864a00b628c88ea804b00545938015151a0c9410b8003173a0c2c30b91a30a222e4200dc1ef24cd00560fa801500360af415f80c913364d2a00dc015060a085c1a1877f1ece46d4424801a802b068410b83f1002a0dcc016819715960c141a0877d1ec61dfc34e81890a7206ec17181b916ce1da43b0861708422c5c1078024805b2d9c1dc8a62802b0c1416d8325150629cc0d780150c2e327a012c2e1043e00b401286ac80b302ec02c8346842f000c2fa41f5800631320e1c1cf038507be17390cc83cf0024002814c839f073c30683ce839f0e6c1d383a91bc9056671b8e2d02b236920e6cdf91e460e546f541c3a14237da0d7c1af150506860018b5503421c142fa8ed083830b041618b7e8343000c313414581ca40ba078c52514da074c138868903ea0bc2076c3050e8903160c1827102fd029603881828143063427484e70386070417780c509fe073c0764097a63605f203cc68d0559016e1ec81a08007000c5fe404f86460c1c19d804f0efd000e0018b66809f061c04b40038c064b5c0018849009d00be29093bf0be219ac31981dc80371d1461f40038006180c00d802f2556016c324877d1ec601e4260409781ee08f40a240798a720f2a02dc14f25ae016c03c800b1376051c99382cd1c9d01e69558ab900f22eea02dd2ab029e4b5c99382cb06761df47b1805b01422a3404b8a728143053c16593270d922e6c04bc0f703ae079c717405ba5ae280c51686db043900be001814f0c064d9c96b801b0d420a14050936d0d8e0c6c12081cd0a42192498381210efe182c30e87610e06344468986c10cc207dc11582e3044e170c1068e7f25b2387c110933700b607bc7478097005e1d6c138872d08ca38f407880a4839b4db46188a510dda2c0c16188d7183d06be0eb8a7281434b5c0d78c2d1596002c290831b064a073498a833b0dc60abc05086c0839b0c9433141af95964b5c0e6832514c60cec0d7877f0bf61a2c39f930117220c9419d877d1ec6053c24884d706ce06e20e6c2bf173506be56581af1735048618d886a8227024c22780e08207148416380f584824ac4050c31b066e19ac09040038c064b5c02783bd0006180c96b804f8e8a313a001c103009e180c001800b8016187430f85e104d219a4089400b8a424efc94985f10cd618cc0054003a5ae000c531832526960cec3bf873f26ae2e6a001c5210bf61a2c31886330006090407481d30b46187c2f04003864a400c37193150efa3d8c0dd8a63064a400c37193150efa3d8c23a8539017a02ec0dc83730dc64c543bf873f050a30f49a1851311c24f3c0ce80a101ea000a0a2c7690e7e06740cc825904b6136c10c8217049d0486334811702ae3f8441e81f301d1040e30192d702064b0419281208207040c027860325ae0ccc0a2831b0482073415783b7261e19a40ab8117107a) (ReplayFast.packedGroup 6 0x82407084370286155202dcc431842009c5bd8b3d014606bc25684b317ae024c187883705fe04645d4823d22fe0a3c41582af0e7e016a0d7c5290876153c3ef82ff1ebe4e720b5c16b180a1a7c2968027035e061c38b8be5167e028c8be843b07ce1cf43a1873f0f6a1ea43f087d508c2153a0d7c71716f905ae602802702d61a7c294883705fe04640e08ba7081e2cba0b5c52905fe05ac5b8410f847e29a2057c4af0a564e6c221854f0fbe1f843f58f5f0f5e1e1c08781af05ba02ba0d7ca3f14920ac419182c4834f28a4518871705fe28ac3aa8a26832b12bc031416b84b645fa090c52b02d604843ef854f1ff62f62090cf5f0f8206040908baa83030cac31786cc82d7009c5c28af517622f845a3823d01fe0c340eb82b30c023fea0a1c7df02863d7c519933d1491050e3ef87eb1ebe1e1c4b58a15147e28c41918288811f02c4227808f01c104860d386ca821f06ec50e410983ce49947b780b6819b27d44d786f504390246317835e809714bc385403d86462a6a013c02f007a025c08485d30096033404880270a961c143138ed1253a00bc08485d30f0a1eac08782ab095a131c2ab84490d21043e17893991b964e42066c091004e2aa2048c02f007a0c640c7854b019a0cdc04884ad00961c147bf82ab0bfe139c36e91f92546136a066c03d004e00bc04880cd021e0cb409092bf23e63dfc2828143012f0b1c04b4143828623ac6244121812212b401782ab0079043e256802f007a0aac9ca40cd895a00bc01e82ab03890246017803d0122012c06692c903fd033629793a50aa61f847b3823918050246025809116850286285850716b902460668b6c809700bc8f9803d804e00f45428121007a06540e28a210096002c5a1890316ad012e01e81211442071401e8121042e065418d86a1005e090c0258241058e4bf405f80a1026e0244010404b8a1a00f459a804b021e3d72090c03d144214bc286804b064a25d2087c30907622dba025cb43007b05ac01e8027140900f6013816b06ce0654017854b03b600f4256939909f62aec00585210e06048430e86610516043c025403d83b6009c0b58367032a0c6c350802f0a9607a438181af03fa0904163832f017e211405090e7261e19a40c0803d03e634442eb403d805e090416392fd065e0a94488867921320084129803d03f229e20c0c02f06360b1c35080bf108a19a4120930f21ce028497e832f004e090c09b85a100423f5c8b4908f0402060433c80910bae123c129867b156507f60fe8a9c835f0c8c29581ae83d3076c013816b06ce065401781e91532040c27d8aba83d3009c19183b683b7009c554816b82d6076c0f48fd914d107a648681db948e05ac2868ff1180905ae0ca816b03d22964183850703fe076c00582fb14a507fe183904083d3291c0b5c90d032a1434297816b0aa64afc09f81e882d71f8439f87df1ec600bc0ca81ff27162fdc081816a83ff1f8439f922103d3002c5f3419583d206540f48a2114b607fc1608f5c83ff07a45a141fd8a5a0c9c1b941b3836610a424241fb881a1faa0f4c1e9004e0f620f4c1e90696299a0f4c34b121a300a0eec5370681076e1278a60838b2d8c2578b5a832b009c542405f84f6017c05f418d9ec605ae9458bae82bb42543c985dd07c1050e9ca9399095e3d845e2413982720d846ee413982724cec7734139840a210477640bf84824bf42ba80a1832a0712013c02f004e01f641b825709e60324046829d0319009e0178837025a049c12b84f509ce212419a920b019206442a5802702e601f418d870302423b1436085b70cd2098c13785d704560bd43f7820902262c2a03ec02f106e009c0b98849066a482c050854b0dfe3b1452d92bf069a4e52013c027063600bc41b812d04ae13d42738849066a06442a5807d030a15d410881390e2501f6013831b005e095c27a84e7106e212419a920b019206442a5816d0e0604846e28e8f0d8238f40b584cb1ce20e1449d8e9f078a3dd40704027805e21242a586ff066a482c29580a1004e3b1452d92bf272a288c193815c804f00bc424854b0dfe37140648e1f00a23a3c17f8335241615cc000825709ea14ac41b80a1036206440a784ad02da38f4013814302d639c4102891b15b211dc03e85530e421f84398873f114202fa0b5ce1f04e60994180931101c208a41be8ed5085a3ab20a1ce3d1d1e3b6413f864f0eb2453473f8e9f212a09541c68eac827309d48604117842215d2048c4c701220602082c50b0a0e278207ac32f03e216c2078c73f0a56405a025c537262900be232802f02a6012c09c816b0c4203c429480ab0fc21fac7b3878701ea050c47f89ad0caa269207ac98b13261dac4c340f18272054c1a389d3135211744f440ab8a521c2a025c02f0096020e0608ff280970c6c350802f02a611942a5810d01060cbc120845f0096063c90d8ee103ee409c9bc84cf05ae02ac0828211004207c40788e7720c2189416a85bb1d760bdc73382af03fa03d44c2404b805e107c294810d0982054c22f808308ca152c9bc84cf0aa633c43f0873f0096045c15780f4822f0904350831b045607dc9a291030b8e19ac13e40f58a5204344d5815326f2030c1a183070f0a41043d585070895030e08689c68157054c9bc810d068e0bbc4ee852f064a0b8a041c02f08ca054c9bc810d0106)) (q (ReplayFast.packedGroup 6 0x2a600f80ad13ae007c056810d0a120d3c031c01f034e007c01780ad136e02a412b85271092007c0a980ad00c621240be83ae8153007c05680a9137e06444be8529027e268a054c01f02a602b40548981094e04ba054c0a9003e02b44eb40a9803e068c05480ad0dd202aa066c01f138d018e056810d02a6065405680d1021a054c0d78063138627ac8fe89a880c70334257806308e106be4d38619094506564e980ad13a206544ec406380c61f5c4d341a7815a26420d1c0ad130502fe36884a4817b1b442e740bb885602f405d87b508de11fc328845880ab0b1c05f4029805201520c8c15305dd0606192833a814f0c94053417d83aa08520b5c4750ead04be0a983ca825b144c8e94121895a073a086c44300b903562fb8dd481a3192c02e40a981521302060c14f005d02b60a7810c8153053c06040a1878a0b6203ec0ad0db1016e14f85f307c5014e0eb85ed1cd1012e8b990f50309010e0f3817c80631c540188abe804b2b4439b8ac4803f010c5a1804b004a010c029801f257e4e04554805b015214bc1a48c028097010c029801f004e4ea402d807d0c5616fc760804b098e028429780d081432aac0508a9e809701f4021805b00a64ea400f804b01a3154c3f08f670ed6300a03ec05b0086014c0128ee11f3e03bc04f80d101522fbc03e8bdc81a30094029805b00864ea400f804b0aa61f843d287b91f3e027c77080ef17ee2fbc22b80d108e502863b588210f52208c3d5861b01aa11143eb852f1545016e021805317cd012e294852f1549010e025804300a6016c5ab8027165614bc175405b804a012c021805316ae142402d8305014202a410b904081430c140e2904080b7010c02d404b8096010e0218121004e007c02180a1025a186c029862b157e009c2a585950c4e1c147aa412d814204b206ac4450a120d642c884e107f502860218509067200947708f9f0142027c077804300a6007c0548abf00fa2aba054cee11f3e0cc404483fd098e165c1bc82f907bd01f6284844506b212dc03e87e10a9e138426f82f280fb1e943dc883e8087009c00f805300862aec1928b8d184201f43408c3280fb197461940438302009c01280430142014c770921b1f3e02a4198858f011201f41fe83250a5e0c1c0a78b8d02d6060c157866f20de1e143d581910a0e03541de859706f20f7c343812e81ab399c6de8e950aae075c1cf80d4832322c42aa83bd086e162a0b5c4ad02d501f6012805300f90606029801f1575048628483388143028418381210a120bea090c0a100a6309c029812102d716740ff4121895e3082050c01f00a62aec9cc8ac5014210ec00f852909990286029801f0b360094013843b1f3e027c54785290a9e1f843b08619043e29d2030c2bd05c1014e012802723e2014c9d2806116462d142f78b3c80c3014c01291f102d614ac93382e90ba6040405a80b3004e152c0f181130302018421b917302421bc457981d70e0a39c2029c02524ce0ba418185d3020202d48f880b300a614bc19281910142068c05c92b48323499c17483030ba6040405a91f101660c9429781910a16078c0d1c2190301064601381e30226060421b91732126141c48d8b95181e075c2f685f91cd1014e00f8a85004a47c493382e90606174c08080ef016a02cc00f81e30226060421b805306962ac2096c01f159d014e01380530472208c3d5812d0a563fea029ca91158229dc2958ffb03ae0af43f087eb0ed21e1c02982588303416431d80e0825b04b4538416b97e20d2c59e414381ca0452096c5ed07e101861a58bde8097007c54240258286007c012804b1546290c59e869517c5012e2ea8027148e01843a1873f0f521f840258a7d1542028c0e4406183020642012c1430baa04b40308a43004e2dec7ae84430fc21cfc2a09381013e0092030c1430baa291c01381a300c104b60a18bef02861754013801f025a05ac29785530fc2068e39f9343170105ae523814382862434510814303f6083c7ae4143803e05ac1b381430bc63d720c8d34316450606910848117c603fc5bc4025889e0092096c5d5151603c4096416b804e2a3a0a1c01f1409009659e8aef03ae0092096c9fd26862a8a093c1ed155d04860138b7b17060a9c591406f94a61dac510401f80de007a03ec0270a96151a037c257106e032427384f3025a049c12f83510d32008202dc0271651007e424801f066a1c5c03e8257106e032417f84f5025a049c090850d0a56009c037814300b62f0c60e8b5917d612240b5405b8a1a064402d850d004e060419381a724ea1554256843701c2027c0d183d7279d069e3ef87e11ebe1cfc8bf93b11662028c5db418196be2f1c612832302d70ac4940414396e62e5c5c78b89065619fc21d926e80df1434295820901c210dc2aa87df0fd63d7c3c381430612247c0378b9682872fcc0c08ba880df12ac0378bc68243297451b844d14ad02be9a1873f0fc2141c7ae401f815e20dc093812d02321c5c29582ff019201f42838027024205ac00f8143034e181c9a141a7804e04fc59241438cea07d43f083270646191200fc5070ea207d46158b8b177203fc00f41218a56141c01382090226038421b855502421f849e0873f064e0c8c9a18b76815f20dc093812d0e2e14ac17f80c900fa141c0138143034e02bc5228a39038e293a0a1c52b004e) (ReplayFast.packedGroup 6 0x68e0058b188343002c532419580162c6a0c6c00b141d062e0058c0082fb002c628416b80162daa0a0c00b182d04be0058b4c824b172c1b541218dc617d402b80c082232c743798af0821f057c71e41059b8a10d476241038de6299a07ec5310d9e20b441787190e36041424140f78d0e4b4a076c30921724c02068c33722b5029e0058a6280b301640dc4053802a00c6076810f0a7e00c428e91ed233a1be421b845108a612b405080fd00a6029c0688c2718260ffc61c40d180ae18b407b8abb155e034455f40f787ee30840d08b0481a3145c07b40a787ee2e32029ca6114a6292c52c8a050c320d641ba850f0312034419b8d4120921b72018c10f01da3e5c29f8307020604440298acf0de600c2029c197014e1144203936b0bf22c740298c18814f30cc0538b1c82232e840cb8a8e820728bc5338f97140a0c9430b853f060e040c228840714224dac2fc8a4b0c5619c40eb85ed1dd5040e3798a530a2a040c8d1410f9f2e03b40878a8f15a20c9c3768a75057a47ba087c10f1fb20c940888863163d04463bf873f0b99043e7ec8ba282070af4508403194ea0af4018401580160052076c0ed16da2ca451086f3269e2d6a07bc0ff02d503b6594800b000603dc22891ed01da2dba07bc0f701fb002c7cb800281ef03dc542800b000614745b7919d23da1be426480a103122d8c5108b4f16b62d5c29a835908ae4d0c66e84e481ef1a7c542818916b62d5c510850f26861cf43208b6281e7186455040f18386048407883cf073e3c4a078c3ab1e15038e0058c14817f150c05f40c38a2223aa060c0c10de61b9460240c198a61bb460140bb80162d9a057c00b159502b630b861516a502ae37686528153002c33340638c2e185459d4027801630f200fc00b17f90036626800b8016009c03180a901c61434005800d003e0504221862f069a0fd45b8401f80c6007c071850d001a02ac25a834d16f902ae07180630a5a002c055850d001a154c3f587870ab22e02055c0e30a1a00341a68b22803f02a4005801f001a030c04389b2815302a40068a8e8153018c14680e280c70304006c0a900c60b7c00640a980c6002c28681030159018e006800b0156291c19380af23d21692006c0630016007c00684b880c7002c00f8063056a03da031c00b00c614b407181870a1a0c3c2a987df0fc21cfc9a193d701fa03cc05d921d003e00344c880a90282270c2bb825081773d7c7b1869f065a358c99591e124d2072c05d40e38016007c2a580af001a1c0c39240af8016007c0714063815e1434005806301e2487207bc00d0016152c16592d4815f02ac05740e38156260a060c00d174502ae00580ab018200342a587030d5d03367af8024815702ac07140638016007c03140af801a29a2031c9f3001b002c013800d00c603dc5d0400d815e0034221800b003e018c517850d0a5615543f5878707760d0a006c063001a2a3c00580af00c62ca418384432126141c5c940af80c62e02056c00b0199018e031820f015a02bc15f800b0d2502be031800b015a043c52340ad8016007c4ef800b003e018c057898280c7002c03191f1015902ae00580aa815b212400580e3024a0e04088854b025e2fbc056832506461d3454c40ad801602b405982bf07020c442858523067e0d143c2860b0f5614ac3328555095a10dc20c84f9157e150c201866f023212943458bc4825f002c0718125070204bc15f817d0a16002c0c58c3882fb002c9de412f86962d0a092c0e3024a2b3c043814f025d04960718c03060a002c2a5852f06b6100c0928c48807b0c9401e412f8016081a088c11101c604bc0be82bf0016053c126854b0e9a0b2c3828e8e8223038c097817d031a0444530418d857e142c005897904f228820bec00b07022fba097c0e30016152c6018a5b14ce25e443f8c49064604963a68bd081c7002c00f80e3069626aa088c00b021f1434081c125243903de005802706962ca2071c00b003e27c206ac10f14c1020e8219173035100be8f885488017152c06a86f70a9617d40178bf701c6020c0058b8081c71b8c0178bf7200604bc07b842101c63fcc2978baf148e0f2480040e3825e291c371854b0bea020c07b84210a5e14840178bf70a864da419b86310c661b745f782690d0605f40818a1f0d7a2f74071844f0126074207bc12f049a1b8c0178bf7200649ac35d8ff305960ad4088937d01ee3904249906c82fb187c30e8268825f020c2a591f10be9020e371854b0bea020c2a48735148e0fdc5a14103887e1842017c54b01aa1bdc0be8b81005e1bdc2a585f502fa2e045a18475257e04bc523850d088614a4424842107ee154439a87df020606320c8c3170d3a04740c3845701f24bfc9ef873d1ec61f0424381b3036d05f6097852908ea1bdc52384430a1a2fbc95f892482d7115c21c835907a61ec207dc16b180903de07b80fb1485054e59a80a3177904fe0f385ca825f17f48f880830bfa47c43718548821b04a4863410589c610ba068c3e7090e1e8c38340c3803e030c01389b681872124054c0c30d5211d400f854b0df602a2061c84908ea018c00f80c323e227244fa896b10621eac0828c3b0ba1030e00f89f3003e26ac4e3898308860a82055d1f100c502a6126854b0c564de426785891e9d018e00f80c300c6007c01780ad015226c42848339133d)))) (q (q (ReplayFast.packedGroup 6 0x400c6134031898a00c2168c40b23da114c30c83f7066e096c51782d114b2030c287860e85a30c943d6878710c62842165cb43148e47b4160c45107ee2f9a15ec6270c5606fc0d38f4c819b03343be417b82f6024c0ba850082f705ec04985f882f7036c049817b20ca0ad615a8ea51d760a1474b427b84f60a841568eae84f73a5413d8e9283a3074475842bb9d8a3a7c1568eca856b0ad414782ad1d210ad675182871d2905be27485b506fe1dd206dc17b02de024c06d80df04e714f410e847902f904be275812e8413078c14d417581b605ec044808d012605bc0ba91b109e208641049387218e0b2210cc21904e5036e001809301b500be1d1802e856717b401742b1874a00ba156c3a1005d0aae220802e854f0e7c01742a1873a00ba14fc399005d0a761cb802e851f0e54017428d872200ba145c38d005d0a1e1c5802e850b0e240174281870e00ba13fc3ad005d09f61d5802e84f70e9c017417d898a05f213ac30d0d4909ce22890b2806b0c6c01a41f9858e07e2134c32723dd099e11192b084cb053c38f405f858e017a131c6ed0ab1097e0a7867683a7088c0e940a98152000a07bc54301ed096e133800284b3088c9df4131800a04c2027c2b9009d00ee28f8f7d0076204a0e8c39b005d06a60d481c71f16070e09e806503a212340e141ff8a3607fa12bc4bb005d00667d980190d7909561f7850280eb17a403a853d1f7509463768b1e81ff2bbc50580ff15b9052e0c2814b00b9025601784a1104e0b42008c4fd09f2126c24b82ac801300240088094842b1d14568420784a203c607883e3005d080655486ed15a1073601785f901e106de6218bef157e0c8452c41b3888e00ba0a3c02f028e20a444341a39ffe068c1b641af86ea00ba0cdc4b117dd057e0af81af0802271a0afc15f133901ee03d802e82bb0f840e6802e82930f7410a802e81c70b4401740c386b200ba02cc325005a1df43bf8f6300b1020616d83f280b314e41928059252901f61158f92805f00bc60d814917b900be103807d17ba00bc60c8b4f0186302c28a8aaf064a23aa03ec0c318162abc07186f91832066c5ee402f969e038c28e80c30a7e05745258293238615b4040807d091600bc100415d81860fdc60540c381c611445ee91ed155e2d3c60c8325018630320a4cfd9169d051e0d981471c8a0eac7234147874a0e7c72541419f8e003c0088916825f13cc2b64001800205240a39077053201c47d7815d047e073409781b71fb2050211fc53d043a00da0a4c29902de0b320a3c0010a8603dc7f44001902208fc83b814707c2052414c857300022ed460d423fa0ee051c1f08149053201c498b82911fde14fc0714147853205bc0a382399f2e00e20a4d07705320e140a481cc846f04540bf41fd8246396a0b4c53b0dda05a20d4c30b062a06a20e6c1cd047208dc11f8dec834f07f458e411f834e047c5dc42538afe4fba0d0c7a50341088e28e800283fb2c3c32e8ae4839f315c8d741bf837e4f8c58341bf8c2e185456a41a1960e11f4509413b8d42088a064c36926a61a3a037c06f14cd023e38e9300807302ec0438849003e00e428c867d11d6073c17f81c88073007c01c88491fb2068201cc00310920f1c19a80c9037e07f401c813b0ba6004c047876e84a317cc14f85f8849f1bcc61942458de627c211fc239072237f211ece650c124d8c6e94239839a08dc1d3838f1bdd08de1d583a90725088e35180c1080907360e68f23075a0e5c792421f8782419210ec4e921f908668d388e8842f1bf435b415f82be2bc2107cabb17ce294c3938c208377190c31b8eb4836b06d473685a91cc506d62d685ab1d3506ce6d38dab073a36b20d7c2c305762eba0d3c11f02362ada0afc2c305722baa0acc0fb0001055619281a682a305640aa815102be39520aacdbd02aa36ba005ca4700162fda0d3c30b256d068e2de8354833b0c949d8819d013e03bc0da80e0806b44dc997803481b717e438280db0bea3b2a01ad1a706d63ddc01a419589d6432a0c6c0530b7d062e27590a882fb16d48f1416ba3ee004c02e40fd8d3e202a054c51d0f89021e001800c80cb000c2fa403f8cfe03f201cc015000602a41038039078e1c041078013042e00fc0dd81af1fb205f201fc5190c5e06cc0ca816b03160b0c13c40398072000c38083c71da900e641b8257093a13cc273880100061c041e380a9040e3e74043806522f6025401f8039083611542208afe810f20dc12b849d00061c041e380a9040e45ec1a9914d010e37ec21b8455002608bc03f81a3031a20140d34087810e134a10bc62f0341085622084a88153212438b80a8841f0744313845508823d0a054cf9700061c041e382ff01b615cc05485f91ea503ee3ab80fb17f5081e7cb80e2840b15c4236856a840346748f6845309a107fe228856883fb000c313870103a23b4202fc24100be46aa052d2e3014a1e4a0fdc2f90a9907e602a90e683ef3da465441f59436185c52a41f38d4e29fc30b8abc83db07dc0f3865683d30c2c8d1400b8a6a047423140038016000a0edc00b0c7d0176005805c83ab002c21340db8016036a0e8c00b16a9073e00593488393002c96c41c780164aaa0e2c00b2581070e0058c1e8383002c55341bb80162ffa0dbc00b17b506ce00589ee835f002c5b441a980162d020d3c00b15ad) (q (ReplayFast.packedGroup 6 0x189c06f82c90bf204240df82b51eae45ac6e4889681970174021805b0006001c06f8239233a056c09f85f90ae6025e0658096827f0b2418d813f0345032e0d281a7019609fc1588f008197032c6f641a7851e0a7c1438de2834b06940d38dfd050a37920d3c1d505163c4a0d2cf031e5200bc6f74097812e3cc46f982b11e0d056e8b5837b02fe0bd40d882c8829b380c7a4829d1e5d01567e3879700a9001e11c817b000e0dac0e6405b8086000c02e84530126016c2bd814d025e0f6a0a6c05b0af6000c22980930b6604bc0ae405b8472000c2298093000e0dc402d4007800e00140f3817f0aea0b220a0c57b025f3eec8558054803300641bd412b9c0e3cd41458f20821304246ff8de7055a380a084c1091e2a09fc78c4109856200bc7a4406b8e1a01aa079c0f314f9039696381dc814b08e408781f3028a4e8419283410efa1dfc7b1873f26b206e2035c06b1be237fc1428de680d701ac78a829d1e0901ae017828b1e55012e0808f7c8087017402580430126037c2fc806b0a02021e10f80e880d7024c2fc808900d501c67e382b480d73f1c28082b48087012c001805d047201ac26480430bf201c403e40198b0e15ec17a801880e3000c02e806b099217e409d804b1eae01c42ad85670ac23f1c1bd80050b0e15ec2c282f503c200640a08dc7037e33ea038c00300ba01ac264804b14de0174001804b00d613240388f570bf2000c7e3879721920dec00780e10af602dc0f0816b0526371c12e8121034e3b62038c05d009601ac00184c9027615742b18fc70f2e0dec00780e10b0e161405b818f0281010e1b5870d008501ae02e8183009608e40a580e5029a01c4039806b0006147c0b58083010e17e4218815d1b8e03747cf86270c5606fc0d382bd03523c7a043c0030a3e114c1ed806d87fa40f2035c003030608e40a580e5029a01cc03581e702120384229836b0bf201f2025c00300ba14f4262806d00ce114c06f80dd01ae060c0a581350256012c0038211041213e409783ed006e056c11d82e522da0452025c12b026a13142fc804b004202940438fbd1b8e2c7c5788fd915b1021e26285f9010d041e1058499093e0252052c4c5029604d40958021020e03bc2fc804b233a03dc0528dc70222076a033c003098a14f41028067043a062c351833703ea060c0a581d1025606942fc92ed0b6603841ed8235093e3fba0fac003098a062c06980d90126023414d858f04e501b602e8003098a05ac121806d01a6036406f83e903160a6a036c2430006131429e8183029604d4085857503c608440fa845301ba4e9c2fc829b09f204bc1f6803702b608ec14b83371eda099c03682771b8e07e45068a21038e47f450a41f98bf2490c0e0415b846602f42e7815b0c6907d600184c50296060c077853d040a15c411f833723da1b8c25f81db837e28442338b1c83a3060c0a580f101ca17220e4d16b0291071e5208a0b0c320072016cb57186600b452941c582060fdc5b641c3827a2db20d8c27104b105be0878ecc828b288430c81f4821f018c6014105859e17e46ed40bb9b7e02ec6de406983863a7a032c1c500d2000c28d816f00ba06c411181050aca17e40328369228e14042bd80e105060572082c5712006037c06081051d3e3b146e28145021d0716034800304460d5c032856501be400c06081c39d8a00bc6e2406580d2000c2b886e30bf20192034c0030446158c2b09003038a070c0608eb9038e0a840348fcd1d95071e75c82a71b89070e1ab80c10385071600185632006158428d822301823a7c75c8fed0a023b2c13e8dc483873a7c75c82811d5905be00184c5026e0b1c0b7818280cb0aec2b2827b00c907067068e0b055a383a074c0e903823a5c1408ea483830a841468e908363147c00141a9855a0a1479740e99d423a4c1438eb080c30a243bf87610ed20182065cddf055a37ba05dc2ad1b6d02be7008e05051e37d2053c0a7005e0a7413f8e211f9a3892053ce2305620a2c7148fcd1c4d01f603e8db71b7e0a1c6dc4097812e0a3c1428f1a812f3d2c1438f16810f0ad402484dc80fb01f474b828b1d4901f614f82b11d21019674b81d11d75017e2fc82b305563cf202ad26501c100e629f91b0804f453486992490ed9007e15581af1d410056001800d06360f3400a935113e5005611c832f04b6005426b831b0d42090400f82630efa3d8c7af80272656358c93491e1023202e433c862d0b0201f441e80cb09fa03a412440278612085200fc239065e096c5688309271a1dfc39f9301065e096c6214015a6a22dba006c31b0d42146c2288241058e017c02a81f92622453420a84170d6a0652001c087002a0034001809705fe029c00f40038006007c16881c3104a1e1c01c80bb060e07240c080ae801b003401380390381009e00680270072076a013c00d010e009c28882d100ca021c001803903e6071c0f4400d803e0b440018065001a06c400181c503510b4e953930085a3007c1688039014f000c05342d180260052053c0bb001a029c0cb80ae84430c5c11042cb9e1a462c787404f8df214fc35b840b1092013c5028a8507ee2aea027c40b05960c9429f840b0df21adc28e856d009e28845ab8517066e096c0188b2909220172027c6f90a7e1adc28e856d08164e841688a53066e096c5c6803100ba0afc027846b177a) (ReplayFast.packedGroup 6 0x2bc417a801d021e03cc8ce8c05004200f2008c00f0022006493280d9019e000c2b8832f0bf2011c907813700560104368817c808f17e41da85b3008a0f0c83d92af016d006600180110bf2024c0708235018e010490780190b8901062fd802a8033000c0088571001e17e404980e1018e089c05c835d065e1b8c11c8053241e01242e58171023200648ce8c0500422aa401ec1bd0e9e20c48dc4021865a2aa200cc31f00820062008d16f0005003e001851f001e00447cf8019800645bc81e40118032000c28f80dd019e0a8c204817f0a7e0cc487181fb2079003e00c80030a3e003c229806d01e1003e001851f031e10c407880e301ba035c7de916d05ce0b9417482ed047642f4864800f0a7a004430240198006034c06c80df011a02248b6804b03160084174809c800f010c000800300ba1324262804701be03742b385610bf2013400c800701063e7c8b68f7d0c4e0b9c0bc803d207608bc090812b027206fa00cc05d0086011c0268003099217e42b0856701be1314028801900f90146315862700ad013600184c90ac2159c21893532052028402b4047800601742648043000201340038051008e0da49a985bd21be015a023c05d009a000c26280470992072400184c90bf1014600184c5000e014c0b9816d0266011c26485f900a205240a38f57279203fc2bd81df1b8d0146023800309920da48a393530b7a038402880030ac613148f686c504a60b9c172822d0549014600184c906d216f49a98056809b01740008043008e000c264804d00a2158c2fc814908620da48a393530b7a038402a8057800613140c6805302dd015600184c523da1b14129822d03dd014602e8001008601340238003099201442fc814880a3000c26284c908620da48a3935300a616f4070822d046a015c12981ef0d7e063408781211ea90136001804d0a3e13242628f5700a205e40d5918f03dd014600184c9098a3d5c8c782a8809b000c26484c500aa011e00184c5099214042fc808680870004001805d04820b1c02180df0126011c2628501007a17e407440478112037c06c80d3000608740c5829b07d215d4086404380ba0004163800302d6010c0c1814b023204dc099804d00a2204400185710dc608bc2ba810b01de057467b85dd008e074c052806b0b8a483a028c051000501361638003030604dc026805188a64e9c8b585f901c501361638003030604cc0a58575021604a409b8571065e078c1088fe1103608ea021c05d00020b1c00184c9098a4e9c12085f900fa00f61978f57214a40ea003c16d05463df2000c05d00860004003803d009a000c26282c90636014402d8158809b000c262817309920abc11c80530636016c29b804d00d2298202dc3d10005014600185730b1a4a8c37c86251f690136001851d063603249d082af0472013c29b804d15a202ac54c404d8ae64e840268a5314b228f406a80c303f9013619d877d1ec64a2c59a9283177900f6003805d00860004157804d00a218540878239007a299c9418b6c80a330cc02e80010086001c045804d800613140b984c9009a01445fb8af1175e048c31385f905663972028c2af27420c94028833b0efa1dfc7b1873f00b649840a9928b00d32d8c9418c2680b70c9402d928b18524a0c5b2405b966e4a0c5df405194ce29641928511020607a2026c2af047200dc5028239159e08e45428a9906460ee201bc2391551001e02180070005008e864918f0dc1000600180430002001e0b582c88003010c001805d000e14f401184530126478c27684ef009a000416483371fde00dc1ed907302b900de1bc838302fe045c13040018006114c8f1851d009a00dc31388e50a0a13bc371821d01260abc11c862d0dae02fc0008229046a0b2449980e1013e014460182210d6220844018b430c8e17ac00e81c706c62bb2028c62700a200742f5805b26ba07a43398323064a29ea02dd3a1007a0cf498e878280a34e8442f8325067a07a43bf81a115b5013600184530055008e003800300ba008c28e91e301ba037c8ce853d00860b242fc824306360324028805b04b219ac138826f012a05fc772804d09f2082202dc2f50406041c04b405180460174003800300860b2428e831b0192478c06b80dd01be42540288dc90bf2037406f81c1112e490c5084051a12a0174164831b019217e409a8fc50b860bd412c810904de02ec0e08433014e1d7c02887230e423f447b981d903d6397a011c0070086017401180370c4e000c29e8205043a05ec2fc81cd02b603dc386859f1f8900de00185710dc6478c28282af0472043c0f9814527420d0c3be877f1ec61cfc06d819c8047000c06b80dd01be001c02185f9059204ec29e805d00b6159437e8f6d004608bc057803680473db42fc862700ba01a427c84fd08b60a6c057822902ae0984499859902fe225c2c78497037e008c0a68dc1102a3a9a057c4fd09f21b8424a8499024a0ad2034c0bd052e08ec17482fd0422095202dc5f90592189c29e919709d200dc02d8897037e0444768405b8bf209b48a6859f00fa01a485e8120806f14f484a80370ee9001e021800300ba016c00380df0196189c09f914d082204ec16485f9034606fc6308897045e08940d281211d8a02bc14e8eac834b157c37e8f6d0dc20984148817e834717e40adc14d1b820a7c753413f800e))) (q (q (ReplayFast.packedGroup 6 0x145a1800f1806185c000801317021acc5f7400b800a2f9c0028b43001e300c30b84750002000c5f786b31702005c7c28a470102002a00bc00517de115c0078c030a2a2d0c30b869d0a6a062404f8016801f001429a81890006003c52391f11f3e102c5f3801d013e301434f8bef08ae143c00bd2010f46205a007cb4300020c4c0078bef25fe1cf43a08f630f760f540968c050cb602a2007cb430626000408e819b17de09949894007809e000a002c00127961d2c7b1873f0efa00140038309260211ac9c682b90dda0994621800f1789001e00280010006001c510840b16de2d6c07e91f116ad001e002832500024f2c7b1877d0cb20c1c47f826308d60ae4161800714d228bc51e800f8666096a003c00308160942002c32500024f2c7b1877d0e963d9c08e814f00060014003800d060e23fc436846b0dc6040c06085c10f3649f425686791ff23102006c1c316ad001e19280010cb2001c51080131651001e47f886d0206004c5d0400580024f2c7b1877d061211ac9c682c30221000611c800d0032080400b8019001e08e40018005000e003455f84c90002146c22891e3095a2b445548a85158a281434f83270c5e46e413480310a6606bc22b82ab030e144c41582af007e3e6c3878a990c160f9412080350825005e0068239159e08e40028003000e1324006800f0032030400086fd140a11440ca82170a36478c53a85f9004e005c832807500fd006600180010a361144003853f0ade1b8c8f6800f0472001400684c923c6281419b8023002e007c5634017824e0aac00f81f70c2e2a02007c003000a001c0008451001d00360018005000e0004228800d001f02d42e980b3009605dc0f180e0801b000c0008451001e00348f68017000600042288007000a1324008c2ab0566004200bd3a10e8a2c7a006c00f27420c940018005000e1324155800d0dc606240008451002e0acc508938d19d61df40e580591639005e0018005000e1324155800108a200462fc8eb0801f000c002800709920aac00686e30002114400791ed15e230141598090801f000c002855d0dfa000c00280070992000428d845123c60cdc011801f17ed00360018005000e132400682ab000600042288eb8801b00140018007099217e400680010a3611442b7853f0dda2c7c15582b31d6100365788003000211440038195004e001426485f90a3615bc29f91e3001e0aac02f800d0c5e3d5c00f8bfa801f000c0028007099200042288195004e17e411782ab001b05840ba823c800f271c0018001001a0c944d58007130605ac8f883bb136e27c42c4866c800f26ac0068003000211440cb89f1001e1bb4003400f935600340cb89f1060e003c001800108a24e343be8f5f24d2001a007c00f001a0c940008003135627c44ce8245032e185c4c1816b0ba626dc0778060801f000c0008451001e001c00091f1274200349c691d70ef9003e00186790dc603441254007a3da27ca002c003000a001c000400d84722642002c0030002114428d856b000a271c00280030a7e27cc9a88982800b000c000800502d6000c22891b1004218a400880b1019e00e42b88017001e1b8c293851b23c608e481e800d09ae09641b780c5023200ac1928018805704642b980fb1d9e00ac841849d006638ac7a884251e7d00ce31b86431e8900ae371815d078617ac07d8573180a18bc0e7835f08463cda010c0110006114400b8f7501e216bc1034019a7420392008c011002f000c228818b0a360364049808d0109003e0078011800611440708227236213dc27a851b23c608e401980c7046215d40bf81ed063640f2007c2390006027c01b93a108a200e42b886e30022003c0778017033228845038269055e0adc0c1826b13f5005e00184510ae21b8c8d88527007208e439e873f1ebe1dfc00b818304d614dc19e82b723362a7200bc2af058e14dc19e400f800611442b886e30072146c8f1823902fe061413582af001d00469d089f714d629e44b5826910560abc39f818501de0662007c537019a0cf2002c0030002146c22891e3000a024c098800f0ba602cc08081e30225003e002800308a2062c28d903d001e00441b2861f21a5003e04980030a3611448f18131236213dc27a85710226227435c800e8023000c28d8451000a024c8f18131019e00440c1817f05924dcc00b815d1022436c7dd85e51f25005e838907b20363e4a008c26b0592050c0c2400f844e08c40f18301032603ac0bf400788a215c401c91f10df900162fc8003000a03640468218800b000c28d845123c605747de916b0f2e060c01082c88003000c02e80010086001c0078011002e114c06f80d70032014c002801d00563ef4010402b81c63ffc0ad4021a31e43248b58f92800b0cbc0028fc701c6172c024814b0532008400e815a804316e49188212803b2d0c30c8be6803304dc0bf8019000a01240718fbd1f8a42f43468f92803304dc0bf832f0e1a038c7de811526e6091c03c8fc4802f0044007801901b203c402280b7002e007409b8236803b0064007801101b203c402280b70136057493280cf065e436c408823a8033004400c80e1012605ec044850100ce01c200cc011001e000c05c80d3045a08d4078815d003205fc2e5870d06e201040a04019802203c40f2815d000615c4371800f0472046409b8053025e) (ReplayFast.packedGroup 5 0x114c00591b10c4e005c0068c0300c6007a006c0df0006114c3138239003e07cc192800c803f3af46e0827f005e0a747638e990b263a9a00ec51104f1002e00880030a7a00748d8800a803b0044001853d24061022005c00b003a002c00f82390002005c00c820e803f08e4000800300361be400b86191442007400c82d3157e0c845af401980020b0c00c400b8006006c37c80110a7a00040a78239040a114c06f801f26a6462c17a807d00163f1200fcdc11d7a058c12b81b68037005c00880030a7a1dc40ff801b0a0a147400082390c4e007c6018ed1004b4e840f98145271a1dfc39f93010047067c5ae80a31845007e001801f0ae1008611c8abf015a0c9404c401f8c4e000400184531d8a095c0568ed0803700448df8002802f000c29e80110dc61dc48d885710ada147400b86f3148e0b045a1401798060714127401581f20552008c003098614f400085f9000e01ec159801f00221b8c35b80170566000403d82af04be4e9c5f78be7002a030c06f8de4802b2fbc9d38be7003a06cc00a40118006130c2fc8001000e01ec159801b00210026000814f00060364004803a8023000c2618011000d007e00184c30bf2001c159800100f6008400d801e8043000400382c30006130c2fc82b300f61b8c00bc003098600040a78dbf1d12037c00b401f85563ac200dc00301be159c7024017859a0b3c03291c4800f2bc40008017000e006c5758169163d006e11c8a74800f2b6400b80190472001c00f82790a22006c55f401f802e08e4567801b860e006400081810a721df47b1900115d5005e0028b1500322b6400b801b04d22c7a00dc01915b208e453a8325002e0b143bf8f670006400c37c868b0bf62c74117819710da1dac508811900362c1200cc0050002053c11c82af15e2057c1328a7515b22c541978241002e23fc3be9171163e1a2c95985fa802f1b8c3769003163d00369d083410efe3d9c037800d26e200b200ac0c30595003e28f81ac80174cc40398150800b08e400180050016003c0278200801f08e4002800f140a002c23a800304722aa40008a8509f62aec2288307029e29d4161927f0efa3d7c00a8a8f26d60b3c38a8ee70df2085200ac2391552000c18d801507a20092007c00b047200145548a85000647c42058abb23fa2b42005c239000a2a145548acf0de6002c55d8515027a13ec5028a7510421d9411c8a850c2e2aa4379800100060b0c0f4867305b6027c13a8f85151d002e11c8005150a2b3c30b8aa90de62afc11c8aa9150a0c1c00086b30a222a3c35880131046023c5024005800214d4002800f1806002c5238519033606445f7400b8016)) (q (ReplayFast.packedGroup 4 0x3c28f926d002600040c78007001600140a7823909a200645b180ef095a0c1c0c0877f0f021d8439d816502ce046c08c8307049a00540f8884f01ea01dc136827128160a541df83b3036a0834114821b266606ec0148e78802b053c166811f087a3a12008c011002a005c001800d0a3e063c00580050002053c20e808315c200745cc86a11f3e3b8418e8c2f059e0364073822b0f99005e00a80010006003428f800b000a053c15f8083059e39840eb8b14802b002c0028b628023002c0028c38801b002c0028239158a0024192800d00020014005801901da30e2006c00500162982004c00500162fda003c00b000a00040068bf7000e2d8c61c82c300f60c1c12b873914c200246de400d8006114c0058005000208e45fb8b15158a2d8c61c82c3064a0c1c0768a61081214fc2bc400b8006005c00d800b001a141428d851f0aca189c00880030a3e146c28280011d66005460182210d62208c38e843d0c710056001851f0a36141400082392742005455f801f0d62208c38e92ff087a27fa00fc43d1579005628f93a10a361414192938d0fee1dfc39f8015087a3eda00ad2ff00450046000823903e605140878025002a0082006c0030a7a00442b580dd001a3e1422980df0002053c003807b04be0acc082400d800614f4008856b01be) (ReplayFast.packedGroup 0 0x90016001411c8ac5000600340088f8501b2033c06e809f0632))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25745 : (runProg 6 (evenMask 217) (s25745,get4 s25745 0) p25745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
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
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h60 h72 h80 h87 h88 h96 h103 h106 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s25745 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3827,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z998,(R Z5066 u106 106),Z998,Z998⟩,⟨Z1948,(R Z5746 u96 96),Z1948,Z1948⟩,⟨(R u113 Z2713 113),Z6868,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z164 u8 8),Z4203,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1358,(R Z5216 u86 86),Z1358,Z1358⟩,⟨Z2209,Z6032,Z2209,Z2209⟩,⟨(R Z3023 u60 60),(R (R Z7434 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z486,(R Z4519 u96 96),Z486,Z486⟩,⟨(R u93 Z1499 93),(R (R Z5383 u84 84) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3314 u96 96) u120 120),Z7734,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z615,Z4915,Z615,Z615⟩,⟨Z1815,(R (R (R Z5605 u60 60) u96 96) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2509 113),Z6644,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1119 u24 24),(R (R (R Z5099 u60 60) u86 86) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z1983 39),(R (R (R Z5799 u60 60) u106 106) u124 124),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2781 u120 120),Z7128,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z264,(R (R Z4253 u84 84) u86 86),Z264,Z264⟩,⟨Z1406,(R Z5259 u96 96),Z1406,Z1406⟩,⟨Z2236,Z6138,Z2236,Z2236⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7453 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z525,Z4584,Z525,Z525⟩,⟨Z1553,(R Z5417 u84 84),Z1553,Z1553⟩,⟨(R u109 Z2363 109),Z6424,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3351,Z7762,Z3351,Z3351⟩⟩,⟨⟨Z696,(R Z4954 u86 86),Z696,Z696⟩,⟨Z1832,(R (R Z5650 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u49 Z2526 49),Z6708,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4088,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1281 93),(R Z5139 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R (R Z5850 u60 60) u106 106) u124 124),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u56 Z2851 56),Z7241,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4336 u86 86),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1427,(R Z5296 u106 106),Z1427,Z1427⟩,⟨(R Z2267 u60 60),Z6232,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3207,(R (R Z7471 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z557,(R Z4656 u106 106),Z557,Z557⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z5459 u86 86) u96 96),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u109 Z2412 109),Z6535,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3454,Z7807,Z3454,Z3454⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5005 u96 96) u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1853,Z5679,Z1853,Z1853⟩,⟨(R u113 Z2558 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4147 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1336,(R (R Z5180 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2138,(R (R Z5970 u16 16) u80 80),Z2138,Z2138⟩,⟨(R Z2968 u60 60),(R (R Z7400 u16 16) u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4449,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u29 Z1477 29),(R Z5346 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2303 45),(R (R Z6313 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3263,Z7496,Z3263,Z3263⟩⟩,⟨⟨Z581,(R (R Z4699 u60 60) u124 124),Z581,Z581⟩,⟨Z1735,(R Z5494 u86 86),Z1735,Z1735⟩,⟨Z2472,Z6584,Z2472,Z2472⟩,Z3528⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5040 u106 106),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1869,(R Z5716 u96 96),Z1869,Z1869⟩,⟨(R u113 Z2613 113),Z6840,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3843,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,(R (R Z5073 u84 84) u86 86),Z1005,Z1005⟩,⟨Z1961,(R Z5754 u106 106),Z1961,Z1961⟩,⟨Z2731,Z6916,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z172 72),Z4219,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1369,(R Z5221 u86 86),Z1369,Z1369⟩,⟨Z2217,(R (R Z6044 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3043,(R (R Z7438 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨Z497,(R (R (R Z4542 u60 60) u96 96) u124 124),Z497,Z497⟩,⟨(R u29 Z1503 29),(R Z5389 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3318,Z7740,Z3318,Z3318⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4926 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1820,(R Z5618 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2513 113),Z6660,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z5118,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u39 Z1990 39),Z5805,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R Z2785 u86 86),Z7152,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4280 u84 84),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1410,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1410,Z1410⟩,⟨Z2240,Z6154,Z2240,Z2240⟩,⟨Z3158,(R (R Z7457 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z541,(R Z4596 u106 106),Z541,Z541⟩,⟨(R u29 Z1565 29),(R (R (R Z5440 u60 60) u86 86) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),Z6440,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3359,Z7776,Z3359,Z3359⟩⟩,⟨⟨(R Z719 u80 80),(R Z4960 u86 86),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1836,(R (R Z5656 u96 96) u106 106),Z1836,Z1836⟩,⟨(R u49 Z2530 49),Z6755,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4104,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1293 93),(R Z5147 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2044 56),(R (R Z5860 u60 60) u124 124),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R Z2864 u24 24) 56),Z7257,(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),(R Z4351 u86 86),(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z5302,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2286,Z6256,Z2286,Z2286⟩,⟨Z3232,(R (R Z7477 u16 16) u80 80),Z3232,Z3232⟩⟩,⟨⟨Z562,(R Z4666 u106 106),Z562,Z562⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5466 u86 86) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2433 u103 103),Z6541,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3460,Z7818,Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5010 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1857,Z5693,Z1857,Z1857⟩,⟨(R u49 Z2578 49),Z6795,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4156,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1344,(R (R Z5191 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2152,Z5990,Z2152,Z2152⟩,⟨Z2979,(R (R Z7405 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4460 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1486 93),(R Z5358 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3268,Z7552,Z3268,Z3268⟩⟩,⟨⟨Z593,Z4707,Z593,Z593⟩,⟨(R Z1759 u106 106),(R Z5501 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2482,Z6596,Z2482,Z2482⟩,Z3564⟩,⟨⟨(R Z957 u23 23),Z5045,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u109 Z1905 109),(R Z5724 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),Z6847,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R (R (R Z5085 u60 60) u84 84) u124 124),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1969,(R Z5773 u106 106),Z1969,Z1969⟩,⟨Z2743,(R (R Z6944 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z182,Z4235,Z182,Z182⟩,⟨Z1388,Z5245,Z1388,Z1388⟩,⟨Z2224,Z6080,Z2224,Z2224⟩,⟨(R Z3047 u124 124),(R (R Z7444 u16 16) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4548 u96 96),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u29 Z1507 29),(R (R Z5401 u84 84) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),(R (R Z6346 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3325,Z7747,Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4934 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1824,(R Z5633 u106 106),Z1824,Z1824⟩,⟨(R u113 Z2517 113),Z6672,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u87 Z1182 87) 88),Z5126,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u39 Z1999 39),Z5810,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u87 Z2828 87),(R (R Z7192 u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u72 Z286 72),(R (R (R Z4304 u60 60) u84 84) u124 124),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1414,Z5275,Z1414,Z1414⟩,⟨Z2246,Z6196,Z2246,Z2246⟩,⟨Z3182,(R (R Z7462 u16 16) u80 80),Z3182,Z3182⟩⟩,⟨⟨Z545,(R (R Z4612 u60 60) u124 124),Z545,Z545⟩,⟨(R u93 Z1591 93),(R (R Z5447 u86 86) u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6504,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3382,Z7785,Z3382,Z3382⟩⟩,⟨⟨Z724,Z4982,Z724,Z724⟩,⟨Z1845,(R Z5662 u96 96),Z1845,Z1845⟩,⟨(R u113 Z2550 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4116,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1321,Z5160,Z1321,Z1321⟩,⟨(R u72 Z2071 72),Z5868,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u49 Z2907 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z383 72),(R (R (R Z4360 u60 60) u86 86) u124 124),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1468 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6294 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3242,(R (R Z7482 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z567,Z4674,Z567,Z567⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5472 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2457 u16 16),Z6556,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3467,Z7838,Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5022 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1861,(R (R Z5705 u60 60) u124 124),Z1861,Z1861⟩,⟨(R u49 Z2589 49),Z6807,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4179 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1349,(R (R Z5201 u84 84) u106 106),Z1349,Z1349⟩,⟨Z2158,Z6000,Z2158,Z2158⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z7410 u16 16) u80 80),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z460,Z4492,Z460,Z460⟩,⟨(R u93 Z1490 93),(R (R (R (R Z5370 u60 60) u84 84) u96 96) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u56 Z3278 56),Z7582,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z600,(R (R Z4726 u60 60) u124 124),Z600,Z600⟩,⟨(R Z1763 u106 106),(R Z5587 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2486 u80 80),Z6612,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3581⟩,⟨⟨(R u87 Z979 87),(R (R Z5054 u60 60) u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1924,(R (R Z5736 u96 96) u106 106),Z1924,Z1924⟩,⟨(R (R Z2675 u120 120) u124 124),Z6851,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R Z5090 u86 86),Z1114,Z1114⟩,⟨Z1974,(R (R Z5786 u60 60) u124 124),Z1974,Z1974⟩,⟨(R u56 Z2750 56),(R (R Z7075 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z221 65),Z4246,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1394,(R (R Z5255 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2231,Z6100,Z2231,Z2231⟩,⟨Z3051,(R (R Z7448 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z512,Z4570,Z512,Z512⟩,⟨(R u93 Z1532 93),(R Z5410 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2339 45),Z6408,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3333,Z7754,Z3333,Z3333⟩⟩,⟨⟨(R Z692 u16 16),(R Z4942 u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1828,Z5641,Z1828,Z1828⟩,⟨Z2522,Z6692,Z2522,Z2522⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4054,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1193 87),Z5132,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u39 Z2031 39),(R (R (R Z5840 u60 60) u106 106) u124 124),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u56 Z2842 56),(R (R Z7197 u16 16) u80 80),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z300,(R (R Z4327 u86 86) u96 96),Z300,Z300⟩,⟨Z1419,Z5280,Z1419,Z1419⟩,⟨Z2255,Z6212,Z2255,Z2255⟩,⟨Z3199,(R (R Z7467 u16 16) u80 80),Z3199,Z3199⟩⟩,⟨⟨Z550,Z4619,Z550,Z550⟩,⟨(R u93 Z1595 93),(R Z5453 u86 86),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6520,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3433,Z7797,Z3433,Z3433⟩⟩,⟨⟨(R Z747 u16 16),(R Z4991 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1849,Z5674,Z1849,Z1849⟩,⟨(R u113 Z2554 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4126 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1328,(R (R (R Z5175 u60 60) u106 106) u124 124),Z1328,Z1328⟩,⟨Z2107,Z5926,Z2107,Z2107⟩,⟨Z2942,(R (R Z7306 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z4427 u96 96),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u29 Z1473 29),(R (R (R (R Z5324 u60 60) u84 84) u86 86) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3258,(R (R Z7487 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z574,Z4687,Z574,Z574⟩,⟨Z1723,(R (R Z5488 u86 86) u106 106),Z1723,Z1723⟩,⟨(R Z2461 u16 16),Z6568,(R Z2461 u16 16),(R Z2461 u16 16)⟩,Z3498⟩,⟨⟨Z906,Z5027,Z906,Z906⟩,⟨Z1865,(R Z5711 u96 96),Z1865,Z1865⟩,⟨(R u113 Z2603 113),Z6817,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3739⟩⟩,⟨⟨⟨Z141,(R Z4190 u84 84),Z141,Z141⟩,⟨Z1354,(R Z5207 u84 84),Z1354,Z1354⟩,⟨Z2198,Z6016,Z2198,Z2198⟩,⟨Z2999,(R (R Z7417 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z472,(R (R Z4504 u60 60) u124 124),Z472,Z472⟩,⟨(R u93 Z1494 93),(R (R Z5375 u84 84) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3293,Z7622,Z3293,Z3293⟩⟩,⟨⟨Z607,Z4732,Z607,Z607⟩,⟨Z1800,(R Z5599 u96 96),Z1800,Z1800⟩,⟨(R u49 Z2505 49),Z6628,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3591⟩,⟨⟨Z991,(R Z5058 u86 86),Z991,Z991⟩,⟨Z1943,(R Z5741 u96 96),Z1943,Z1943⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6857,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,Z5068,Z999,Z999⟩,⟨Z1949,(R (R (R Z5750 u60 60) u96 96) u124 124),Z1949,Z1949⟩,⟨(R u113 Z2714 113),Z6869,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z165,(R Z4211 u96 96),Z165,Z165⟩,⟨Z1359,(R Z5217 u86 86),Z1359,Z1359⟩,⟨Z2210,Z6036,Z2210,Z2210⟩,⟨Z3037,(R (R Z7435 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z488,(R Z4520 u96 96),Z488,Z488⟩,⟨Z1500,(R Z5385 u84 84),Z1500,Z1500⟩,⟨(R u109 Z2328 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z7735,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4918 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1817 u103 103),(R Z5606 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2510 113),Z6648,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3617⟩⟩,⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨(R Z1121 u24 24),(R Z5100 u86 86),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u39 Z1984 39),(R Z5800 u106 106),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2782 u86 86) u120 120),Z7130,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨Z267,(R Z4275 u84 84),Z267,Z267⟩,⟨Z1407,(R (R Z5261 u96 96) u106 106),Z1407,Z1407⟩,⟨Z2237,Z6140,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7454 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z531,Z4587,Z531,Z531⟩,⟨(R u29 Z1554 29),(R (R Z5432 u86 86) u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2364 109),Z6428,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3352,Z7769,Z3352,Z3352⟩⟩,⟨⟨Z714,(R (R Z4955 u86 86) u96 96),Z714,Z714⟩,⟨Z1833,(R (R Z5651 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u49 Z2527 49),Z6712,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4096 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1286 93),(R (R Z5141 u96 96) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R (R Z5851 u60 60) u106 106) u124 124),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u56 Z2852 56),Z7248,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),(R (R Z4343 u86 86) u106 106),(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨Z1430,Z5298,Z1430,Z1430⟩,⟨Z2273,(R (R Z6234 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3208,(R (R Z7472 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z559,(R (R (R Z4662 u60 60) u106 106) u124 124),Z559,Z559⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R (R (R Z5461 u60 60) u86 86) u96 96) u124 124),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u109 Z2420 109),Z6536,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3455,Z7811,Z3455,Z3455⟩⟩,⟨⟨(R Z773 u80 80),(R Z5006 u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1854,(R Z5687 u106 106),Z1854,Z1854⟩,⟨Z2575,(R (R Z6791 u16 16) u80 80),Z2575,Z2575⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4148 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1337,(R (R Z5184 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2144,(R (R Z5972 u16 16) u80 80),Z2144,Z2144⟩,⟨(R Z2969 u60 60),(R (R Z7401 u16 16) u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4451,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1483 29),(R Z5347 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2306 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3264,Z7500,Z3264,Z3264⟩⟩,⟨⟨Z585,(R (R Z4700 u60 60) u124 124),Z585,Z585⟩,⟨Z1736,(R (R (R Z5496 u60 60) u86 86) u124 124),Z1736,Z1736⟩,⟨Z2473,Z6586,Z2473,Z2473⟩,Z3530⟩,⟨⟨(R Z933 u84 84),(R Z5041 u106 106),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1870,(R (R Z5718 u96 96) u106 106),Z1870,Z1870⟩,⟨(R u113 Z2614 113),Z6841,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3847,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1009,(R (R Z5077 u84 84) u96 96),Z1009,Z1009⟩,⟨Z1962,(R (R Z5758 u60 60) u124 124),Z1962,Z1962⟩,⟨Z2734,(R (R Z6936 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z174 72),Z4220,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1370,(R Z5236 u96 96),Z1370,Z1370⟩,⟨Z2218,Z6052,Z2218,Z2218⟩,⟨Z3044,(R (R Z7441 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z499,(R (R (R Z4543 u60 60) u96 96) u124 124),Z499,Z499⟩,⟨(R u29 Z1504 29),(R (R Z5397 u84 84) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),(R (R Z6343 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3319,Z7741,Z3319,Z3319⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4928,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1821,Z5619,Z1821,Z1821⟩,⟨(R u113 Z2514 113),Z6664,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u87 Z1179 87) 88),Z5121,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u39 Z1993 39),Z5806,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R Z2786 u86 86) u120 120),Z7161,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4293 u84 84),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1411,(R Z5266 u96 96),Z1411,Z1411⟩,⟨Z2241,Z6156,Z2241,Z2241⟩,⟨Z3169,(R (R Z7459 u16 16) u80 80),Z3169,Z3169⟩⟩,⟨⟨Z542,Z4600,Z542,Z542⟩,⟨(R u29 Z1566 29),(R Z5441 u86 86),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6448,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3372,Z7777,Z3372,Z3372⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R Z4963 u60 60) u86 86) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1837,(R Z5657 u96 96),Z1837,Z1837⟩,⟨(R u49 Z2531 49),Z6756,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4110 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1304,(R (R Z5154 u60 60) u124 124),Z1304,Z1304⟩,⟨(R u56 Z2047 56),(R (R Z5861 u60 60) u124 124),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R Z2865 u24 24) 56),Z7266,(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4352 u86 86),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z5304 u60 60) u124 124),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6268,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3234,(R (R Z7478 u16 16) u80 80),Z3234,Z3234⟩⟩,⟨⟨Z563,(R Z4667 u106 106),Z563,Z563⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5467 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,Z6544,Z2435,Z2435⟩,⟨Z3462,Z7821,Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5011 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1858,Z5697,Z1858,Z1858⟩,⟨(R u49 Z2579 49),Z6800,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4164 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1345,(R (R Z5193 u84 84) u86 86),Z1345,Z1345⟩,⟨Z2153,Z5992,Z2153,Z2153⟩,⟨Z2990,(R (R Z7406 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z446 65),(R Z4472 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1487 93),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),(R (R Z6319 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u56 Z3272 56),Z7554,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z594,(R (R Z4722 u60 60) u124 124),Z594,Z594⟩,⟨(R Z1760 u106 106),(R Z5502 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2483 u80 80),Z6600,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3566⟩,⟨⟨(R Z959 u23 23),Z5046,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1906 109),(R (R Z5732 u96 96) u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,Z6848,Z2628,Z2628⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z5086 u84 84),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1971,(R (R Z5776 u60 60) u124 124),Z1971,Z1971⟩,⟨(R u56 Z2747 56),(R (R Z6945 u16 16) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u72 Z185 72),(R (R Z4242 u60 60) u124 124),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1389,Z5249,Z1389,Z1389⟩,⟨Z2225,Z6084,Z2225,Z2225⟩,⟨(R Z3048 u124 124),(R (R Z7445 u16 16) u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4551 u96 96),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1508 29),(R Z5403 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),(R (R Z6347 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3326,Z7748,Z3326,Z3326⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4935,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1825,(R (R (R Z5635 u60 60) u106 106) u124 124),Z1825,Z1825⟩,⟨(R u113 Z2518 113),Z6676,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z5127 u96 96),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u39 Z2001 39),(R (R Z5814 u60 60) u124 124),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u87 Z2831 87),(R (R Z7193 u16 16) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4318 u86 86),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1415,Z5276,Z1415,Z1415⟩,⟨Z2247,Z6200,Z2247,Z2247⟩,⟨Z3183,(R (R Z7463 u16 16) u80 80),Z3183,Z3183⟩⟩,⟨⟨Z546,Z4614,Z546,Z546⟩,⟨(R u93 Z1592 93),(R Z5449 u86 86),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),Z6508,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3422,Z7786,Z3422,Z3422⟩⟩,⟨⟨Z741,Z4985,Z741,Z741⟩,⟨Z1846,Z5663,Z1846,Z1846⟩,⟨(R u113 Z2551 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4122,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1322,(R (R Z5162 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u72 Z2074 72),(R (R Z5872 u60 60) u124 124),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u113 Z2921 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4362 u86 86),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u29 Z1470 29),(R (R Z5317 u84 84) u86 86),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2293 u124 124),(R (R Z6295 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3243,(R (R Z7484 u16 16) u80 80),Z3243,Z3243⟩⟩,⟨⟨Z568,(R (R Z4683 u60 60) u124 124),Z568,Z568⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5474 u86 86) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2458 u16 16),Z6557,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3488,Z7842,Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5023,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1862,(R (R Z5706 u60 60) u124 124),Z1862,Z1862⟩,⟨(R u49 Z2590 49),Z6810,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4180 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1351,(R Z5203 u84 84),Z1351,Z1351⟩,⟨Z2159,Z6004,Z2159,Z2159⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7412 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z465,Z4494,Z465,Z465⟩,⟨(R u93 Z1491 93),(R (R Z5371 u84 84) u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),(R (R Z6323 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u56 Z3279 56),Z7587,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z601,(R (R Z4727 u60 60) u124 124),Z601,Z601⟩,⟨Z1765,(R Z5591 u106 106),Z1765,Z1765⟩,⟨(R Z2487 u80 80),Z6616,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3582⟩,⟨⟨(R u87 Z980 87),(R (R Z5055 u60 60) u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1931,(R (R Z5737 u96 96) u106 106),Z1931,Z1931⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6854,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1116 u24 24),(R Z5093 u86 86),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1975,(R (R Z5787 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2754,(R (R Z7078 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z226 65),Z4247,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1395,Z5256,Z1395,Z1395⟩,⟨Z2232,(R (R Z6112 u16 16) u80 80),Z2232,Z2232⟩,⟨Z3105,(R (R Z7450 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z518,(R (R Z4578 u60 60) u124 124),Z518,Z518⟩,⟨(R u93 Z1533 93),(R Z5411 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),Z6412,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3335,Z7757,Z3335,Z3335⟩⟩,⟨⟨(R Z693 u16 16),(R Z4947 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1829,(R (R Z5644 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u49 Z2523 49),Z6696,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4056,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1200 87),Z5133,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u39 Z2032 39),(R Z5841 u106 106),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 Z2843 56),(R (R Z7200 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z4328 u86 86) u96 96),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1421,(R (R Z5282 u60 60) u124 124),Z1421,Z1421⟩,⟨Z2257,Z6216,Z2257,Z2257⟩,⟨Z3204,(R (R Z7468 u16 16) u80 80),Z3204,Z3204⟩⟩,⟨⟨Z551,Z4620,Z551,Z551⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5455 u86 86) u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2398 45),Z6532,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3434,Z7802,Z3434,Z3434⟩⟩,⟨⟨(R Z748 u16 16),Z4997,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1850,Z5675,Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4130 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1330,(R Z5176 u106 106),Z1330,Z1330⟩,⟨(R u109 Z2121 109),Z5956,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,Z7360,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z392 72),Z4435,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 Z1474 29),(R (R Z5325 u84 84) u86 86),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2300 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3259,(R (R Z7488 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z575,Z4688,Z575,Z575⟩,⟨Z1729,(R (R (R (R Z5491 u60 60) u86 86) u106 106) u124 124),Z1729,Z1729⟩,⟨Z2466,Z6572,Z2466,Z2466⟩,Z3500⟩,⟨⟨Z907,Z5028,Z907,Z907⟩,⟨Z1866,(R Z5712 u96 96),Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z6833,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3741⟩⟩,⟨⟨⟨Z161,(R Z4194 u86 86),Z161,Z161⟩,⟨Z1355,(R Z5210 u86 86),Z1355,Z1355⟩,⟨Z2199,Z6020,Z2199,Z2199⟩,⟨Z3011,(R (R Z7418 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z475,Z4506,Z475,Z475⟩,⟨(R u93 Z1495 93),(R Z5376 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3311 u120 120) u124 124),Z7706,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨Z611,Z4904,Z611,Z611⟩,⟨(R Z1812 u103 103),(R (R Z5601 u96 96) u106 106),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2506 113),Z6632,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3613⟩,⟨⟨Z992,Z5061,Z992,Z992⟩,⟨Z1945,(R Z5742 u96 96),Z1945,Z1945⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6862,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1003,(R (R Z5070 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1950,(R (R (R Z5751 u60 60) u96 96) u124 124),Z1950,Z1950⟩,⟨(R u113 Z2719 113),Z6873,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z166 u8 8),Z4215,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1360,(R (R (R Z5219 u60 60) u86 86) u124 124),Z1360,Z1360⟩,⟨Z2211,Z6040,Z2211,Z2211⟩,⟨Z3038,(R (R Z7436 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z491,(R (R Z4527 u96 96) u106 106),Z491,Z491⟩,⟨(R u29 Z1501 29),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,(R (R Z6340 u16 16) u80 80),Z2329,Z2329⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7736,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4921 u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1818,(R Z5607 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2511 113),Z6652,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z5101 u86 86),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u39 Z1987 39),(R Z5801 u106 106),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R Z2783 u86 86) u120 120),Z7131,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4276 u84 84),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1408,(R Z5262 u96 96),Z1408,Z1408⟩,⟨Z2238,Z6144,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7455 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z536,Z4588,Z536,Z536⟩,⟨(R u29 Z1556 29),(R Z5437 u86 86),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2365 109),Z6432,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3355,Z7770,Z3355,Z3355⟩⟩,⟨⟨Z715,(R Z4957 u86 86),Z715,Z715⟩,⟨Z1834,(R Z5653 u96 96),Z1834,Z1834⟩,⟨(R u49 Z2528 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4100,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1287 93),(R Z5142 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2041,(R Z5852 u106 106),Z2041,Z2041⟩,⟨(R u56 Z2857 56),Z7249,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4344 u86 86) u106 106),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1437 u60 60),(R (R Z5300 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2275,(R (R Z6236 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3209,(R (R Z7473 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z560,(R (R (R Z4663 u60 60) u106 106) u124 124),Z560,Z560⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R Z5462 u86 86) u96 96),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u109 Z2421 109),Z6537,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3456,Z7813,Z3456,Z3456⟩⟩,⟨⟨(R Z774 u80 80),(R Z5007 u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1855,(R (R (R Z5690 u60 60) u106 106) u124 124),Z1855,Z1855⟩,⟨(R u49 Z2576 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4152,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1342,Z5186,Z1342,Z1342⟩,⟨Z2150,Z5980,Z2150,Z2150⟩,⟨(R Z2970 u60 60),(R (R Z7403 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4458 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1484 93),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),(R (R Z6315 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u56 Z3266 56),Z7516,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R Z588 u16 16),Z4702,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1750,(R Z5497 u86 86),Z1750,Z1750⟩,⟨Z2475,Z6588,Z2475,Z2475⟩,Z3531⟩,⟨⟨(R Z934 u86 86),Z5042,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1871,(R Z5719 u96 96),Z1871,Z1871⟩,⟨(R u113 Z2615 113),Z6842,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3848,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,(R Z5079 u84 84),Z1042,Z1042⟩,⟨Z1963,(R (R (R Z5771 u60 60) u106 106) u124 124),Z1963,Z1963⟩,⟨(R u56 Z2736 56),(R (R Z6939 u16 16) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4227 u106 106),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1380,Z5242,Z1380,Z1380⟩,⟨Z2220,Z6060,Z2220,Z2220⟩,⟨Z3045,(R (R Z7442 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z502,(R (R (R Z4544 u60 60) u96 96) u124 124),Z502,Z502⟩,⟨(R u29 Z1505 29),(R (R Z5398 u84 84) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3320,Z7742,Z3320,Z3320⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4931,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1822,(R (R Z5622 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2515 113),Z6668,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u87 Z1180 87) 88),Z5122,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u39 Z1996 39),(R (R Z5808 u60 60) u124 124),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2787,(R (R Z7173 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z282,(R Z4294 u84 84),Z282,Z282⟩,⟨Z1412,Z5268,Z1412,Z1412⟩,⟨Z2242,Z6160,Z2242,Z2242⟩,⟨Z3180,(R (R Z7460 u16 16) u80 80),Z3180,Z3180⟩⟩,⟨⟨Z543,Z4603,Z543,Z543⟩,⟨(R u29 Z1569 29),(R Z5442 u86 86),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2385 45),Z6496,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3373,Z7781,Z3373,Z3373⟩⟩,⟨⟨(R Z721 u80 80),(R Z4964 u86 86),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1838,(R Z5658 u96 96),Z1838,Z1838⟩,⟨(R u49 Z2532 49),Z6758,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3679⟩⟩,⟨⟨⟨Z87,(R (R Z4111 u60 60) u124 124),Z87,Z87⟩,⟨Z1307,(R Z5158 u106 106),Z1307,Z1307⟩,⟨Z2067,(R (R Z5866 u60 60) u124 124),Z2067,Z2067⟩,⟨(R u56 (R Z2866 u24 24) 56),Z7286,(R u56 (R Z2866 u24 24) 56),(R u56 (R Z2866 u24 24) 56)⟩⟩,⟨⟨(R u87 Z343 87),(R (R (R Z4358 u60 60) u86 86) u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),Z5306,(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R Z2290 u106 106),Z6284,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3235,(R (R Z7480 u16 16) u80 80),Z3235,Z3235⟩⟩,⟨⟨Z564,(R Z4668 u106 106),Z564,Z564⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5468 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2452,Z6548,Z2452,Z2452⟩,⟨Z3463,Z7824,Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5014 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1859,(R (R Z5699 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u49 Z2587 49),Z6801,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4172,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1347,(R (R Z5197 u84 84) u96 96),Z1347,Z1347⟩,⟨Z2156,Z5994,Z2156,Z2156⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z7408 u16 16) u80 80),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z455,Z4479,Z455,Z455⟩,⟨(R u93 Z1488 93),(R (R Z5364 u84 84) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u56 Z3273 56),Z7556,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z595,(R (R Z4723 u60 60) u124 124),Z595,Z595⟩,⟨Z1761,(R (R (R Z5506 u60 60) u86 86) u124 124),Z1761,Z1761⟩,⟨(R Z2484 u80 80),Z6604,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3570⟩,⟨⟨Z960,(R (R Z5048 u60 60) u124 124),Z960,Z960⟩,⟨(R u109 Z1917 109),(R (R Z5733 u96 96) u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2647 56),Z6849,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1088 93),(R Z5087 u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1972,(R (R Z5780 u60 60) u124 124),Z1972,Z1972⟩,⟨(R u56 Z2748 56),(R (R Z7073 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4243 u60 60) u124 124),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1390,Z5252,Z1390,Z1390⟩,⟨Z2229,Z6088,Z2229,Z2229⟩,⟨(R Z3049 u124 124),(R (R Z7446 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z510 u106 106),Z4556,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1509 29),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),(R (R Z6348 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3327,Z7749,Z3327,Z3327⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4936,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1826,(R Z5636 u106 106),Z1826,Z1826⟩,⟨(R u113 Z2519 113),Z6680,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4050,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u87 Z1184 87) 88),Z5129,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u39 Z2003 39),(R (R Z5815 u60 60) u124 124),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7194 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z291,(R Z4319 u86 86),Z291,Z291⟩,⟨Z1416,(R Z5278 u106 106),Z1416,Z1416⟩,⟨Z2249,Z6204,Z2249,Z2249⟩,⟨Z3195,(R (R Z7464 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z547,Z4615,Z547,Z547⟩,⟨(R u93 (R u87 Z1593 87) 93),(R (R (R Z5451 u60 60) u86 86) u124 124),(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R u45 Z2395 45),Z6512,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3424,Z7790,Z3424,Z3424⟩⟩,⟨⟨(R Z745 u16 16),Z4986,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1847,(R (R Z5669 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2552 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4123,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1323,Z5163,Z1323,Z1323⟩,⟨(R (R Z2077 u103 103) u120 120),Z5890,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2928 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4363 u86 86),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 Z1471 29),(R (R Z5318 u84 84) u86 86),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6300 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3245,(R (R Z7485 u16 16) u80 80),Z3245,Z3245⟩⟩,⟨⟨Z569,(R (R Z4684 u60 60) u124 124),Z569,Z569⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5476 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2459 u16 16),Z6560,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3489,Z7847,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5024,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1863,Z5707,Z1863,Z1863⟩,⟨(R u49 Z2591 49),Z6812,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4183,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1352,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1352,Z1352⟩,⟨Z2189,Z6008,Z2189,Z2189⟩,⟨(R Z2997 u106 106),(R (R Z7415 u16 16) u80 80),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z466,Z4495,Z466,Z466⟩,⟨(R u93 Z1492 93),(R (R Z5372 u84 84) u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3280,Z7606,Z3280,Z3280⟩⟩,⟨⟨Z605,(R (R Z4728 u60 60) u124 124),Z605,Z605⟩,⟨(R u39 Z1770 39),(R (R Z5595 u60 60) u124 124),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2492 49),Z6620,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3585⟩,⟨⟨Z982,Z5056,Z982,Z982⟩,⟨Z1936,(R Z5738 u96 96),Z1936,Z1936⟩,⟨(R (R Z2677 u84 84) u120 120),Z6855,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1117 u24 24),(R Z5096 u86 86),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1976,(R Z5796 u106 106),Z1976,Z1976⟩,⟨Z2768,(R (R Z7080 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z244,Z4248,Z244,Z244⟩,⟨Z1396,Z5257,Z1396,Z1396⟩,⟨Z2233,Z6132,Z2233,Z2233⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7451 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z519,(R (R Z4579 u60 60) u124 124),Z519,Z519⟩,⟨(R u93 Z1536 93),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2358 109),Z6416,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3337,Z7758,Z3337,Z3337⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4949 u60 60) u84 84) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1830,Z5645,Z1830,Z1830⟩,⟨(R u49 Z2524 49),Z6700,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4064 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1255 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R (R Z5844 u60 60) u106 106) u124 124),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u56 Z2845 56),(R (R Z7201 u16 16) u80 80),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u39 Z318 39),(R Z4331 u86 86),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1424,Z5283,Z1424,Z1424⟩,⟨Z2260,Z6220,Z2260,Z2260⟩,⟨Z3205,(R (R Z7469 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨Z555,(R Z4651 u106 106),Z555,Z555⟩,⟨(R Z1628 u24 24),(R (R (R Z5457 u86 86) u96 96) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u109 Z2409 109),Z6533,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3451,Z7804,Z3451,Z3451⟩⟩,⟨⟨Z750,(R (R Z4999 u60 60) u124 124),Z750,Z750⟩,⟨Z1851,(R (R Z5677 u60 60) u124 124),Z1851,Z1851⟩,⟨(R u113 Z2556 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4132 u86 86),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1333,(R Z5177 u106 106),Z1333,Z1333⟩,⟨(R u109 Z2122 109),Z5964,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,Z7383,Z2965,Z2965⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4443 u106 106),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u29 Z1475 29),(R (R Z5341 u84 84) u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2301 45),(R (R Z6311 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3260,Z7490,Z3260,Z3260⟩⟩,⟨⟨Z579,(R (R Z4697 u60 60) u124 124),Z579,Z579⟩,⟨Z1730,(R (R Z5492 u86 86) u106 106),Z1730,Z1730⟩,⟨Z2467,Z6576,Z2467,Z2467⟩,Z3505⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z5036 u106 106),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1867,(R (R (R Z5714 u60 60) u96 96) u124 124),Z1867,Z1867⟩,⟨(R u113 Z2605 113),Z6838,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3756⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4195 u86 86),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1356,(R (R Z5211 u86 86) u96 96),Z1356,Z1356⟩,⟨Z2203,Z6024,Z2203,Z2203⟩,⟨Z3012,(R (R Z7421 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z476,Z4507,Z476,Z476⟩,⟨(R u93 Z1496 93),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),(R (R Z6331 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7722,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4910 u96 96),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1813 u103 103),(R Z5602 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2507 113),Z6636,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3614⟩,⟨⟨Z993,(R Z5062 u96 96),Z993,Z993⟩,⟨Z1946,(R (R (R Z5744 u60 60) u96 96) u124 124),Z1946,Z1946⟩,⟨(R u49 Z2682 49),Z6863,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,Z5072,Z1004,Z1004⟩,⟨Z1951,(R Z5752 u96 96),Z1951,Z1951⟩,⟨(R u113 Z2726 113),Z6877,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z167 u8 8),Z4216,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1368,(R Z5220 u86 86),Z1368,Z1368⟩,⟨Z2212,(R (R Z6043 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3042,(R (R Z7437 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z496,(R Z4535 u96 96),Z496,Z496⟩,⟨(R u29 Z1502 29),(R Z5388 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,Z7739,Z3317,Z3317⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4922 u86 86),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1819,Z5611,Z1819,Z1819⟩,⟨(R u113 Z2512 113),Z6656,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u87 Z1177 87) 88),Z5115,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u39 Z1989 39),(R (R Z5804 u60 60) u124 124),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R Z2784 u86 86) u120 120),Z7138,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4277 u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1409,(R Z5263 u96 96),Z1409,Z1409⟩,⟨Z2239,Z6148,Z2239,Z2239⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7456 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z539,(R Z4595 u106 106),Z539,Z539⟩,⟨(R u29 Z1557 29),(R Z5438 u86 86),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2382,Z6436,Z2382,Z2382⟩,⟨Z3357,Z7775,Z3357,Z3357⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4959 u86 86) u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1835,(R Z5654 u96 96),Z1835,Z1835⟩,⟨(R u49 Z2529 49),Z6754,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4102,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2042 56),(R (R Z5854 u60 60) u124 124),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 (R Z2862 u24 24) 56),Z7251,(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R Z4350 u86 86),(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1442,Z5301,Z1442,Z1442⟩,⟨Z2277,Z6244,Z2277,Z2277⟩,⟨Z3211,(R (R Z7474 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z561,(R (R (R Z4664 u60 60) u106 106) u124 124),Z561,Z561⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5463 u86 86) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2424 109),Z6540,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3458,Z7814,Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5009 u60 60) u96 96) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,(R Z5692 u106 106),Z1856,Z1856⟩,⟨(R u49 Z2577 49),Z6793,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4155,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1343,(R (R Z5190 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2151,Z5988,Z2151,Z2151⟩,⟨(R Z2972 u60 60),(R (R Z7404 u16 16) u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4459 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1485 93),(R Z5351 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3267,Z7521,Z3267,Z3267⟩⟩,⟨⟨(R Z591 u16 16),Z4703,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1751,(R (R (R Z5500 u60 60) u86 86) u124 124),Z1751,Z1751⟩,⟨Z2478,Z6592,Z2478,Z2478⟩,Z3534⟩,⟨⟨Z936,(R (R Z5044 u60 60) u124 124),Z936,Z936⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2616 113),Z6843,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3850,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1050 29),(R Z5083 u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1966,(R Z5772 u106 106),Z1966,Z1966⟩,⟨Z2742,(R (R Z6940 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨(R u72 Z180 72),Z4234,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1383,(R (R Z5244 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2223,Z6072,Z2223,Z2223⟩,⟨(R Z3046 u124 124),(R (R Z7443 u16 16) u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4547 u96 96),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u29 Z1506 29),(R (R (R (R Z5400 u60 60) u84 84) u106 106) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),(R (R Z6345 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3323,Z7743,Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4932,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1823,(R Z5632 u106 106),Z1823,Z1823⟩,⟨(R u113 Z2516 113),Z6670,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z5124 u60 60) u124 124),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u39 Z1998 39),Z5809,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7191 u16 16) u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u72 Z284 72),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1413,(R (R Z5274 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2243,Z6184,Z2243,Z2243⟩,⟨Z3181,(R (R Z7461 u16 16) u80 80),Z3181,Z3181⟩⟩,⟨⟨Z544,(R (R Z4611 u60 60) u124 124),Z544,Z544⟩,⟨(R u93 (R u87 Z1590 87) 93),(R (R Z5443 u86 86) u96 96),(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨(R u45 Z2386 45),Z6500,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3375,Z7782,Z3375,Z3375⟩⟩,⟨⟨Z722,(R Z4965 u86 86),Z722,Z722⟩,⟨Z1839,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1839,Z1839⟩,⟨(R u113 Z2549 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3680⟩⟩,⟨⟨⟨Z88,(R (R Z4112 u60 60) u124 124),Z88,Z88⟩,⟨Z1316,Z5159,Z1316,Z1316⟩,⟨(R u72 Z2069 72),(R (R Z5867 u60 60) u124 124),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u49 Z2895 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R (R Z4359 u60 60) u86 86) u124 124),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R Z5310 u60 60) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6292,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3237,(R (R Z7481 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨Z565,(R Z4671 u106 106),Z565,Z565⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5470 u60 60) u86 86) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2456,Z6552,Z2456,Z2456⟩,⟨Z3465,Z7831,Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5018 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1860,Z5701,Z1860,Z1860⟩,⟨(R u49 Z2588 49),Z6805,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4178 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1348,(R Z5199 u84 84),Z1348,Z1348⟩,⟨Z2157,Z5996,Z2157,Z2157⟩,⟨(R Z2994 u124 124),(R (R Z7409 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z459,(R Z4487 u106 106),Z459,Z459⟩,⟨(R u93 Z1489 93),(R (R (R Z5366 u84 84) u96 96) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3274,Z7580,Z3274,Z3274⟩⟩,⟨⟨Z599,(R (R Z4724 u60 60) u124 124),Z599,Z599⟩,⟨(R Z1762 u106 106),(R (R (R Z5507 u60 60) u86 86) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2485 u80 80),Z6608,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3575⟩,⟨⟨(R Z962 u23 23),Z5050,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R Z1920 u103 103),(R (R (R (R Z5735 u60 60) u96 96) u106 106) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2652 u60 60),Z6850,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R Z5089 u86 86),Z1101,Z1101⟩,⟨Z1973,Z5782,Z1973,Z1973⟩,⟨(R u56 Z2749 56),(R (R Z7074 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4244 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1393,Z5253,Z1393,Z1393⟩,⟨Z2230,Z6092,Z2230,Z2230⟩,⟨(R Z3050 u124 124),(R (R Z7447 u16 16) u80 80),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4564 u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u29 Z1510 29),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),Z6400,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3331,Z7752,Z3331,Z3331⟩⟩,⟨⟨Z671,(R Z4940 u84 84),Z671,Z671⟩,⟨Z1827,(R Z5637 u106 106),Z1827,Z1827⟩,⟨(R u113 Z2521 113),Z6688,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4052,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1187 87),(R Z5131 u106 106),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2030,Z5816,Z2030,Z2030⟩,⟨(R u56 Z2841 56),(R (R Z7195 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4322 u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1418,Z5279,Z1418,Z1418⟩,⟨Z2253,Z6208,Z2253,Z2253⟩,⟨Z3196,(R (R Z7466 u16 16) u80 80),Z3196,Z3196⟩⟩,⟨⟨Z548,Z4616,Z548,Z548⟩,⟨(R u93 (R u87 Z1594 87) 93),(R Z5452 u86 86),(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6516,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3427,Z7792,Z3427,Z3427⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4988 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1848,(R Z5673 u106 106),Z1848,Z1848⟩,⟨(R u113 Z2553 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1327,(R Z5172 u106 106),Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z5902,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4364 u86 86),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u29 Z1472 29),(R (R Z5322 u84 84) u86 86),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2297 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3246,(R (R Z7486 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨Z573,Z4686,Z573,Z573⟩,⟨Z1712,(R (R (R Z5478 u60 60) u86 86) u124 124),Z1712,Z1712⟩,⟨(R Z2460 u16 16),Z6564,(R Z2460 u16 16),(R Z2460 u16 16)⟩,Z3495⟩,⟨⟨Z894,(R (R Z5026 u60 60) u124 124),Z894,Z894⟩,⟨Z1864,(R (R Z5710 u96 96) u106 106),Z1864,Z1864⟩,⟨(R u113 Z2602 113),Z6813,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3738⟩⟩,⟨⟨⟨Z139,Z4187,Z139,Z139⟩,⟨Z1353,(R Z5206 u84 84),Z1353,Z1353⟩,⟨Z2197,Z6012,Z2197,Z2197⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7416 u16 16) u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z471,(R (R Z4502 u60 60) u124 124),Z471,Z471⟩,⟨(R u93 Z1493 93),(R Z5373 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u56 Z3284 56),Z7618,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z606,Z4731,Z606,Z606⟩,⟨Z1789,Z5597,Z1789,Z1789⟩,⟨(R u49 Z2496 49),Z6624,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3589⟩,⟨⟨(R Z986 u84 84),(R Z5057 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1937,(R (R (R Z5740 u60 60) u96 96) u124 124),Z1937,Z1937⟩,⟨(R (R Z2678 u84 84) u124 124),Z6856,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1118 u24 24),(R Z5097 u86 86),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u39 Z1978 39),(R Z5797 u106 106),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2777,(R (R Z7081 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z247,Z4252,Z247,Z247⟩,⟨Z1401,(R Z5258 u96 96),Z1401,Z1401⟩,⟨Z2235,Z6134,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7452 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z522,(R (R Z4580 u60 60) u124 124),Z522,Z522⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R (R Z5416 u60 60) u84 84) u124 124),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u109 Z2359 109),Z6420,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3339,Z7760,Z3339,Z3339⟩⟩,⟨⟨(R Z695 u16 16),(R Z4953 u86 86),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1831,Z5646,Z1831,Z1831⟩,⟨(R u49 Z2525 49),Z6704,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4076,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1261 29),Z5137,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z2035 39),(R Z5846 u106 106),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u56 Z2846 56),Z7214,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4334 u86 86),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1425,(R (R (R Z5295 u60 60) u106 106) u124 124),Z1425,Z1425⟩,⟨(R Z2266 u60 60),Z6224,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3206,(R (R Z7470 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z556,(R Z4655 u106 106),Z556,Z556⟩,⟨(R Z1629 u16 16),(R (R Z5458 u86 86) u96 96),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u109 Z2411 109),Z6534,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3452,Z7806,Z3452,Z3452⟩⟩,⟨⟨(R Z771 u80 80),(R Z5003 u96 96),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1852,Z5678,Z1852,Z1852⟩,⟨(R u113 Z2557 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4140,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1335,Z5178,Z1335,Z1335⟩,⟨(R Z2133 u106 106),Z5968,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2967 u60 60),(R (R Z7398 u16 16) u80 80),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z4444 u106 106),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u29 Z1476 29),(R Z5342 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2302 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3261,Z7495,Z3261,Z3261⟩⟩,⟨⟨Z580,(R (R Z4698 u60 60) u124 124),Z580,Z580⟩,⟨Z1734,(R (R Z5493 u86 86) u106 106),Z1734,Z1734⟩,⟨Z2469,Z6580,Z2469,Z2469⟩,Z3506⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (R (R Z5039 u60 60) u106 106) u124 124),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1868,(R Z5715 u96 96),Z1868,Z1868⟩,⟨(R u113 Z2612 113),Z6839,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3758⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4196 u86 86),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1357,(R Z5213 u86 86),Z1357,Z1357⟩,⟨Z2205,Z6028,Z2205,Z2205⟩,⟨Z3018,(R (R Z7422 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z478,(R Z4516 u96 96),Z478,Z478⟩,⟨(R u93 Z1497 93),(R Z5380 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3313 u96 96) u124 124),Z7733,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4912,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1814 u103 103),(R Z5603 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2508 113),Z6640,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3615⟩,⟨⟨Z997,Z5064,Z997,Z997⟩,⟨Z1947,(R Z5745 u96 96),Z1947,Z1947⟩,⟨(R u113 Z2708 113),Z6864,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25745 ok25745)
