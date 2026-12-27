import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s13190 : Store4 := (node (node (node (node (node (lf 57349) (lf 14564335815) (lf 3293511) (lf 57349)) (node (lf 13758472325) (lf 65426780905495) (lf 116560312827956) (lf 13758472325)) (node (lf 1324114369164140550) (lf 7986864231) (lf 1130517865612050452) (lf 1324114369164140550)) (node (lf 134702591025317) (lf 1103514964915290292) (lf 1130534362313244752) (lf 134702591025317))) (node (node (lf 1409392645) (lf 1679437) (lf 3178857) (lf 1409392645)) (node (lf 1220629) (lf 14564384981) (lf 138005219033115) (lf 1220629)) (node (lf 24741897609229) (lf 24160051300) (lf 1130537656955863062) (lf 24741897609229)) (node (lf 101717107859607) (lf 16577667257) (lf 1130537662861443182) (lf 101717107859607))) (node (node (lf 1543577607) (lf 7449747471) (lf 3449251) (lf 1543577607)) (node (lf 118209782145159) (lf 1810645) (lf 1130538755527983112) (lf 118209782145159)) (node (lf 26941189349415) (lf 15906480301) (lf 1130522265537675312) (lf 26941189349415)) (node (lf 1548467) (lf 3416479) (lf 9076870070726705397868) (lf 1548467))) (node (node (lf 13355901063) (lf 64327403610133) (lf 1753174) (lf 13355901063)) (node (lf 1564823) (lf 7852597349) (lf 1130500273023090702) (lf 1564823)) (node (lf 3288719405) (lf 15906513073) (lf 1130522266879852612) (lf 3288719405)) (node (lf 2621496) (lf 3244337) (lf 2621496) (lf 2621496)))) (node (node (node (lf 1106053) (lf 14027366537) (lf 3359067) (lf 1106053)) (node (lf 3154239499) (lf 135804250415255) (lf 117661435084876) (lf 3154239499)) (node (lf 127005338427527) (lf 6912794663) (lf 1130534358286712852) (lf 127005338427527)) (node (lf 6936804533563976614036) (lf 7986667575) (lf 1130533263338471512) (lf 6936804533563976614036))) (node (node (lf 4630683653) (lf 59928551661581) (lf 3342697) (lf 4630683653)) (node (lf 12147925125) (lf 1827037) (lf 1130485978969063432) (lf 12147925125)) (node (lf 130303739125925) (lf 1941613) (lf 1130512369261789222) (lf 130303739125925)) (node (lf 135801968320663) (lf 1777849) (lf 9076861011850404134926) (lf 135801968320663))) (node (node (lf 2617368583) (lf 1712333) (lf 3416479) (lf 2617368583)) (node (lf 5972877333) (lf 2883672) (lf 1130500272888872972) (lf 5972877333)) (node (lf 61026049777679) (lf 909415) (lf 1130538758212337712) (lf 61026049777679)) (node (lf 1564843) (lf 3293449) (lf 1564843) (lf 1564843))) (node (node (lf 145136138895364) (lf 9003002018649834406084) (lf 116559775957036) (lf 145136138895364)) (node (lf 1315106069726666756) (lf 7315693637) (lf 1130517865209397262) (lf 1315106069726666756)) (node (lf 3691421747) (lf 16443662515) (lf 1130537660042870852) (lf 3691421747)) (node (lf 1459221260487139332) (lf 3375425) (lf 1459221260487139332) (lf 1459221260487139332)))) (node (node (node (lf 1204359) (lf 972891882010476680) (lf 3318163) (lf 1204359)) (node (lf 1543675923) (lf 9076770979996205891734) (lf 7527082325669036064814) (lf 1543675923)) (node (lf 126456052375686) (lf 16577781959) (lf 1130504671606538262) (lf 126456052375686)) (node (lf 9002857884217955877012) (lf 16577781975) (lf 138004547862632) (lf 9002857884217955877012))) (node (node (lf 11074084997) (lf 8117504253868195217548) (lf 3309933) (lf 11074084997)) (node (lf 5838921751) (lf 1827027) (lf 1130511267736879112) (lf 5838921751)) (node (lf 130303739076749) (lf 7315693613) (lf 1130533259983028262) (lf 130303739076749)) (node (lf 9076626847213796245654) (lf 3113076) (lf 9076861025044543668262) (lf 9076626847213796245654))) (node (node (lf 9597689991) (lf 14295916691) (lf 3408255) (lf 9597689991)) (node (lf 3825377289) (lf 942187) (lf 1130517865075179532) (lf 3825377289)) (node (lf 131403384971431) (lf 131407344877742) (lf 1130522266074546232) (lf 131403384971431)) (node (lf 2056363) (lf 3195173) (lf 2056363) (lf 2056363))) (node (node (lf 9597722763) (lf 9003002017000365523092) (lf 112162400469046) (lf 9597722763)) (node (lf 125905692565637) (lf 15906676901) (lf 1130534357884059662) (lf 125905692565637)) (node (lf 1089971177462849682) (lf 2007157) (lf 138001997692998) (lf 1089971177462849682)) (node (lf 1630279) (lf 3178821) (lf 1630279) (lf 1630279)))) (node (node (node (lf 872488965) (lf 118761216049288) (lf 3514795) (lf 872488965)) (node (lf 12013707411) (lf 5973401685) (lf 137998775836694) (lf 12013707411)) (node (lf 15772000427) (lf 197919140266084) (lf 1130522263792844822) (lf 15772000427)) (node (lf 65424767508519) (lf 2023669) (lf 1130534364192292972) (lf 65424767508519))) (node (node (lf 11074183301) (lf 8707854109071898083468) (lf 3309941) (lf 11074183301)) (node (lf 118209782145171) (lf 2056403) (lf 137997836943368) (lf 118209782145171)) (node (lf 8707709976289488486540) (lf 15906726061) (lf 1130504673351368752) (lf 8707709976289488486540)) (node (lf 466997) (lf 3187075) (lf 9076861042636729712710) (lf 466997))) (node (node (lf 10134610055) (lf 46734814781461) (lf 1474612) (lf 10134610055)) (node (lf 1220749) (lf 1990887) (lf 1130534357749841932) (lf 1220749)) (node (lf 8781505959783715651750) (lf 1958065) (lf 1130537659237564472) (lf 8781505959783715651750)) (node (lf 1548461) (lf 3309863) (lf 1548461) (lf 1548461))) (node (node (lf 1206988890263601156) (lf 65426915254343) (lf 100067235512366) (lf 1206988890263601156)) (node (lf 125356406513796) (lf 7449944167) (lf 1130494775867523092) (lf 125356406513796)) (node (lf 99517816152213) (lf 13724904574675183108148) (lf 1130538759688732742) (lf 99517816152213)) (node (lf 126458200121478) (lf 3342661) (lf 126458200121478) (lf 126458200121478))))) (node (node (node (node (lf 155653) (lf 14027382921) (lf 3342663) (lf 155653)) (node (lf 13758734477) (lf 12618104419557713788950) (lf 112162400469046) (lf 13758734477)) (node (lf 10847144912193109417990) (lf 7449927719) (lf 1130522263658627092) (lf 10847144912193109417990)) (node (lf 134702591025301) (lf 2023543) (lf 1130537660848177232) (lf 134702591025301))) (node (node (lf 2483134469) (lf 59928820162629) (lf 3211625) (lf 2483134469)) (node (lf 12147925139) (lf 1777879) (lf 1130480481410842632) (lf 12147925139)) (node (lf 26941055082509) (lf 7449976939) (lf 1130500274633703462) (lf 26941055082509)) (node (lf 135802102669479) (lf 2007257) (lf 1130538762373087342) (lf 135802102669479))) (node (node (lf 2617319431) (lf 7449665551) (lf 3187075) (lf 2617319431)) (node (lf 963870385950048390) (lf 1810637) (lf 1130481581190922252) (lf 963870385950048390)) (node (lf 26941189316623) (lf 1067481769849749676) (lf 138000521297968) (lf 26941189316623)) (node (lf 1548459) (lf 3547567) (lf 9076897092324469669996) (lf 1548459))) (node (node (lf 13356032135) (lf 64327135043605) (lf 98967589650476) (lf 13356032135)) (node (lf 1826967) (lf 7047258181) (lf 1130504671069667342) (lf 1826967)) (node (lf 167129056133164) (lf 1712305) (lf 138001863475268) (lf 167129056133164)) (node (lf 2621488) (lf 3506487) (lf 2621488) (lf 2621488)))) (node (node (node (lf 1138821) (lf 14564237449) (lf 3391835) (lf 1138821)) (node (lf 11745222795) (lf 135804116164807) (lf 117661971955796) (lf 11745222795)) (node (lf 100067236438150) (lf 16577847527) (lf 1130537656821645332) (lf 100067236438150)) (node (lf 9002857885867424759972) (lf 13798700558169410289718) (lf 1130534362850115672) (lf 9002857885867424759972))) (node (node (lf 4630814725) (lf 130306155323589) (lf 3457387) (lf 4630814725)) (node (lf 14295408773) (lf 1810643) (lf 1130494775062216712) (lf 14295408773)) (node (lf 97318390243469) (lf 7315742797) (lf 1130517866820010022) (lf 97318390243469)) (node (lf 7010591510958326464662) (lf 135256306548920) (lf 9076861015148939018260) (lf 7010591510958326464662))) (node (node (lf 2617434119) (lf 5839167571) (lf 3539325) (lf 2617434119)) (node (lf 3825393673) (lf 2883664) (lf 1130504670935449612) (lf 3825393673)) (node (lf 11142328842871013457934) (lf 909359) (lf 1130511270958104632) (lf 11142328842871013457934)) (node (lf 2056383) (lf 3326217) (lf 2056383) (lf 2056383))) (node (node (lf 9195012228) (lf 8117540287063797563540) (lf 112161863598126) (lf 9195012228)) (node (lf 1315106070263537668) (lf 7852564549) (lf 1130522263255973902) (lf 1315106070263537668)) (node (lf 12282405043) (lf 16577880275) (lf 1130538759554515012) (lf 12282405043)) (node (lf 14295867589) (lf 3408193) (lf 14295867589) (lf 14295867589)))) (node (node (node (lf 1204363) (lf 114362498449544) (lf 3375457) (lf 1204363)) (node (lf 3422724115) (lf 9076798002144061472918) (lf 7527091332868290822190) (lf 3422724115)) (node (lf 1035927981531652230) (lf 16577781927) (lf 1130511268676403222) (lf 1035927981531652230)) (node (lf 9002857885867424645268) (lf 16577781943) (lf 138004682096744) (lf 9002857885867424645268))) (node (node (lf 13221568645) (lf 8707800064226900869260) (lf 3285391) (lf 13221568645)) (node (lf 10256777044238822162438) (lf 1827019) (lf 1130512367248523272) (lf 10256777044238822162438)) (node (lf 6936768500368374268044) (lf 7315497005) (lf 1130534359494672422) (lf 6936768500368374268044)) (node (lf 9076653869361651826838) (lf 3113068) (lf 9076861030542101807152) (lf 9076653869361651826838))) (node (node (lf 10134560903) (lf 16309215443) (lf 3506559) (lf 10134560903)) (node (lf 5972860937) (lf 1594336947366314084) (lf 1130522263121756172) (lf 5972860937)) (node (lf 131404458746023) (lf 1958125) (lf 138001058168888) (lf 131404458746023)) (node (lf 1126004373065187498) (lf 3309861) (lf 1126004373065187498) (lf 1126004373065187498))) (node (node (lf 13624254603) (lf 9003002018649834291348) (lf 116561923440716) (lf 13624254603)) (node (lf 125906229436549) (lf 16443547813) (lf 1130537656418992142) (lf 125906229436549)) (node (lf 1482805) (lf 7852679253) (lf 1130533262130511942) (lf 1482805)) (node (lf 1468229559387742214) (lf 3195205) (lf 1468229559387742214) (lf 1468229559387742214)))) (node (node (node (lf 1409359877) (lf 630859) (lf 3539297) (lf 1409359877)) (node (lf 12013723795) (lf 729175) (lf 138001057775643) (lf 12013723795)) (node (lf 11745452171) (lf 197919140266084) (lf 137998776467478) (lf 11745452171)) (node (lf 65424767508503) (lf 16577896665) (lf 1130537662727225452) (lf 65424767508503))) (node (node (lf 13221666949) (lf 5436432455) (lf 3162487) (lf 13221666949)) (node (lf 12282159239) (lf 2056395) (lf 1130533257969762312) (lf 12282159239)) (node (lf 8707709974640019669132) (lf 130307900154029) (lf 1130511270421233712) (lf 8707709974640019669132)) (node (lf 12416639157) (lf 3195139) (lf 9076861048134287851600) (lf 12416639157))) (node (node (lf 11208351879) (lf 64327135158293) (lf 1490998) (lf 11208351879)) (node (lf 1810573) (lf 133056612319460) (lf 1130537656284774412) (lf 1810573)) (node (lf 8781505959783715651726) (lf 16040730801) (lf 1130538758749208632) (lf 8781505959783715651726)) (node (lf 12819292335) (lf 3326247) (lf 12819292335) (lf 12819292335))) (node (node (lf 11610988683) (lf 48934106488855) (lf 112161863598126) (lf 11610988683)) (node (lf 1026919682631049348) (lf 7986815079) (lf 1130504671472320532) (lf 1026919682631049348)) (node (lf 134702322573461) (lf 16443662517) (lf 1130522267685158992) (lf 134702322573461)) (node (lf 14027382981) (lf 3162439) (lf 14027382981) (lf 14027382981))))) (node (node (node (node (lf 90119) (lf 14564253833) (lf 3424599) (lf 90119)) (node (lf 918828891447050372) (lf 135804250415303) (lf 117659958689846) (lf 918828891447050372)) (node (lf 100617059360903) (lf 7986798663) (lf 137998642249748) (lf 100617059360903)) (node (lf 103915996881045) (lf 7986896983) (lf 1130538760359821392) (lf 103915996881045))) (node (node (lf 4630618117) (lf 44535388872717) (lf 3228009) (lf 4630618117)) (node (lf 14295408787) (lf 1777877) (lf 1130481580922486792) (lf 14295408787)) (node (lf 59926672416781) (lf 13355938164705535279146) (lf 1130504672680280102) (lf 59926672416781)) (node (lf 100617327796375) (lf 2007225) (lf 9076861008551869251592) (lf 100617327796375))) (node (node (lf 4764803079) (lf 1712209) (lf 3219847) (lf 4764803079)) (node (lf 1543675913) (lf 1827031) (lf 1130484879725854732) (lf 1543675913)) (node (lf 61026184060967) (lf 1957999) (lf 1130533260654116912) (lf 61026184060967)) (node (lf 2056381) (lf 3178761) (lf 2056381) (lf 2056381))) (node (node (lf 7305658333200028598407) (lf 119311307415701) (lf 100067101294636) (lf 7305658333200028598407)) (node (lf 1564815) (lf 7047258149) (lf 1130511268139532302) (lf 1564815)) (node (lf 11879702701) (lf 130857723101360) (lf 1130533261996294212) (lf 11879702701)) (node (lf 1459221260487196741) (lf 3473723) (lf 1459221260487196741) (lf 1459221260487196741)))) (node (node (node (lf 1204357) (lf 14564335753) (lf 3440987) (lf 1204357)) (node (lf 11745222791) (lf 8191327264458147414166) (lf 6641611587432091074604) (lf 11745222791)) (node (lf 126456052433063) (lf 16040911047) (lf 1130494776001740822) (lf 126456052433063)) (node (lf 9002857885867424759956) (lf 16577880279) (lf 1130537661385048152) (lf 9002857885867424759956))) (node (node (lf 9463472261) (lf 114912724033677) (lf 3195245) (lf 9463472261)) (node (lf 14295670933) (lf 1810635) (lf 1130500272620437512) (lf 14295670933)) (node (lf 130304007577765) (lf 7315742765) (lf 1130522264866586662) (lf 130304007577765)) (node (lf 9076653869361651925158) (lf 2056435) (lf 9076861016248450646038) (lf 9076653869361651925158))) (node (node (lf 4764917767) (lf 14430150867) (lf 3359103) (lf 4764917767)) (node (lf 5972877321) (lf 843877) (lf 1130511268005314572) (lf 5972877321)) (node (lf 97318524477583) (lf 16040943791) (lf 1130512370469748792) (lf 97318524477583)) (node (lf 1466539) (lf 3195149) (lf 1466539) (lf 1466539))) (node (node (lf 1138699) (lf 9003002018649834406036) (lf 116559910174766) (lf 1138699)) (node (lf 99517413499013) (lf 7852564517) (lf 137998239596558) (lf 99517413499013)) (node (lf 12148170899) (lf 16577880243) (lf 1130517868967493702) (lf 12148170899)) (node (lf 125908377247941) (lf 3506497) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 80273610948740) (lf 118760544960648) (lf 3408225) (lf 80273610948740)) (node (lf 5570207763) (lf 9076798001593970114710) (lf 7527091336166825705524) (lf 5570207763)) (node (lf 11745468587) (lf 15503777959) (lf 1130512368188047382) (lf 11745468587)) (node (lf 1499191) (lf 16577650871) (lf 138005084799080) (lf 1499191))) (node (node (lf 10000375941) (lf 8707854109071898132620) (lf 3482023) (lf 10000375941)) (node (lf 12282159251) (lf 2056415) (lf 1130517864806744072) (lf 12282159251)) (node (lf 8707709976289488486564) (lf 13429720636300764741676) (lf 1130537658029604902) (lf 8707709976289488486564)) (node (lf 1515577) (lf 3129462) (lf 9076861034940148318264) (lf 1515577))) (node (node (lf 11208302727) (lf 14430134419) (lf 3539327) (lf 11208302727)) (node (lf 5973155861) (lf 1892581) (lf 137998105378828) (lf 5973155861)) (node (lf 131403384938639) (lf 16040960177) (lf 1130533261190987832) (lf 131403384938639)) (node (lf 12685058221) (lf 3162407) (lf 12685058221) (lf 12685058221))) (node (node (lf 909820592747806859) (lf 1761367) (lf 112161729380396) (lf 909820592747806859)) (node (lf 98967590576260) (lf 15369543845) (lf 1130538755930636302) (lf 98967590576260)) (node (lf 64325255864357) (lf 7852679221) (lf 1130534361642156102) (lf 64325255864357)) (node (lf 15503909063) (lf 3227973) (lf 15503909063) (lf 15503909063)))) (node (node (node (lf 2483101701) (lf 13758980235) (lf 3162467) (lf 2483101701)) (node (lf 14161207443) (lf 729173) (lf 138003205521435) (lf 14161207443)) (node (lf 15772016811) (lf 197919140266084) (lf 1130533258909286422) (lf 15772016811)) (node (lf 65424633159703) (lf 2023641) (lf 1108015258624950299) (lf 65424633159703))) (node (node (lf 13221798021) (lf 7449747527) (lf 3211639) (lf 13221798021)) (node (lf 14429642887) (lf 1126021967398977738) (lf 1130534357481406472) (lf 14429642887)) (node (lf 8707709976289488437388) (lf 15906676941) (lf 1130512369932877872) (lf 8707709976289488437388)) (node (lf 12416630964) (lf 3219847) (lf 9076861052532334362712) (lf 12416630964))) (node (node (lf 13355835527) (lf 64327403610181) (lf 1671244) (lf 13355835527)) (node (lf 120958896734348) (lf 1876069) (lf 1130538755796418572) (lf 120958896734348)) (node (lf 8781505959233624260750) (lf 1941713) (lf 1130512371275055172) (lf 8781505959233624260750)) (node (lf 1564855) (lf 3457327) (lf 1564855) (lf 1564855))) (node (node (lf 13758472331) (lf 65426915254295) (lf 117659421818926) (lf 13758472331)) (node (lf 1324114369164197927) (lf 7047274567) (lf 1130511268542185492) (lf 1324114369164197927)) (node (lf 103916265447573) (lf 16443547829) (lf 138002668781648) (lf 103916265447573)) (node (lf 14564253893) (lf 3211591) (lf 14564253893) (lf 14564253893))))) (node (node (node (node (lf 1161938600137375748) (lf 14564335813) (lf 3490135) (lf 1161938600137375748)) (node (lf 1171471) (lf 119311441649815) (lf 116561923440716) (lf 1171471)) (node (lf 127005875364007) (lf 7986798631) (lf 1130533258775068692) (lf 127005875364007)) (node (lf 134702322458773) (lf 7986798679) (lf 138003205652568) (lf 134702322458773))) (node (node (lf 2483200005) (lf 59928820162573) (lf 3309929) (lf 2483200005)) (node (lf 117110136283283) (lf 190221015138330) (lf 1130484879457419272) (lf 117110136283283)) (node (lf 95119232770189) (lf 16040943819) (lf 1130511269750145062) (lf 95119232770189)) (node (lf 135801968418967) (lf 16443449529) (lf 9076861010750892507148) (lf 135801968418967))) (node (node (lf 1543626759) (lf 663629) (lf 3391869) (lf 1543626759)) (node (lf 3825393685) (lf 23623041104) (lf 1130494775330652172) (lf 3825393685)) (node (lf 61026184060943) (lf 909419) (lf 1130534360165761072) (lf 61026184060943)) (node (lf 1564851) (lf 3211529) (lf 1564851) (lf 1564851))) (node (node (lf 1122313) (lf 134704470204565) (lf 112161729380396) (lf 1122313)) (node (lf 122058542596238) (lf 7852630117) (lf 1130512367651176462) (lf 122058542596238)) (node (lf 11879694508) (lf 7986913395) (lf 1130534361507938372) (lf 11879694508)) (node (lf 1459221259950268420) (lf 3350935) (lf 1459221259950268420) (lf 1459221259950268420)))) (node (node (node (lf 1138823) (lf 118761216065732) (lf 3473755) (lf 1138823)) (node (lf 95667109314694) (lf 9076798002144061571222) (lf 6715398563727063498796) (lf 95667109314694)) (node (lf 126455515504774) (lf 16040911015) (lf 1130500273559961622) (lf 126455515504774)) (node (lf 9002839869819446395028) (lf 16577880247) (lf 1130538760896692312) (lf 9002839869819446395028))) (node (node (lf 10000343173) (lf 8707854109071898132676) (lf 3244397) (lf 10000343173)) (node (lf 954862087049461892) (lf 2056413) (lf 1130504670667014152) (lf 954862087049461892)) (node (lf 130304812884133) (lf 7315693645) (lf 137999850209318) (lf 130304812884133)) (node (lf 9076653869361651925142) (lf 2056427) (lf 9076861023945032040484) (lf 9076653869361651925142))) (node (node (lf 4765048839) (lf 16309199059) (lf 3383707) (lf 4765048839)) (node (lf 5973155863) (lf 942183) (lf 1130512367516958732) (lf 5973155863)) (node (lf 131403519221927) (lf 16040911023) (lf 1130517868027969592) (lf 131403519221927)) (node (lf 2056371) (lf 3277079) (lf 2056371) (lf 2056371))) (node (node (lf 1006739467) (lf 9002984002601856041108) (lf 100067638165556) (lf 1006739467)) (node (lf 125906229502117) (lf 6778560549) (lf 1130533258372415502) (lf 125906229502117)) (node (lf 16308936883) (lf 9224480056519836713138) (lf 1130522267014070342) (lf 16308936883)) (node (lf 1026937276964839556) (lf 3522881) (lf 1026937276964839556) (lf 1026937276964839556)))) (node (node (node (lf 1089541) (lf 118761216065672) (lf 3490145) (lf 1089541)) (node (lf 10134659219) (lf 1777753) (lf 137997836312584) (lf 10134659219)) (node (lf 11611234443) (lf 197919140266084) (lf 1130517865746268182) (lf 11611234443)) (node (lf 31339772698647) (lf 1112522164304265398) (lf 138005219033192) (lf 31339772698647))) (node (node (lf 11074117765) (lf 8707854107422429315212) (lf 3195253) (lf 11074117765)) (node (lf 14429642899) (lf 1728715) (lf 1130522262853320712) (lf 14429642899)) (node (lf 8707655931444491223180) (lf 15906726093) (lf 1130538757541249062) (lf 8707655931444491223180)) (node (lf 466999) (lf 3129454) (lf 9076861041537218084932) (lf 466999))) (node (node (lf 13355786375) (lf 1744981) (lf 1425454) (lf 13355786375)) (node (lf 5973155849) (lf 1925351) (lf 1130533258238197772) (lf 5973155849)) (node (lf 7010555477762724118670) (lf 1958097) (lf 1130534360702631992) (lf 7010555477762724118670)) (node (lf 1548469) (lf 3211559) (lf 1548469) (lf 1548469))) (node (node (lf 1155085) (lf 48934106587207) (lf 116559775957036) (lf 1155085)) (node (lf 125355869642884) (lf 1892455) (lf 1130485979774369812) (lf 125355869642884)) (node (lf 101716973740181) (lf 7852433461) (lf 1130537660177088582) (lf 101716973740181)) (node (lf 14430036103) (lf 3293509) (lf 14430036103) (lf 14430036103)))) (node (node (node (lf 4630585349) (lf 128656552321162) (lf 3195235) (lf 4630585349)) (node (lf 945853788350218387) (lf 14564384981) (lf 138005084799003) (lf 945853788350218387)) (node (lf 1417261) (lf 24160051302) (lf 1130534358420930582) (lf 1417261)) (node (lf 11437512781245968695318) (lf 2023609) (lf 1130538762238869612) (lf 11437512781245968695318))) (node (node (lf 1006706695) (lf 5436399631) (lf 3252619) (lf 1006706695)) (node (lf 14429905047) (lf 14832804045) (lf 1130537656016338952) (lf 14429905047)) (node (lf 1433647) (lf 15906676909) (lf 1130517867491098672) (lf 1433647)) (node (lf 172626681348122) (lf 3318163) (lf 1108015258624950376) (lf 172626681348122))) (node (node (lf 11208417415) (lf 48933972254741) (lf 1736788) (lf 11208417415)) (node (lf 1237135) (lf 7315726437) (lf 1130494775464869902) (lf 1237135)) (node (lf 1450033) (lf 1941681) (lf 1130517868833275972) (lf 1450033)) (node (lf 1564847) (lf 3178801) (lf 1564847) (lf 1564847))) (node (node (lf 11610988677) (lf 65426781003847) (lf 112162266251316) (lf 11610988677)) (node (lf 1324114368627269638) (lf 7047274535) (lf 1130512368053829652) (lf 1324114368627269638)) (node (lf 101716973625493) (lf 16443416757) (lf 1130533262801600592) (lf 101716973625493)) (node (lf 13356277897) (lf 3260743) (lf 13356277897) (lf 13356277897))))))
set_option maxRecDepth 524288 in
private def p13190 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10cc32185aa863f04f42d3802d08150bbe17780e90bae07a209ec077027a16e40ff82030b6e16ec119866e827b16f42d681f104f60a44230406f85ea03e2001c0030b620c7c2e0813d0b5201bc12185b88327015431540b385ea03da037c203000616c418f85c1027a16a4013c2410b75000e00185be804304ac07b400385fe064c2de813d0b52012400185ab004e16bc01880b30b6a0fcc2db82f501ee04ac2d3806f004219842d680910c5902ce09e85a9000616ac01385af05fe01241dd85c305c20c7421083ef01fe0524059402785fe012401382e507fe17dc08f831b08420fbc07f813f02cd0ffe17f8438832704f42d48205041a16e411f85ba8007064c2dc8003040a16f20c9c0030b7a08342dd813d020708fc2d440b386b21702001c02f000619842d64003805e197c2d880030b72015c0ff82030cda16fa001c02f0cbe16c41848673081a1004213840307b60ffc0c983fd079a09ec09e85a901b2169c0018195037a060c2df864f0b85000e03780470166040c001813f02ce047c03c4673819e16d232dc051047104f609e865b0ce3082c2db465b827a102c102820d0b7216fc2dd82fd0ce104f62df813d0b7a19cc2d583f30b6e014432d467380a2190a09ec2f705fe04f42d84671805a10d42d3466f844a1172336c5bb0b6e0b8c17f831d0846176c224865d8c56169a015c02b03d203ac12b865c8c170bfc3054239806201aa119c233055a08e231cc3ef07ee17d4009863887ef0c2402783ef07ee03fa324c34106c9105e1718649089105560aa84168cd707740d7440d809a1032334c4230599199e2e782cc8ccb09a4057417d8446181a025c04b02f9198e21183168c17182c2e9425984b20c72329c2e30c41027e053809e8c9f0b8418e4449804a112231dc2eb03d118d62e781e488330b8c208432182da027a18fc05508310b3619082cd063d18b60be800707ad183610e80748c17182c30245e38c0a0b8c01485e28ba70124327444f85fe03fa224c2250c0d11161708320886b089401285d2885706541cb4419829e105e187810e879f0bfc1e7441185fe194a207c2ff0c190c1e17f830688170144035419d809e06721f3c419082d0f2e1f383ca880310442004325886a0c921f2c44907c910262278408879b11141e6432588560c92153c40f054d102620482a687cb102c15341bf87ca06fa2fac04f0c6917ae02f85f486df0eb41b745e180be1782089c0630225053617f862f020104f602a814d021d04de09b81c30279110e1ca83aa886700a421943fb85fa18ec2f5862087ab0bf4310842108860f541fd862d02011986029806a8cbf0154035465d82e602ba32dc03300d5196602a863e87b70f9c1ed463b87aa0fec080863b03e5195e02a86428c1b17e40a2860c8cab002c0474653828a183a1f9c0290c0a173c21942598052108c210844508860fcc1fd81e703d207cc12c840584360a9c2028282860f18bc18345e183521782219c2e3086505f617f817c888306541c5442987960f9c214831e881b09ec0f94405880a1104206465183421762327c2ff0c651936171864b85f20c6a31fc3130c7d19262e7862087930f241e5461f8c3e0f2a323c2bf04d910b6222842c888f0bac1318378824b04941748229066909ce223816283630e540d8426f84de0aac139441f809e107a322c3950521190e017806a8c5700b40354447888e0f520bec197020105de0be817703a5107e318841f060d0cd61918334833b06740e38635083f18ac20043f7827e023a169c445083e0b4a1dfc3bf07ed10ee221843a8c8301c4047461780860c1e18386168c7f068c088463d803e07a231dc2750c730654061411d823a074a31bc01f052518d618481008c67050c07f4631860a09e40f9462f87920f6a316c0b103e518ae20883d88c530b7c18e4627828a03fa149c2eb04ba07a2148c29105620a4a312c24d051d10ce12f81e8838306740e043c987ce10a418c41c7860a0a040f941b388220f220d8c1b1038e06ca1e7c1990202182c18f41c185fe012c080419388660f3a0c7c1930382063a2ecc0630bb1188e01b80f48c430bf418e40fb85ea03ea0d5c1db0355187e1f384288c3b02b40c6408580e2021230dc3fd086f111421b4619822e005230bc1990201185602781f28c270c3c16d461187de0f1221fc42507c310fc1f0460f8636183607f860b87de1082223c44307bd0dae16d83ad06d60af21e0c44707821054164460988860fea303c2e303cd1816171831c8bff17fc1644603857e07ac118460186660eca2ffc1e3077b105c20c83ec877700c41798327830203e2003c007077a0eea10fc327043d17f616583b70bf7113420945f985f20c7a2fbc2e501d117d60d081108be70dfc1d545f1807602ba2f7c03b0bdb099c05745eb888610822f4c0970185179e01e80148873179c18e43bf877e10e22f3c3d10845179620883f687a311141e845e38b9e07a22f0c3130221177e05580a50029177615f826a82270c54089442f887e10ba2edc44507e5176618a8110880f171c20a43e3880e10641f145d787ee10441e945d58002174e17181e70ba30c742e7c3f3088a108a2e6c1150271172e0f0841d8b8e0faa1f7c44307a90f0e1e183ee87730ee420e82d287bb10d41ee45c9849a09b22e3c449088d1136227844c8b8b078c226844f07d1) (ReplayFast.packedGroup 6 0x6fe0a282730bad06ae17c8434834b06ec0c6419f808a07ca0cbc2fb0639064e11481e6830f10c42f281e68307010c2eb4175828e058a0b4c04f0821055619b833d05b5054e2e583b282a30b141ca80bf051d053e05b80bd0029052e04080dc827b0adc159828e80e701cc15e410d8626043202dc05b0215048617880f681ff04140d540eb867e0ce416d40e986ee0ec204ac16b0319021e20e83b280770934146402780b60052011c34b076d00761c483b4800f0c2407f4003800e021c0138345000616942ce802b0b62010c01d85af003a025402e8069078e0f141e883ef01d2008c32085a70b7e0bfc17285f7089e0404075812102d2052c1ee81be8047000c2d28027000e00ac2d88043007616bc00e8069078e0f4409e85a7004616fa09ec0e9000e025402e864081d3000c2d28027000e00ac2d88043007616bc00e8069078a0fbc09f844f0b7d02562dc8027000e00ac2d880030b4a00ec2d780430c6616fa01dc095004e00ec2dc830d03f20a8c07485ab0cda170c00185a5004e001c01585b10b7e0b8417f80390b7a0c7421185db0c6e16dc17a80f902fe189a074c095007616e4013830d03f2000c2d280d30b7a0a1c0c9403b807616fa049c2630c7500ee003809301be00ea049c007012605fc21c4093800e024c2d680e90871043e13185e281d3025400185a5004e001c01585b1008600e404b80f905ba0fea049c0030b4a009c003802b0b62010c06285ab0072024a04ac0030b4a009c003802b0b62010c004805d00b216e42d685bf01d2024e07c82dd07a900ae02d8154800f000c2d285a9007e001c2db801f00d206cc213802b0b6216fc17f8604807716ec2da40078076169c06c800681130bfc18e403b805616c400185a50b7e0bfc2d485c1078a0fbc01f81010366109c01d80890b6900ee01585b105fe001c01d81970b5a0c7404b82e505c216bc2e181870bd9022601585b1000616942d485bf05fe17040d9842701120c72003c0030b4a16ac0038428812300dc07b40078b56000c2d283fd00061694062800681130b7417282e10b5e170c01e8326800f16a42df80030b4a006c01f802b0b6201a41e283ef089e06d417f82970202001c2dc8027061a16b40308035850e07e2003c01b007e01a41e28609078e07cc044800701220254049819f07c60a0a015c02b0b7d00b61b481708057000c2d28027061e00ac2d5802d0bd610a2016c0030b4a00b4015c0030b4a053c2d985a9004e0c3c01f859f027a017c04b810f0222054c0a881a1034a074c2da81830b5e0074172803500d20f1c2ed83d1005605d407585b70b8605cc2f74183807206140ec80f4827b000c2d285a9007e16b409e8183043e005c00e801f0b5e01bc2db421f800616942d4803f029e16cc03483c707a2087c2d7802301b2169a10fc0030b4a16a401f814f00d20f1c2ed85ad027a060c2e182e1004e0c3c01c80f501f20bd42db81e904ae02bc0ec8011021e03642e641838b860b840b98267078e0f4410f80eb0305087e001821f0b49099e00185a500d2087e00e818381d216ba09ec5ad0006169409e8183019616d209ec5a9029e16cc33685af006a087c09e40358006169401a85a700460f4c0d985c0827b000c2d2801d015e095c13380d90b6e04f42d3466d80720bcc0c380f8843f009c18780110132043c0888153074a06ba011c2e5004507be17a803d03dd01ce039821e8cbf01a432ec1b3084e0b32319c2fd003a0b941e445bb8b5a000c06585a4829f009c0a7830f0b52043c03185b9047e0d6c2dd45c1803200fc034442981a216d212cc09702fe02ba013c4290b8216b400185a5004e00fc12c40278006169401385a70c5b006403445c18006169401385a70032010403484298b8216fc17c8428882f109c0d9806887930f24034425981be16a2013c4170006169431685a9007e01a431685a904b216e42e085bf05f206cc21386050b6e07ec013462d81b210e62d580030b4a031421c41498292113a20bc2590b72000c2d2801d003e16bc2db82f503f60d9409584168c4f035c2da42598006169412c85b70c4e16ec10380d90b7a034c2d54627847a170212cc62701b216ac2df82e30006169402285c105f2167406282588c4f16fc2e082f90c2210cc06c85aa8c23176c21186048baf0c0c31342ed82fe03e20bac17505da03aa21fc16b035d10e606f85ac882f000c2d28017003a03dc2d744038606010c0a483ff80d2184407f402d805a16b21fec0d30b79064e06285ac81d3000c2d280cb018a16d40bf85aa80ab0c54087402d818a16aa001c02d000608142dc400380060bf42df40038b7e000c2d983fd01d2015402885b10b5218bc2e940e987fa064c016820d041616ec2db831b01d210842d883ef009e08fc07f85a9027e19020c9c02d032608342dd41938b4e00b4102820b0b7216dc20b85be8247014403883f681d310d40c985a68047008c09180e887fb00b4171867087b70bcc07c431f80aa08e2177c16b03b606ba154c163087e0b32081c2a9051d00ce0188660805b16f400185b30206005c0198031005e00b42db85af0b56169c12f813d82460bba081c661020616e402b813d0cb9040e18f85bd0b5a09ec2d48047000616cc2df82fd03e6100c1ed81030c6616c2081c5ad04f616a402385bf05fa07cc1fe85db00aa040c2dd82090b6e)) (q (ReplayFast.packedGroup 6 0x15942b382df0c52108c2d883a30ad116c6191854986ce0b4a2a0c5270a9614de027830684b300c42b082e3060a0abc15c83bb04d2163418b84230842176c3048093009a140c12c85188a3f12ec1b084ac85db00e4176451d81ae1502066c0cd0a21143e2d0866d0a1108c615d82af046204c4117450d83a2071407a80f905e204e2278c2f5051214bc33f80b289c30aec15782dd045208d223cc5610746050a20bc4bd095607440e58159095a051423c4401875a0c4431d43f781b213fa1ecc5530a96156408784fa806b0abc15c8097006a19921cbc01f02f90a261d783ad0bd906a62aa80030b360b3421185db0c6e032c2c4806d0a39065e1d184be80db0a2403640fb873a165a036c3ad062606a41cb404180da14b41d38535074214dc0bd8423084e176c0d983d904ae0102036c3af05760ad4157806d0a6e0dac17985350cce18da036c2e3003e0eb417d819707e6108c27c85db02fe0f6414982570b6214d2020c01f012613e401c817f015e025c286804100d1018603081fd0a590186313830d0a6617e421183cd019a034c28684f9012e01840bf85e701f60364036811f098e006403c43d985c618f20e0c2ff008614ec171831d003e105a058c4e10842182417a82ff008604041d782bb056a0abc06f850f038202c42a4819f06d614f2038c31b0c3e09ca02cc60909e2136410381fb00e2162c2ba83f7081a016428f43038a5e010c2a185930bae0f642008303040e07ec2c38571081a1a0428d4157875e07440e5815709da0d4411f830d0ae11a0629780430a8607440e581590b26175c12183d909da06cc02c862d0c82135233fc627061a164c08f8043037e150a33ec0d70b0d19ee1108085806e04ac04243fb8112109c06b81b307f6170402c84ea8cf3035c06885028cef006400d84c48ceb01641fd462f81aa129a30bc5310bd2000a2f7c0d70a59138e317861683e7010c210860903e609d41ad8557048617bc271467385fe193a338c01905be064a337c3590a6519ae065851c8c7f161c2ed86368c770a141cb400782c60f7c1f083ef084a001c18c82e10a6918ce1d786328c7314ac027856c8c670c341a84627875e0eb417a82da85cf0b9c12e822303c911161d783ad088a0b6c17b830d0c0a17e42b346258b3219342b2444585e20bcc30e82ff088a14d230ec6290c9e166a30ac3a30add174e1f785d30a66090c294460f8a5a15042e984ea82870b8c1708568809301240a185ac8bf705fc31145ad85fe183a184c1810b5908a609580b2830f0c2430a4125845200940c381248b7b16f41da45f78596104c20a841b089a171c1e183b5076207841c18371036a0eaa0d2c1d703490fee02783fa8bdf016431c45ed862a0b6a0a3c14708ad16f62de84528bd3010c1e745e5854a085a0b6c00d02da029c1be410d83ae043204fc251013d17761d1818c874b0bc41a14191874a06422e5c1d707c610e40c6409f82da027a2e4c0b304e10f4e0ea83d28b8707340e181908b7f11ac0b084668b7b0f9c16543d1836e116a007c00f07a116c61798380834f069c2de400b801616c22dec09b06db0db40b843dd83b20f72055c2c103b201fc05545bb858a18922dcc039026516de1c6839101d50dae188836a8b6b0d041df408f8026004404745b386ea0b4a2d8c009011d16760ee859c8863092421845af81fe0adc301406f807a01ba2d6c03707b516ae0c680390315024606c80908b530ac407343c5823601f430640ff83d6177205dc0bb01fd03ce05480f3031d0ede1e283b68b4f075c08680ad01210df60c485a501ed0dee0b5837d06f6041a08ec3af02390a7e126829f057e07ac13440b5817602d400a41118222017c0ab43d5875a0f52088c15b02ae0c3c088414b8586075c0a5411383ba044a20ec37f0839167e1bf82c10b3d02462d28091031116960c482f30319167e05682a10b91167616280bf01cd09ae15c82af04d50426084815c82df094c1c6837b02dd0f260bc81d282270e5405f81ae821b0b041e4410b821a044c085805f0521113e0db81e0826f0d0409b43c5878a115208cc3af0232074a223c1d501de0df40c543dd81060f721b7c08d06dd052e054814a86bf0924324433f82760d7c09940db83aa0cfc077813a80e7036c04180728873028c0548014886307ac1194429816609ba20ec1d70c390ff60e681c303150dbe045801482df05bc1b742b38566024a1f1c16d00290f7616180dc87ab05bc0e943d383a6046416d43d18026030a1c9c2bf07250f2605680dc878b0f0c0f043bf83b2020c09c4021806e00821c9c1d5015a020c06e410785b60e3c08381ac86e70dcc169438f871e0e4c16d434f82d619aa1a6c34d069e0b6a1b4c2ff0c5106961bf81a4857b0b0415e41c785f218a20bdc2e1032d05260218148800f013c00340938052024a026c04d038d00b60bd802c816700f405940fb807a03ea055c0ab01b906960b580ad03490af6056837f04d90a6626982bc83d30b242fd83b4804f05640ad8071004d026617e82e30c42007c21184210bb618240f48299033d00b604c802c867b010c227433985c6174431b405380a617a219bc04308210c9e17083c885cb08843034131806e04c216ec03d05050ace1df844682630bc409880f6850704b40904273808601a2133c32701f205fc136405580c6015210fc63f051d) (q (ReplayFast.packedGroup 6 0x157c2be804d006a15fc178803301d60a241b5853f05ee0c3429581590b0a16040a2864d084207d41f7847d071203f201ac04d0abe15f41718329006a16040e384230bb6064c268812b06c900d602683ad075e00a42b6830d05b603c4077857d008e153c03b85830abe0b3421184210bb6024c280803505fe0bec295858500c6178428b80cb0c8612d201ac5830abe176c04985010afa0b8c15782b9006a0e742bd826904ba0794240832b0b6500d62a7857d0b06157c171858506ce00d42ec852b060e0ee419585d4806b072c0e781ad035e018c01a4047805215b42be80770b06157c17180c70a56176432881950346145c2c2836705f603e42c0802b09d2011c18b8421084e10ec0d9838b04fa15ec1028509096903e617d836705c60c8c0e382d30845031e03b85830abe031c2be82e303360222063c57d05fe0b8c07d850080ef00a42b6857d0abe0ebc15d83ad056a0abc179866d05120dac16d850105ee01dc050c3a702b501de2c2852b05c6153c27183f3096a08142bd404d8abe00a42b6857d05c608c403b84d1013215fc0c985db084601342c182f305120da4295404d8abe0b8c1b8804c81330ebc1d240778afa00dc07b82f30b0604c42bf855f05c608c4026c04d00ee0e742c2407782f60d9c17d842100ee11d419583b880ef0cb41dc404d8b06157c15782b90af609a412e8487066611da025c2e301260acc2ed82cf0cc500ce1d782f1025a0d0a014c029009613f401980d9099900ce01480330abe013429d83590131013603b8029009613f433680390066057c286817f0ac6050c2b181f1041e084c1ce856b0cae1502025c0330052157c025856506a60262025c0290ac60b7c17e8033063610841f780a103e20eb4107821300960b54179804d0ad6031c29385f5054610aa063c0a10cb201b41ec80c70a250136014856305be0bf4019855f06361084091810f0a4e00ac11f84e4809700cc0f882130062083c014856305be0bf418d84210c1207140e780f9009615ac0268513021e048c293830f0bd61772091c60907de17d41c48186821f157c04cc23d0acd012e0f88033073a083a014c04b013200a4050803304620abc15c812305e609c40ab82fd041a043c2c1420d82fa173c32941578afa16541118263090d048e02582e9013200a4019812305fa0c6c2f1842304be098c2ed817d0419048e02582e906520264014803303e20ebc0e883ad038a15f411181e704260fc41fa8031085e03dc08f83350b260d64309813902ae048c297404b813200cc025857d05fa178c12f8263041b15ec1d1858282d3162409882988097012c04c8169041a164409884d4841b02840e282af00ee03720b4c2fd086a02641d182fd021e03262cd813109b5026601981f10426032404c803302d219b42be857f0b060bac17e861d0337108c2ed819301b213420c9c025032505a6336858305d600e4141853f0afa05a41a9858082d305a418f852a819302640cd80c8833f08f42cc419b806607c41098225007201ac02880d9047e130a0cbc62b09ad0326019823108b9012e019804a813300cc11881f10a02051c0648099090e0ea4281821104ba0eec28540c98066140412b80c90a09051e111822501a3141c09884c481930bf406484350989032617181310a0e088c31a8628813300cc11885010192026428183a3006607c40e281cf031a03e401882128193071415781cf05720bc417985a50a0e142c1388223090e0ddc23f409980660a5c025c1f1041d00ce02580d105fa051c3368033013218141f98421094e182401882fd033500ce0a3804b0cda13f401980c90a2500ce0a3804b0cda13f401980d30961051e06882fd009607c40a18197063a1084304840d0a260a5c0a3419b881a198427b419781a2012c04c82fd032e097425f80330c0a148421086090819065e068814300960a5c15c82af04d207c410a803305fa0a5c0f882b505720a34245827904f609dc29084990c9e108c2ed81e504360f9422883b481a3012c14b81f1056a0abc15c856301a209a42ca825d042a00cc146851b04f6122a068c04b052e07c41d682f30cda09ac1c0818101a208520adc18104d60e0207dc5d10125034606880330a3503460678552809703440ad819701f6067c2b08551093a0b8417e864f084610842ed83ef0c12024c0cd8503096e012c32b852c8097013c025814d030e14640ca827500a5067e106819701f60b840ad80d1073a12842b5855b0982194c21184210bb618240cd40fb81a203ec2c3419781a2065c2c385950736165a0cbc19705c611e20cbc15b01a2188421184210bb618240cb83a30ab2127c2b4819b041a12fa0cdc2fd003e18f4065819f03ce092c20241978b1e0e642c6415b875203441cf858e81a307c4068815b0b0e096410a415b8752034618281f10bce03442c382e3062e1084304804d0a32051e019821481a30d5c0688363028e154c1c181f1056a072c0e782b90a360a540d78281033612120a3c0df0b26150c0e881cb09da056c0a340d18bce0c141228605084610842ed860901a2126c10684af003e067c303827f0436102420982c681a30c1430284230bb60344106835d0bda181421182e3097616c40cb45ed860a181421381b3008a142600f806881a30d741ab8599041a12f433880d109b2036428445e78ac61584182835d06ae) (ReplayFast.packedGroup 6 0xd442b34033832a00a40008067002e09141188219080215ac1c482a3091100c6000802b002e0e5c2ed842306d2181417c866e805700a400083af075a00cc2b28591003e00c42cc830d05b60bcc2cd802b0a620bfc0218326806f0bfc038402b80660eb41d780290062166418682db05e6166c0008565003e164401584ef007e01a41e381b30bb6109c31b817b0b12000c1d081a8806300cc00b8245068a0d940198565002e00a42c882f900020104298828905e6166c19c858900c6176418a80550062089426b8037025603d40fc8173050e0a14177817f0095010601980170062159411284d70b220b8c000801f048a08c40218403082213bc0428544806700c40148001002e091411883ad02620bc4019809901d60a241868041044a135426c84c9098e0b8c19b404180520bc41448017048a08c401980010ac601e429d85270086103a018c029002e091411881d1039600c42b2807905e200cc1a282890a7605640238526806300a40008017048a08c41d6801f006216441788033013203ac144854305ee0c342978593006b051401340318002007c0338029002e091410c82e30c0e176c21180310c960282018c2e30062022429840318052000414482f30b3605ec00183a100da19ac2aa40298002019c00b8245042500060148001096600c401a806b005201442738017005209041ac8574806b00a42ae8571006214f418f85290c16102c2734001802e00d403b8001097612c409880a10356128a000c057000201e40508041032d012e02581468083000403c820501420b8c00b84490bb6108c02b831705fe010429840a1802e0ebc1d6813105e20b6c17b830d086a136203cc3af075a15942b382f1061a0b6a000c017048a08c4000856505e200cc04c82890a76047c29381450551000617c801705c6081418b84230bb6112403c84330002032433680d080f30aec15a82af057205a2000c2f9002e0b8c18b84230bb6112402b824504620a4c000819702620bc40198289099210642634077806a005c1228231075e07441d681cb0b22158c09882f10066135414482db0a860894297830d0b260564023c14508f500d6012803480830a2417985d9062a07e422182b50572194410f4035806a005c12283af075a12e425e84b105be0c3411182db05e612fc0208629084610842ed843b02fa0b9c0f28001096e0dcc1688047095616b409f8632808f0c342ec8063032a07e413a828507161302020c4b905f613041ce8218806b005c01284b909620be401a84ad0082128c06384488083005c1228231010a09042524035802e0d14194824502be0d92012c0570471005e0148035002e00940238570804b005c014857101e2005c01a80250aa6080433e4025806a005c2a180250b26158c05080770b2a14bc02185d707ae080431f402586ae00d200bc035004a005c1ab8566802f009401a80170052010410183570979005e0128035002e00a4020c3570ae9005e0128035002e0b7c03c80a10082168407b853305fe03ba07bc5d90346168c17d80ef867208042c54041875e0c341a8813f00ee0104049c0430b5901e601a8201004a00d404982ff05f619a42ed80790aa214b42c780cb0bc21462049c0170126031e2ed80ee812701e41ab858a80f318dc06b80f6804b00d40128079018e024c07884ad0a72080428e40f78a9615442ac84330cda13ea078c363006903be16f86628127031c03c82f9002e0b7c07784230842176c1f780f1014201dc07b84b1097e064c04984a301f2129a07bc0a10bb6005c16f80f70292149c29a81930126131c27c80f9825617ea07bc017068a176c07d80a105be03e407e80f7067903f629384df0326017432084c681f70b7c0e881cb027e057419e85270326007c263867b0c0d03e616f853501f204fc19e40a1875a0bcc33680a081f315a4279819300ba190426d40f7827e0be4191839f0bb60b7c2a4856b09ea064c02e864109b903c625680770382148a077c629002d031e17c801705be00a42ae853d018e17440c984cf02560c24311857702fe024c27f40c785f20b7c0e281cf0c0a108c2ed8193099e04ac048862280f300a410183630a7901de15a82b9062a17640318651034607e4100828e804b00d401282010bed013609f814500aa12aa012c01705be00a42ae8125099e193421185db004a15dc04983f6804b19b427f84330c29005e014801706ba15ca002c00500f1005e1d783ad002e158c2c8813105e20d8426a828905b6150c012852f05ee0c342c98145004e011e10184b8804f010c1ff401786ae005c1b085650b320be410184bb003e08042b28589004e166c33683f30a0d009e3088292802f013401380170b32092404c40178c9a108c2ed8017008e007c10184ba808f005c03b80f705e6166c149804680ef07141578039006e037200bc1210132005c172404d8aca159c29d82f10512149c2078043040612c2013c0270c4a0bc41448444804f009c1ae8544804f108c2ed80270b3204c426c80250402162c21982930a1d009e17c83af05760eb415a82af004e0c441b580eb05e6166c10184bb0672011e1008588804f10841f7804703a20eb40e282b503960ae402a83150bb2018c14480eb01e207e409c8027040202e4147404786ba14c41018145067a12ea01ac029075e074415d83ad056a072c15782310ada)))) (q (q (ReplayFast.packedGroup 6 0x1400180190af6000403781730c4e0bd405982af05720604176858304da14040f7826109c215f41708649061a0c3c185856d0c72001c2c240198042007c00d80190cda001433c862e803f006c000806f0032060433684fb003e00861048000803f034c257401b800a000403780190302154433682090cf212da00cc0010166001400c82f505da0abc15c826d07ba07ba00cc0050002082400d8001016600640f7822d03a20714115813902be08841048005023e189c00f851f097e0b8417b864f0756108c185842d066a12f200fc001016600640f7822d03a20714115813903f6001431382f7003e00842c684d30c9e109c0d980cb0b82146406f84ea804300043138005003207ec0f7822d045602cc0e881c50272035c00fc5510a9a155400f83aa80330014000862705ee01bc0b98257041207ec00c84af0aa615442ac854d05c20114003855b06160c4c2ab85250ce6103c21085390c1207cc2068510803f0bdc18583130aae14940e381f30199006600081fb0412071403781cf031a029c0028627003e0c2c18980210452006401284bf096e12cc25e84ab05c2033c12184a90cea1292012c31301ae032c2c6856f0a5a134c28c82e107f50066002801880430004313801f06260c2c1048021060612e2010c0010412189c00f8313061607ec01082cd08420fbc01285290aea060c29e402588420fbc00080250a8e148c12180b0804b000431382f70842011421381b307de00142e980250a6618b402c40258bae17ba010c4b3095a12f4255804f081d007e000806f000a17ca00dc5530033161c06b84b8800b000410380030afa000c1d1858305c20ea4001854f0002189c03780b3038a073c1b8818d03fa09942b681ef09c200142c0830f061614ac29b8584800b0d141af40038002001410580010032000c03781cf08390066001800500020bd415782b9077600a2001c245000202cc17a83af075a07bc2708003002f184c1af4003848a00040f784e101660d7c00081ef000a082c01080b300060d042c4400380020bd4002820b0c4e0c2c0f780210166117c00180190cda0bb41d54003800200140ff81ef004202cc130801707760d042b985550a62107c00140198682141a00bc3410b35001e1b386310c360de2002c0210002001c00b80050ae213c416e8590800b005c00082f5000a0bb40378181000e008431382f70166047c1d783ad003215cc2bb84ff05ba0b8400d853d006e0c6429484250c260f842ba816302ea031409f84e70a2a068402d401980020bd41448017000a0184000801705ea0a2415a82af075e0aec1b58021008600aa00bc001000e0084059811f0c4e12ec25982dd061a12b425c84bd009a0aa2002c0070002189c17a83af05760ad40e582af039e005c00284b3095e0a241b5830d095606b42608199082d00160038021000202cc08f862705ea0ebc1d6801f062a184c2b985710aea04c426785f90032108c21383cd03660014034401f802e001c000801f09e215c200fc017000e0084000862705ee007c0988025099e14f42a685290032009c02183cf028a15e41858574804b000431382f705ea0ebc15d82b503960abc0e7836b061a06b401283d10a72155c01a8524803f0004059811f0c4e15cc2a28531061a010c0df8598802f001c010800105ea0ebc15d82b5055e0b742b984bb0aaa0a241b586170b21001e122800103e2007c00b80450002001c1d783ad05ea184c01080330079005e1d78001075a0bd400386130061001e000800703e2008412280b30b220d0400b403d847a164a003c0070062008402280338cba01a400c80330262067a019c23d09b1001e01080010c4e0c2c0038045006614c409880250cbd00ce00080450c4e0c2c010802b80561974139402b80020bd400d80250262000c28383cf05da1552012c00105ea006433b82ed0079001e000862706160d1401082f700de05cc059811f05ea125c25684ab0982013c1e784af03020bb425f84a706ce05ec17080070846050421b82d306f2096c11d8325054d008612280010c4e0ca4010802b004a00cc2598001065200ac17a86270042009425c82df008e07c402084ab007e0c2c260819d01be12a2020c001065200ac12282f5075e0eb40204047895a12e412283af075a129402484ab0083184c1b24025800200ac313802500820c3c32d804709ce15c429e852905be0122023c041000200ac32d862706160c3c17b823f09be13d4276804f05be0c6c21083ef0c12082c318860e80830ca4015824506c900fe2598031847a12f2015c245000213840f7806f04520432010c329048a000403782f5075e0aec15a82af00ce008401884e103de085c015836b0be500f626a84c709ba17a42654031848a0004313803100670c341b2403180ce091410b402b80020bd401e82af0572099a014c2ed04d900860008329048a02cc0e882a503de13841df401f89c2005e2f281ee8003005c122800100ce00a400f831500c607e41518218803f00ac0148001002e008400f82df006214ec29380430126104409f86330acd00c600b802b000200a400f83970bb6108c22240218056000400b8021003f158c297801f05d2088c02181e707f20f2c03440218056000400b824504620ebc16f80310a4e0bfc02183690126108409f83ef020200cc11384cd0042021416a84e50292) (ReplayFast.packedGroup 6 0x4600c80328013116c0db844f02a60fb419483e70066009c1db82cb068a09140b38364800b0d1c1a482d2800300140048461053600cc0f484150712171c0f48383002217fc1d8800706e206d424181d703ba05ac1a78013012a16ac0c580b50002046c2df400980220024019841b0786005c0f0401383aa07740dd816b012a16ac0c58119088e00041c7806d069d0046002846105360b2420a85c703d20e1c1c285ff003e1804195832f07720f7c031816280131184002c009000a004401781b708e1004600280090b3e004c0f083eb0b8e0fa422683b5070600b41b883b0800b00ac00480050022005c017c007053a11ca015c24d0542054200bc1b908fd004e0dc801280230e540ed81d70376005c0b5816f0056004408e82db017200c42d280f3002a062c08d8000805b167c1508078802706dc24a4009848e002401682cb082a106c2e383c30c02004a016c0bf0b7a0b2c1c1841b0786000c0f081b5069e1162015c1bb05dd00060c280008053073402340278012118200bc1db004d00160028009002e11aa002c2470009006e0dc8006800b001403082cb08360f0c001844f0922002c24940198826113401140058012018c002841b078601c4227848f0b7a000c0f081dd017e0e0c00c848c802f01a42334013889e1192008c105018206c2005c1bb00990026004859f049a0a8c0a8800b070601bc2dd400b876a11541e1844f000611ba004c2c5054607640168009072a16740ee8151017e004c155864500ba004400d80dd001600e408a80290276057c0154009805a0a8c0048017010e0fac2e383b106e201e200bc02d005e0e0c1da845108a611542e383e707860ecc16581e3065209140af8365002e0e44151804b034e038401d404b86ca005c16281d901ce072409c813500e607bc145820e801300b41518009005a0e0c1c883b508a2114c22a85c707ce0f0c1d982cb03c60ca4122815f06ca005c16281d901ca00ec0e6836d02720954039403b83b2074c08c811506a100b6025859d007600b2025c04b072a0152025c05500770e0c1da845507860f440f0402d854600ec07082a30076012c00981d9005900ee00982c503b2039c148813d007607240fb801101ba01d421c400980260b140ec80e501be0a4401d828f00ba0ae4129801102e203740e981150011015602782a303b2039406f829100760174008808501b900ee1558102805f01941ee8083058a00bc01d80ab014a01fc040403b8106019401783dd00ee025c035402f805e019416283dd0106052c051807f01ce072430681f7087100be032805507ba020c151803b07ba0a8c0418077012e00bc03f4077858a020202ac0650b3a0b141ee80830586052c051807f0092039c0e480770c1a015421c403b8156029403f803a80cb01941ee8083007e0d042188008810f000c22c407b843a177a032c0e500ca0f74051808680cb039406f816f058a0f7404182a300f501561518291051a042c02a82b700ca0cec11a8209046d021e0a583dd0106076402e861900020d0409d40858152076402e81f50c320f5400080eb027501ee148828d07220ae41cf807b039a111c1e9407b83b20cfc000c001079101de0e480da805b00b406e82ad00ee03b419f81cd0322009203bc0bd029e186403a402d809e02f402580bf03b202a421c861900ea0aec0bb81d302f200b409d85b70755012e03d804a80d701ac03f401b8556095400d402f8be200bc10a404983be0122037c0ab058209340ec80b7017a053c30c807b067e01bc1ed82688013002404780768103039c0e4808303b20d0419f85b500de0202035c5f10072020c1a0806b01030d8c119407f817a037c0a786190c1901e60de83aa809701fc0a74029822a076402585cd0266037401482ab00f20e541b6407985460a3a03bc655015d004603d80768013004400480ae80ef01fc00a405b84a2016a038c2cb080e1802036c117016901160f582a5008900fe0b2803e801b052c0eb816b0376025405d800d08720dbc1e2406b810604da033c09b00cd01a601181610b89019e02f80c280c7091c030c34b0bf9016e05280fe80b30dfc14f405587220e3416d4053858a053c073405180fa020400a402b865200aa027c255016e028c190404d82d6044a01dc2c50075012e06c85b9015d01261b780e6808f043405681d70b4e049c0c4404584920862020c35902b900c60dd8040805300040144013858a00c2006c00d0025005e0e280168087075c048404183b60dea01fc1150b69001e00382c8807b0a74164403781d2112c01ac3c3000500ce14d82c88063095405b828e8027004c00885ca8057021c0f14029825204bc0e9402785ae06ec0b582d905aa041a012c1cd03860622010c29d0536122a00fc3c10765005e0e88016803702bc06e4019836a10fa00bc0010269001e1de81e0800b091c165400383720782000c3ad075e000405982f50c4e000c00280190af6001c2a7801b04ae07bc270853f0afa005c00f81ff01ae12d200fc52b0ada18e420f840f0b0a0c2c2c0401b8032000c2be80190006001c2a780050af6006c33680d50a01006e00c80030002189c17b85830c9e000c00c80010c4e01bc0b980050af6160c17081c5000e073c0c6854f0846108421b860906f20d9c2c28311062615b42958639019e05340c38517032a09d40298216800f)) (q (ReplayFast.packedGroup 4 0x16ba005c00100160e4c006400b800200340b98009029600440b98009001a004c00781df004205cc004800d03be0dfc009800f0376016400a800b0186017c00b80b303da02b415e85c3049e0d340ae4017815a09ba00ac1730012003400983a9001f06941bf8015029601641b7800e802b0afc12880a700160074138400f857e0dfc0ef800f01ce02b41588016801f077c1bf814b001e0064059801d07fa002c00a805f008100660ef82bf03ae0434056802907aa038c138801f004a0adc1ad822e8027004c006817300120dfc00c814b06de0ea40054019802600340b9800903be0064010c0e705620ea415e401982e60024006837f002606ec0ef8111003202b421485c280330ea4009c173001200340d282bf06fe077c056814b0052004c0c781110166006200ec0b304ca063a00cc5a904e10046008836e801b00040b98009001a00642308021003a0b22006c16b03be075c006811d0061004e0eb808b011a10e4009401d803a104a00fc07d02960594141815506aa007a012c1df03ae052c2d3802902da0dbc024806702b90076226801c803f0364021802502120f8a00ec01d08b500660ef804f02960dbc1e28052802f17240c7401387c60df2008c0df013d002e04f80a7013a191a004c4570012002c03484630022009a005c00b08c2) (q (ReplayFast.packedGroup 2 0x2f42ef8646800b0024000803f001e06e41db800307d211341da830107060fb41f3803d07d6171c005801b08d20a5c0a983b106620dc41ba83ab000a10f422081bc801b022c1e24009800200340088009006e11b2008c009004600d422a400f8536006a006c249008a07ac152805b041e015c028860300f6) (ReplayFast.packedGroup 1 0x100161162000c001001206e4002800d00060fa41f583ed089a171c1f383b50706001c1d88033052e0dc423085bb049a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13190 : (runProg 5 (evenMask 217) (s13190,get4 s13190 0) p13190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h20 h36 h56 h64 h72 h76 h80 h84 h103 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z3985 u8 8) u20 20) u72 72) u84 84)
  have u81 := (R (R (R (R Z3986 u8 8) u20 20) u72 72) u84 84)
  have u33 := (R (R (R (R Z3987 u8 8) u20 20) u72 72) u84 84)
  have u97 := (R (R (R (R Z3988 u8 8) u20 20) u72 72) u84 84)
  have u100 := (R (R (R (R (R Z4789 u8 8) u20 20) u36 36) u72 72) u84 84)
  have u39 := (R (R (R (R (R Z4791 u8 8) u20 20) u72 72) u84 84) u103 103)
  have u120 := (R (R (R (R (R Z4795 u8 8) u20 20) u56 56) u72 72) u84 84)
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u32 := (R (R (R (R (R Z4788 u8 8) u20 20) u72 72) u84 84) u96 96)
  have u48 := (R (R (R (R (R Z4794 u8 8) u20 20) u72 72) u84 84) u112 112)
  have u62 := (R (R (R (R (R Z4797 u8 8) u20 20) u72 72) u84 84) u126 126)
  have u63 := (R (R (R (R (R Z4798 u8 8) u20 20) u72 72) u84 84) u127 127)
  have u79 := (R (R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96) u112 112)
  have u78 := (R (R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96) u112 112)
  have u30 := (R u62 (R u32 (R u29 Z1504 29) 32) 62)
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u46 := (R u62 (R u48 (R u45 Z2332 45) 48) 62)
  have u47 := (R u48 (R u45 (R u39 Z2384 39) 45) 48)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have good : Claims4 f s13190 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u100 Z1849 100),Z3649,(R u1 Z3 1)⟩,⟨(R u78 Z291 78),Z2209,(R (R Z5345 u20 20) u84 84),(R u78 Z291 78)⟩,⟨(R (R Z960 u17 17) u20 20),(R u49 Z2586 49),Z6204,(R (R Z960 u17 17) u20 20)⟩,⟨Z1348,(R Z2997 u126 126),Z6616,Z1348⟩⟩,⟨⟨(R u1 Z40 1),Z1924,Z3793,(R u1 Z40 1)⟩,⟨Z459,(R u124 Z2271 124),Z5946,Z459⟩,⟨Z1101,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z6284,Z1101⟩,⟨Z1394,(R u124 Z3088 124),Z6692,Z1394⟩⟩,⟨⟨(R u1 Z90 1),(R u39 Z1987 39),Z3861,(R u1 Z90 1)⟩,⟨Z558,(R u109 (R u78 Z2362 78) 109),Z6024,Z558⟩,⟨Z1149,(R u120 Z2776 120),Z6468,Z1149⟩,⟨(R u93 Z1485 93),Z3331,Z7844,(R u93 Z1485 93)⟩⟩,⟨⟨(R u65 Z129 65),Z2152,(R (R (R (R Z4793 u8 8) u20 20) u72 72) u84 84),(R u65 Z129 65)⟩,⟨(R u80 (R u79 Z756 79) 80),(R u49 Z2524 49),Z6124,(R u80 (R u79 Z756 79) 80)⟩,⟨(R u32 Z1203 32),(R u120 Z2882 120),Z6544,(R u32 Z1203 32)⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),Z3547,(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u100 Z1857 100),Z3733,(R u65 Z19 65)⟩,⟨(R u39 Z316 39),Z2225,(R (R Z5384 u20 20) u84 84),(R u39 Z316 39)⟩,⟨Z981,(R u49 Z2591 49),Z6220,Z981⟩,⟨Z1354,(R u63 Z3018 63),Z6636,Z1354⟩⟩,⟨⟨(R u1 Z44 1),Z1943,Z3800,(R u1 Z44 1)⟩,⟨(R u78 Z502 78),(R u109 Z2313 109),Z5968,(R u78 Z502 78)⟩,⟨Z1128,Z2734,Z6416,Z1128⟩,⟨Z1406,(R u128 (R u124 Z3097 124) 128),Z7165,Z1406⟩⟩,⟨⟨(R u1 Z100 1),(R u120 (R u100 Z2068 100) 120),Z3875,(R u1 Z100 1)⟩,⟨(R u12 Z569 12),(R (R u48 (R (R (R Z2458 u16 16) u46 46) u47 47) 48) u64 64),Z6056,(R u12 Z569 12)⟩,⟨Z1167,(R u63 (R u39 Z2804 39) 63),Z6488,Z1167⟩,⟨(R u93 Z1490 93),Z3357,(R u93 Z1490 93),(R u93 Z1490 93)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z2183,(R (R Z4806 u8 8) u72 72),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R (R Z906 u17 17) u20 20),(R u49 Z2528 49),Z6140,(R (R Z906 u17 17) u20 20)⟩,⟨(R u29 Z1255 29),(R u113 Z2928 113),Z6560,(R u29 Z1255 29)⟩,⟨(R (R Z1736 u33 33) u36 36),Z3614,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u100 Z1866 100),Z3756,(R u65 Z25 65)⟩,⟨(R u1 Z408 1),Z2239,Z5512,(R u1 Z408 1)⟩,⟨(R (R Z986 u81 81) u84 84),(R u113 Z2615 113),Z6252,(R (R Z986 u81 81) u84 84)⟩,⟨Z1358,(R u124 Z3033 124),(R Z6656 u116 116),Z1358⟩⟩,⟨⟨(R u65 Z64 65),Z1972,Z3816,(R u65 Z64 65)⟩,⟨(R u12 Z522 12),(R u109 Z2318 109),Z5992,(R u12 Z522 12)⟩,⟨Z1140,(R u62 Z2752 62),Z6432,Z1140⟩,⟨Z1410,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),Z7625,Z1410⟩⟩,⟨⟨(R u65 Z115 65),(R u109 Z2116 109),Z3882,(R u65 Z115 65)⟩,⟨(R u12 Z579 12),(R u49 Z2499 49),Z6072,(R u12 Z579 12)⟩,⟨Z1187,(R (R Z2839 u103 103) u127 127),Z6508,Z1187⟩,⟨(R u93 Z1497 93),Z3489,(R u93 Z1497 93),(R u93 Z1497 93)⟩⟩,⟨⟨(R u65 Z221 65),Z2187,(R (R Z4840 u8 8) u72 72),(R u65 Z221 65)⟩,⟨Z928,(R u113 Z2555 113),Z6156,Z928⟩,⟨(R Z1304 u81 81),Z2946,(R Z6580 u116 116),(R Z1304 u81 81)⟩,⟨Z1765,Z3632,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u100 Z1870 100) u116 116),Z3763,(R u1 Z36 1)⟩,⟨(R u65 Z440 65),(R u12 Z2246 12),Z5890,(R u65 Z440 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z2650 u20 20) u56 56) u60 60),Z6268,(R u93 Z1077 93)⟩,⟨Z1369,(R u128 (R u124 Z3079 124) 128),Z6676,Z1369⟩⟩,⟨⟨(R u65 Z69 65),Z1976,Z3848,(R u65 Z69 65)⟩,⟨Z554,(R u109 Z2323 109),(R Z6008 u116 116),Z554⟩,⟨Z1145,(R u120 Z2764 120),Z6452,Z1145⟩,⟨(R u32 (R u12 Z1425 12) 32),Z3318,Z7789,(R u32 (R u12 Z1425 12) 32)⟩⟩,⟨⟨(R u65 Z125 65),Z2145,(R (R (R (R Z4786 u8 8) u20 20) u72 72) u84 84),(R u65 Z125 65)⟩,⟨(R u80 (R u78 Z708 78) 80),(R u113 Z2512 113),Z6088,(R u80 (R u78 Z708 78) 80)⟩,⟨Z1196,(R u128 (R u120 Z2875 120) 128),Z6524,Z1196⟩,⟨(R u93 (R u78 Z1534 78) 93),Z3505,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z2197,(R (R Z5328 u20 20) u84 84),(R (R Z268 u8 8) u14 14)⟩,⟨(R (R Z933 u81 81) u84 84),(R u49 Z2576 49),Z6184,(R (R Z933 u81 81) u84 84)⟩,⟨Z1341,(R Z2970 u60 60),Z6596,Z1341⟩,⟨(R (R Z1817 u97 97) u103 103),Z3641,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u100 Z1851 100),Z3651,(R u1 Z5 1)⟩,⟨(R u78 Z293 78),(R Z2212 u47 47),(R (R Z5354 u20 20) u84 84),(R u78 Z293 78)⟩,⟨(R Z962 u17 17),(R u49 Z2588 49),Z6208,(R Z962 u17 17)⟩,⟨Z1349,Z2999,Z6620,Z1349⟩⟩,⟨⟨(R u1 Z41 1),Z1936,Z3794,(R u1 Z41 1)⟩,⟨(R u78 Z491 78),(R u124 (R u100 Z2276 100) 124),Z5956,(R u78 Z491 78)⟩,⟨Z1107,(R u49 Z2682 49),Z6404,Z1107⟩,⟨Z1395,(R u128 (R u124 Z3090 124) 128),Z6696,Z1395⟩⟩,⟨⟨(R u1 Z91 1),(R u39 Z1996 39),Z3866,(R u1 Z91 1)⟩,⟨(R Z562 u76 76),(R u109 (R u78 Z2364 78) 109),Z6032,(R Z562 u76 76)⟩,⟨Z1154,(R Z2785 u126 126),(R Z6472 u116 116),Z1154⟩,⟨(R u93 Z1486 93),Z3339,Z7846,(R u93 Z1486 93)⟩⟩,⟨⟨(R u65 Z130 65),Z2156,(R (R Z4800 u8 8) u72 72),(R u65 Z130 65)⟩,⟨(R u80 (R u79 Z757 79) 80),(R u49 Z2525 49),Z6128,(R u80 (R u79 Z757 79) 80)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R u128 (R u120 Z2886 120) 128),(R Z6548 u116 116),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),Z3578,(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u100 Z1859 100),Z3735,(R u65 Z20 65)⟩,⟨(R u79 Z340 79),Z2229,(R (R Z5397 u20 20) u84 84),(R u79 Z340 79)⟩,⟨(R (R Z983 u81 81) u84 84),(R u113 Z2612 113),Z6224,(R (R Z983 u81 81) u84 84)⟩,⟨Z1355,(R Z3023 u60 60),Z6640,Z1355⟩⟩,⟨⟨(R u1 Z45 1),Z1962,Z3806,(R u1 Z45 1)⟩,⟨(R u78 Z503 78),(R u109 Z2314 109),Z5980,(R u78 Z503 78)⟩,⟨Z1133,(R u62 Z2742 62),Z6420,Z1133⟩,⟨Z1407,(R u124 (R Z3102 u116 116) 124),Z7285,Z1407⟩⟩,⟨⟨(R u1 Z102 1),(R u45 Z2084 45),Z3879,(R u1 Z102 1)⟩,⟨(R u12 Z573 12),(R (R u48 (R (R (R Z2459 u16 16) u46 46) u47 47) 48) u64 64),Z6060,(R u12 Z573 12)⟩,⟨(R Z1172 u31 31),(R u63 (R u39 Z2807 39) 63),Z6496,(R Z1172 u31 31)⟩,⟨(R u93 Z1492 93),Z3359,(R u93 Z1492 93),(R u93 Z1492 93)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z2184,(R (R Z4817 u8 8) u72 72),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R Z907 u17 17) u20 20),(R u49 Z2530 49),Z6144,(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1281 93),(R u113 Z2933 113),Z6564,(R u93 Z1281 93)⟩,⟨(R u100 Z1749 100),Z3615,(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u100 Z1867 100) u116 116),Z3758,(R u65 Z28 65)⟩,⟨(R u1 Z414 1),Z2240,Z5523,(R u1 Z414 1)⟩,⟨(R Z988 u81 81),(R u113 Z2616 113),Z6256,(R Z988 u81 81)⟩,⟨Z1359,(R u124 Z3034 124),(R Z6660 u116 116),Z1359⟩⟩,⟨⟨(R u65 Z65 65),Z1973,Z3823,(R u65 Z65 65)⟩,⟨(R Z538 u15 15),(R u109 Z2319 109),Z5996,(R Z538 u15 15)⟩,⟨Z1142,(R u62 Z2754 62),Z6436,Z1142⟩,⟨Z1411,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),Z7680,Z1411⟩⟩,⟨⟨(R u65 Z116 65),(R u109 Z2121 109),Z3885,(R u65 Z116 65)⟩,⟨(R u12 Z580 12),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6076,(R u12 Z580 12)⟩,⟨Z1192,(R u128 (R u120 Z2868 120) 128),(R Z6512 u116 116),Z1192⟩,⟨(R u93 (R Z1499 u77 77) 93),Z3495,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩⟩,⟨⟨(R u65 Z227 65),Z2188,(R (R Z4869 u8 8) u72 72),(R u65 Z227 65)⟩,⟨Z929,(R u113 Z2557 113),Z6160,Z929⟩,⟨Z1307,(R u62 Z2952 62),Z6584,Z1307⟩,⟨(R (R Z1789 u33 33) u36 36),Z3633,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u45 (R u39 Z1873 39) 45),Z3764,(R u1 Z37 1)⟩,⟨(R u65 Z446 65),(R u48 (R u12 Z2249 12) 48),Z5910,(R u65 Z446 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z2651 u20 20) u36 36) u56 56),(R Z6272 u116 116),(R u93 Z1082 93)⟩,⟨Z1370,(R u124 Z3081 124),Z6680,Z1370⟩⟩,⟨⟨(R u65 Z70 65),(R u39 Z1978 39),Z3850,(R u65 Z70 65)⟩,⟨(R u79 Z555 79),(R u109 Z2325 109),Z6012,(R u79 Z555 79)⟩,⟨Z1146,Z2770,Z6456,Z1146⟩,⟨(R u124 Z1443 124),Z3319,Z7810,(R u124 Z1443 124)⟩⟩,⟨⟨(R u65 Z126 65),Z2146,(R (R (R (R Z4787 u8 8) u20 20) u72 72) u84 84),(R u65 Z126 65)⟩,⟨(R u80 (R u78 Z712 78) 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6092,(R u80 (R u78 Z712 78) 80)⟩,⟨Z1198,(R u120 Z2876 120),Z6528,Z1198⟩,⟨(R u93 Z1590 93),Z3506,(R u93 Z1590 93),(R u93 Z1590 93)⟩⟩,⟨⟨(R u78 Z281 78),Z2198,(R (R Z5331 u20 20) u84 84),(R u78 Z281 78)⟩,⟨(R Z934 u81 81),(R u49 Z2577 49),Z6192,(R Z934 u81 81)⟩,⟨Z1343,(R u124 Z2976 124),Z6604,Z1343⟩,⟨(R u100 Z1845 100),Z3642,(R u100 Z1845 100),(R u100 Z1845 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u100 Z1853 100),Z3719,(R u1 Z8 1)⟩,⟨(R Z296 u72 72),Z2223,(R (R Z5357 u20 20) u84 84),(R Z296 u72 72)⟩,⟨Z979,(R u49 Z2589 49),(R Z6212 u116 116),Z979⟩,⟨Z1350,(R u63 Z3011 63),Z6624,Z1350⟩⟩,⟨⟨(R u1 Z42 1),Z1937,Z3795,(R u1 Z42 1)⟩,⟨(R u78 Z492 78),(R u124 (R u100 Z2282 100) 124),Z5960,(R u78 Z492 78)⟩,⟨Z1111,(R Z2705 u61 61),Z6408,Z1111⟩,⟨Z1400,(R u128 (R u124 Z3091 124) 128),Z6876,Z1400⟩⟩,⟨⟨(R u1 Z92 1),Z2030,Z3868,(R u1 Z92 1)⟩,⟨(R u12 Z567 12),(R u109 (R u79 Z2421 79) 109),Z6036,(R u12 Z567 12)⟩,⟨Z1155,Z2787,Z6476,Z1155⟩,⟨(R u93 Z1488 93),Z3351,(R u93 Z1488 93),(R u93 Z1488 93)⟩⟩,⟨⟨Z139,Z2177,(R (R Z4801 u8 8) u72 72),Z139⟩,⟨(R u80 (R u79 Z758 79) 80),(R u49 Z2526 49),Z6132,(R u80 (R u79 Z758 79) 80)⟩,⟨(R u120 Z1231 120),(R u120 (R Z2889 u116 116) 120),Z6552,(R u120 Z1231 120)⟩,⟨(R (R Z1733 u33 33) u36 36),Z3594,(R (R Z1733 u33 33) u36 36),(R (R Z1733 u33 33) u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u100 Z1862 100),Z3737,(R u65 Z21 65)⟩,⟨(R u79 Z343 79),Z2237,Z5418,(R u79 Z343 79)⟩,⟨(R (R Z984 u81 81) u84 84),(R u113 Z2613 113),Z6244,(R (R Z984 u81 81) u84 84)⟩,⟨Z1356,(R u124 Z3028 124),Z6644,Z1356⟩⟩,⟨⟨(R u65 Z62 65),Z1963,Z3811,(R u65 Z62 65)⟩,⟨(R u78 Z504 78),(R u109 Z2315 109),Z5984,(R u78 Z504 78)⟩,⟨Z1134,(R u62 Z2743 62),Z6424,Z1134⟩,⟨Z1408,(R u109 (R u93 Z3150 93) 109),Z7390,Z1408⟩⟩,⟨⟨(R u1 Z103 1),(R u109 Z2110 109),Z3880,(R u1 Z103 1)⟩,⟨(R u12 Z574 12),(R u49 Z2490 49),Z6064,(R u12 Z574 12)⟩,⟨Z1180,(R u120 Z2817 120),Z6500,Z1180⟩,⟨(R u93 Z1493 93),Z3373,(R u93 Z1493 93),(R u93 Z1493 93)⟩⟩,⟨⟨Z194,Z2185,(R (R Z4819 u8 8) u72 72),Z194⟩,⟨Z926,(R u49 Z2531 49),(R Z6148 u116 116),Z926⟩,⟨(R u93 Z1286 93),(R u113 Z2934 113),Z6572,(R u93 Z1286 93)⟩,⟨Z1755,Z3618,Z1755,Z1755⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R u100 Z1868 100) u116 116),Z3759,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u1 Z415 1),Z2241,Z5589,(R u1 Z415 1)⟩,⟨(R u93 Z1070 93),(R u113 Z2617 113),Z6260,(R u93 Z1070 93)⟩,⟨Z1360,(R u124 Z3035 124),(R Z6664 u116 116),Z1360⟩⟩,⟨⟨(R u65 Z66 65),Z1974,Z3830,(R u65 Z66 65)⟩,⟨(R u79 Z550 79),(R u109 Z2320 109),Z6000,(R u79 Z550 79)⟩,⟨Z1143,(R Z2757 u56 56),Z6440,Z1143⟩,⟨Z1413,(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),Z7725,Z1413⟩⟩,⟨⟨(R u65 Z117 65),(R u109 Z2122 109),Z3886,(R u65 Z117 65)⟩,⟨(R u12 Z581 12),(R u113 Z2506 113),(R Z6080 u116 116),(R u12 Z581 12)⟩,⟨Z1193,(R u120 Z2870 120),Z6516,Z1193⟩,⟨(R u93 Z1531 93),Z3498,(R u93 Z1531 93),(R u93 Z1531 93)⟩⟩,⟨⟨(R Z244 u77 77),Z2189,(R (R Z5318 u20 20) u84 84),(R Z244 u77 77)⟩,⟨(R (R Z930 u81 81) u84 84),(R u113 Z2558 113),Z6164,(R (R Z930 u81 81) u84 84)⟩,⟨Z1322,(R u62 Z2953 62),Z6588,Z1322⟩,⟨(R u100 Z1799 100),Z3635,(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u109 Z1906 109),Z3765,(R u1 Z38 1)⟩,⟨(R u65 Z447 65),(R u48 (R u12 Z2255 12) 48),Z5926,(R u65 Z447 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z2652 u20 20) u36 36) u60 60),Z6276,(R u93 Z1083 93)⟩,⟨Z1380,(R u128 (R u124 Z3084 124) 128),Z6681,Z1380⟩⟩,⟨⟨(R u65 Z71 65),(R u39 Z1983 39),Z3852,(R u65 Z71 65)⟩,⟨(R u79 Z556 79),(R u109 (R Z2328 u77 77) 109),Z6016,(R u79 Z556 79)⟩,⟨Z1147,(R u120 Z2772 120),Z6460,Z1147⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),Z3320,Z7825,(R (R (R Z1460 u76 76) u84 84) u96 96)⟩⟩,⟨⟨(R u65 Z127 65),Z2150,(R (R (R (R Z4790 u8 8) u20 20) u72 72) u84 84),(R u65 Z127 65)⟩,⟨(R u78 (R Z722 u77 77) 78),Z2522,Z6096,(R u78 (R Z722 u77 77) 78)⟩,⟨Z1200,(R u128 (R u120 Z2880 120) 128),Z6536,Z1200⟩,⟨(R u93 (R u79 Z1591 79) 93),Z3540,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩⟩,⟨⟨(R u78 Z282 78),Z2199,(R (R Z5334 u20 20) u84 84),(R u78 Z282 78)⟩,⟨(R (R Z958 u17 17) u20 20),(R u49 Z2578 49),Z6196,(R (R Z958 u17 17) u20 20)⟩,⟨Z1345,(R u124 Z2987 124),(R Z6608 u116 116),Z1345⟩,⟨(R u100 Z1846 100),Z3644,(R u100 Z1846 100),(R u100 Z1846 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u100 Z1855 100),Z3722,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z300,Z2224,(R (R Z5383 u20 20) u84 84),Z300⟩,⟨Z980,(R u49 Z2590 49),Z6216,Z980⟩,⟨Z1353,(R u63 Z3016 63),(R Z6632 u116 116),Z1353⟩⟩,⟨⟨(R u1 Z43 1),Z1940,Z3799,(R u1 Z43 1)⟩,⟨Z495,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z5964,Z495⟩,⟨Z1127,(R u113 Z2719 113),Z6412,Z1127⟩,⟨Z1402,(R u124 Z3094 124),Z7029,Z1402⟩⟩,⟨⟨(R u1 Z99 1),(R u48 (R u39 Z2032 39) 48),Z3874,(R u1 Z99 1)⟩,⟨(R u12 Z568 12),(R u48 (R (R (R Z2457 u16 16) u46 46) u47 47) 48),Z6052,(R u12 Z568 12)⟩,⟨Z1158,(R u63 (R u39 Z2801 39) 63),Z6480,Z1158⟩,⟨(R u93 Z1489 93),Z3352,(R u93 Z1489 93),(R u93 Z1489 93)⟩⟩,⟨⟨Z141,Z2182,(R (R Z4804 u8 8) u72 72),Z141⟩,⟨(R u79 (R Z776 u77 77) 79),(R u49 Z2527 49),Z6136,(R u79 (R Z776 u77 77) 79)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R u49 Z2895 49),Z6556,(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R (R Z1735 u33 33) u36 36),Z3613,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R u100 Z1865 100) u116 116),Z3738,(R u65 Z24 65)⟩,⟨(R (R Z349 u72 72) u103 103),Z2238,Z5419,(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z985 u81 81) u84 84),(R u113 Z2614 113),Z6248,(R (R Z985 u81 81) u84 84)⟩,⟨Z1357,(R u124 Z3029 124),Z6648,Z1357⟩⟩,⟨⟨(R u65 Z63 65),Z1971,Z3813,(R u65 Z63 65)⟩,⟨(R Z509 u76 76),(R u109 Z2316 109),Z5988,(R Z509 u76 76)⟩,⟨Z1139,(R u62 Z2751 62),(R Z6428 u116 116),Z1139⟩,⟨Z1409,(R u109 (R u93 Z3151 93) 109),Z7559,Z1409⟩⟩,⟨⟨(R u1 Z104 1),(R u109 Z2115 109),Z3881,(R u1 Z104 1)⟩,⟨(R u12 Z575 12),(R u49 Z2496 49),Z6068,(R u12 Z575 12)⟩,⟨Z1181,(R u120 Z2820 120),Z6504,Z1181⟩,⟨(R u93 Z1495 93),Z3427,(R u93 Z1495 93),(R u93 Z1495 93)⟩⟩,⟨⟨(R u1 Z195 1),Z2186,(R (R Z4826 u8 8) u72 72),(R u1 Z195 1)⟩,⟨Z927,(R u49 Z2532 49),Z6152,Z927⟩,⟨(R u93 Z1287 93),Z2942,Z6576,(R u93 Z1287 93)⟩,⟨(R Z1763 u97 97),Z3619,(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩⟩,⟨⟨⟨Z35,(R (R u100 Z1869 100) u116 116),Z3762,Z35⟩,⟨(R u65 Z434 65),Z2242,Z5874,(R u65 Z434 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z2649 u36 36) u56 56) u60 60),Z6264,(R u93 Z1076 93)⟩,⟨Z1368,(R Z3051 u127 127),(R Z6668 u116 116),Z1368⟩⟩,⟨⟨(R u65 Z67 65),Z1975,Z3843,(R u65 Z67 65)⟩,⟨(R u79 Z551 79),(R u109 Z2322 109),Z6004,(R u79 Z551 79)⟩,⟨Z1144,(R u120 Z2763 120),Z6444,Z1144⟩,⟨(R u32 (R u12 Z1419 12) 32),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),Z7761,(R u32 (R u12 Z1419 12) 32)⟩⟩,⟨⟨(R u65 Z118 65),Z2136,(R (R (R (R Z4785 u8 8) u20 20) u72 72) u84 84),(R u65 Z118 65)⟩,⟨(R u12 Z585 12),(R u113 Z2511 113),Z6084,(R u12 Z585 12)⟩,⟨Z1195,(R u128 (R u120 Z2874 120) 128),Z6520,Z1195⟩,⟨(R u93 (R u78 Z1532 78) 93),Z3500,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩⟩,⟨⟨Z247,Z2191,(R (R Z5320 u20 20) u84 84),Z247⟩,⟨(R (R Z932 u81 81) u84 84),Z2575,Z6172,(R (R Z932 u81 81) u84 84)⟩,⟨Z1336,(R u62 Z2965 62),Z6592,Z1336⟩,⟨(R u100 Z1800 100),Z3639,(R u100 Z1800 100),(R u100 Z1800 100)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1920 u97 97) u103 103),Z3767,(R u1 Z39 1)⟩,⟨(R Z455 u77 77),(R u100 Z2270 100),Z5942,(R Z455 u77 77)⟩,⟨Z1095,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z6280,Z1095⟩,⟨(R Z1383 u31 31),(R u128 (R u124 Z3085 124) 128),Z6684,(R Z1383 u31 31)⟩⟩,⟨⟨(R u1 Z89 1),(R u39 Z1984 39),Z3854,(R u1 Z89 1)⟩,⟨(R u79 Z557 79),(R u109 Z2360 109),Z6020,(R u79 Z557 79)⟩,⟨Z1148,(R u120 Z2773 120),Z6464,Z1148⟩,⟨(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61),Z3326,(R Z7835 u116 116),(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z128 65),Z2151,(R (R (R (R Z4792 u8 8) u20 20) u72 72) u84 84),(R u65 Z128 65)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u49 Z2523 49),Z6120,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1201,(R u128 (R u120 Z2881 120) 128),Z6540,Z1201⟩,⟨(R u93 (R u79 Z1593 79) 93),Z3545,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩⟩,⟨⟨(R u78 Z290 78),Z2203,(R (R Z5343 u20 20) u84 84),(R u78 Z290 78)⟩,⟨(R (R Z959 u17 17) u20 20),(R u49 Z2579 49),Z6200,(R (R Z959 u17 17) u20 20)⟩,⟨Z1347,(R u124 Z2988 124),Z6612,Z1347⟩,⟨(R u100 Z1848 100),Z3647,(R u100 Z1848 100),(R u100 Z1848 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13190 ok13190)
