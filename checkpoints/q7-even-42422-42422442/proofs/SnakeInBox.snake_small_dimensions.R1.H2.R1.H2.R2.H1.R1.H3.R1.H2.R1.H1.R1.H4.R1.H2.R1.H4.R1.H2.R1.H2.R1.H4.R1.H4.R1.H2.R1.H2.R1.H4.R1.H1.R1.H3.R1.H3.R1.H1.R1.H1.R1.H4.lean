import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s27481 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 90117) (lf 90117)) (node (lf 131403384971407) (lf 9371909846634584522782) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097464460) (lf 1062934734143586324) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856946281) (lf 882806692101259286) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 13422362691) (lf 1155085) (lf 1155085)) (node (lf 9002839869819446395028) (lf 8855446056262632734764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825608356753915930) (lf 138004280049768) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440148023) (lf 1062950678941237296) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 2080563219) (lf 15033172008) (lf 2080563219) (lf 2080563219)) (node (lf 16980091061) (lf 9298239982621621616704) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 6493929528659879837704) (lf 1876069) (lf 1876069)) (node (lf 14020088513050138345532) (lf 9076870070726705397868) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15436529798) (lf 138551887888456) (lf 15436529798) (lf 15436529798)) (node (lf 12027664485213765386246) (lf 1130511267736879112) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906726059) (lf 9076861010750892507148) (lf 15906726059) (lf 15906726059)) (lf 3227913))) (node (node (node (lf 4630585349) (lf 3211625) (lf 4630585349) (lf 4630585349)) (node (lf 11216124826914795126824) (lf 1008911876090232872) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 62128917192781) (lf 1044920335768289302) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107185) (lf 828759099465662500) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1215988393071165446) (lf 1116999920575774750) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12282388631) (lf 8855355985369596788782) (lf 12282388631) (lf 12282388631)) (node (lf 1810525) (lf 1130534361507938372) (lf 1810525) (lf 1810525)) (node (lf 136905775308983) (lf 9076861030542101807152) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963870386419851410) (lf 138550008840236) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953575583) (lf 1008918473160163404) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 1062950676256882696) (lf 15906676901) (lf 15906676901)) (lf 115457101795695841518534718)) (node (node (lf 15772000427) (lf 131955757547606) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 698139315498287116) (lf 57729796874311) (lf 57729796874311)) (node (lf 110016824881924623630630956) (lf 1153029266276384782) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3490079))) (node (node (node (lf 13221798021) (lf 3195253) (lf 13221798021) (lf 13221798021)) (node (lf 3691405331) (lf 1144031961552699432) (lf 3691405331) (lf 3691405331)) (node (lf 64327135043605) (lf 1130533259848810532) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 1098979475154960420) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938911367) (lf 963880277192015939) (lf 96217938911367) (lf 96217938911367)) (node (lf 499763) (lf 1008905279020630068) (lf 499763) (lf 499763)) (node (lf 15101321431) (lf 129752774836304) (lf 15101321431) (lf 15101321431)) (node (lf 8121147497) (lf 1071984267011932264) (lf 8121147497) (lf 8121147497))) (node (node (lf 86441664369572064459407374) (lf 112162266251316) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197728441) (lf 1135024762163740756) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577847527) (lf 1153051256106614792) (lf 16577847527) (lf 16577847527)) (lf 141304358904033)) (node (node (lf 97318390292621) (lf 1008893184392364062) (lf 97318390292621) (lf 97318390292621)) (node (lf 110514274869385) (lf 1107970729880502284) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590573) (lf 1153011674492731412) (lf 139104127590573) (lf 139104127590573)) (lf 3408183))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 101716973740197) (lf 8265006130714777223212) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510272597) (lf 1130531061630828592) (lf 6510272597) (lf 6510272597)) (node (lf 112434676557187076642734132) (lf 1098968476817162276) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1543675923) (lf 112160789856286) (lf 1543675923) (lf 1543675923)) (node (lf 1466523) (lf 8855337980866691924032) (lf 1466523) (lf 1466523)) (node (lf 876645) (lf 1130534364192292972) (lf 876645) (lf 876645)) (node (lf 1121531563521933496) (lf 1044943972181082182) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88255274378863047984037892) (lf 139650191573046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 9298240000213807661152) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807751488355205353373736) (lf 8781388846397831544844) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 9482770504547611443392)) (node (node (lf 8707709974640019669132) (lf 8264961087021922041886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1107970730014720014) (lf 1679437) (lf 1679437)) (node (lf 140203907735787) (lf 1153030366190682132) (lf 140203907735787) (lf 140203907735787)) (lf 3260741)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 1450033) (lf 9298239963929923944478) (lf 1450033) (lf 1450033)) (node (lf 13624729743) (lf 140747891441684) (lf 13624729743) (lf 13624729743)) (node (lf 62129856913457) (lf 1098979474215436310) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9887797121270128132100) (lf 14362001443) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 65424633258007) (lf 9372026947921477763116) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056413) (lf 138005085356148) (lf 2056413) (lf 2056413)) (node (lf 69826975031351) (lf 7305793455477668479024) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5838921751) (lf 17046683688) (lf 5838921751) (lf 5838921751)) (node (lf 4362592311) (lf 9298077857433082495048) (lf 4362592311) (lf 4362592311)) (node (lf 7047258149) (lf 1153003977105915912) (lf 7047258149) (lf 7047258149)) (node (lf 139104664527069) (lf 1153056760375722092) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 57727112224777) (lf 123158993305676) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503794375) (lf 137997836746760) (lf 15503794375) (lf 15503794375)) (node (lf 1941613) (lf 828743704826249230) (lf 1941613) (lf 1941613)) (lf 3244301))) (node (node (node (lf 2483200005) (lf 3359083) (lf 2483200005) (lf 2483200005)) (node (lf 11879702701) (lf 1080973869248479272) (lf 11879702701) (lf 11879702701)) (node (lf 1513271052884082760) (lf 1130500274499485732) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 141303419347177) (lf 8560081973902582349860) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10671480971) (lf 918841537910636588) (lf 10671480971) (lf 10671480971)) (node (lf 16577388695) (lf 9150593962542034059310) (lf 16577388695) (lf 16577388695)) (node (lf 6241820749) (lf 1130538759554515012) (lf 6241820749) (lf 6241820749)) (node (lf 140204310323383) (lf 107764488208452) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 188437) (lf 105564793733166) (lf 188437) (lf 188437)) (node (lf 17114325175) (lf 1144026463994544204) (lf 17114325175) (lf 17114325175)) (node (lf 9003074085041038983332) (lf 882780299124572168) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 9445881521099734106334)) (node (node (lf 1417261) (lf 131956428636256) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 1130500272888872972) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873101) (lf 6493929535256949604372) (lf 132507057873101) (lf 132507057873101)) (lf 3326245))) (node (node (node (lf 1543577607) (lf 3162487) (lf 1543577607) (lf 1543577607)) (node (lf 16308936883) (lf 1144037459110920232) (lf 16308936883) (lf 16308936883)) (node (lf 5839052823) (lf 1130538757407031332) (lf 5839052823) (lf 5839052823)) (node (lf 2007157) (lf 8560172045895129923620) (lf 2007157) (lf 2007157))) (node (node (lf 9597722761) (lf 112163272949836) (lf 9597722761) (lf 9597722761)) (node (lf 417835) (lf 8265105214304626065460) (lf 417835) (lf 417835)) (node (lf 17114587351) (lf 134150821412944) (lf 17114587351) (lf 17114587351)) (node (lf 136905775554793) (lf 1099008063799459948) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1581215) (lf 131953475846196) (lf 1581215) (lf 1581215)) (node (lf 17248559289) (lf 1144037459110920276) (lf 17248559289) (lf 17248559289)) (node (lf 2023655) (lf 6051198665889813790732) (lf 2023655) (lf 2023655)) (lf 141304224751841)) (node (node (lf 130303739125901) (lf 8855211861385427648542) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514207752328) (lf 698140415144149006) (lf 110514207752328) (lf 110514207752328)) (node (lf 9298240007368016167084) (lf 1153018271562596372) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3506491))) (node (node (node (lf 2751537159) (lf 3359103) (lf 2751537159) (lf 2751537159)) (node (lf 134702322573461) (lf 7896107278036934131756) (lf 134702322573461) (lf 134702322573461)) (node (lf 991319) (lf 1098975076504469552) (lf 991319) (lf 991319)) (node (lf 139104933028069) (lf 8781695104366632828964) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 131951999451166) (lf 12013723795) (lf 12013723795)) (node (lf 2056347) (lf 9150503900445091135552) (lf 2056347) (lf 2056347)) (node (lf 942115) (lf 140754334613612) (lf 942115) (lf 942115)) (node (lf 1024123) (lf 1062977062656868432) (lf 1024123) (lf 1024123))) (node (node (lf 125906229502117) (lf 117660629778496) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 9372081032898448162936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789388489) (lf 792710505600253964) (lf 132506789388489) (lf 132506789388489)) (lf 3195139)) (node (node (lf 61026184060943) (lf 9150449838557864919070) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 792718756500865044) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114734831) (lf 9076861015148939018260) (lf 17114734831) (lf 17114734831)) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 35737416622121) (lf 918828887084204072) (lf 35737416622121) (lf 35737416622121)) (node (lf 130856783528134) (lf 792718756635082774) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129722499121) (lf 1153029266813255702) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13758472325) (lf 15033983072) (lf 13758472325) (lf 13758472325)) (node (lf 1396180759362289686) (lf 9371765740242601426990) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 2056415) (lf 1130512371275055172) (lf 2056415) (lf 2056415)) (node (lf 140204444672243) (lf 1044931877553176624) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118208171532435) (lf 105564659515436) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309039) (lf 1117002666804412488) (lf 4228309039) (lf 4228309039)) (node (lf 7852564517) (lf 828759097586614280) (lf 7852564517) (lf 7852564517)) (lf 9445872513899808129212)) (node (node (lf 1333122667527872520) (lf 139651667968076) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 14430036103) (lf 1130533257969762312) (lf 14430036103) (lf 14430036103)) (node (lf 68726792478797) (lf 828752500919402510) (lf 68726792478797) (lf 68726792478797)) (lf 3260687))) (node (node (node (lf 10000343173) (lf 3162479) (lf 10000343173) (lf 10000343173)) (node (lf 16174686383) (lf 1008918473160097832) (lf 16174686383) (lf 16174686383)) (node (lf 5839167571) (lf 1130511269615927332) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731837160) (lf 9076590807967389319204) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222791) (lf 963877534855512118) (lf 11745222791) (lf 11745222791)) (node (lf 136902151184567) (lf 9372062977818008420398) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980386013) (lf 1044943975603830854) (lf 16980386013) (lf 16980386013)) (node (lf 9372063017957968363702) (lf 140750643200068) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1302683) (lf 117659421818926) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 9150593979034708475980) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 8707754990291166740488) (lf 7047274567) (lf 7047274567)) (lf 9408965512754617893054)) (node (node (lf 59926672416781) (lf 136355548954736) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047028805) (lf 1130512367516958732) (lf 7047028805) (lf 7047028805)) (node (lf 130307900154029) (lf 6493992585651732906004) (lf 130307900154029) (lf 130307900154029)) (lf 3457325))) (node (node (node (lf 4764917767) (lf 3309943) (lf 4764917767) (lf 4764917767)) (node (lf 1089971177462849682) (lf 9371729710346070769708) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 122609976533143) (lf 138001058758704) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727597867093) (lf 8560181053094384680996) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11879440521) (lf 1117010368419266646) (lf 11879440521) (lf 11879440521)) (node (lf 1548459) (lf 7896071254737473241142) (lf 1548459) (lf 1548459)) (node (lf 17114587295) (lf 17180524571) (lf 17114587295) (lf 17114587295)) (node (lf 136905775456441) (lf 140753864425588) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 303139) (lf 105565330604086) (lf 303139) (lf 303139)) (node (lf 581699) (lf 1135043453861691476) (lf 581699) (lf 581699)) (node (lf 66528037642313) (lf 828744804203675660) (lf 66528037642313) (lf 66528037642313)) (lf 141304224555201)) (node (node (lf 103915728511117) (lf 783713202218582046) (lf 103915728511117) (lf 103915728511117)) (node (lf 127556839309448) (lf 882790748645785614) (lf 127556839309448) (lf 127556839309448)) (node (lf 9298240007367613317292) (lf 1062950677062189076) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3440961))) (node (node (node (lf 13490004101) (lf 3473791) (lf 13490004101) (lf 13490004101)) (node (lf 134702591025317) (lf 8855355984270085161004) (lf 134702591025317) (lf 134702591025317)) (node (lf 696393) (lf 140754334122032) (lf 696393) (lf 696393)) (node (lf 1135043461982863588) (lf 1153051257985663012) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3556941829) (lf 11543085096) (lf 3556941829) (lf 3556941829)) (node (lf 8389140541) (lf 1116998268757901376) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 1130538762775740532) (lf 1990885) (lf 1990885)) (node (lf 2089211) (lf 1108015258624950352) (lf 2089211) (lf 2089211))) (node (node (lf 125355869642884) (lf 138551351017536) (lf 125355869642884) (lf 125355869642884)) (node (lf 125907571875973) (lf 698136016694919176) (lf 125907571875973) (lf 125907571875973)) (node (lf 1117024664621465828) (lf 1044936278015803404) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3326211)) (node (node (lf 11142328850567662002190) (lf 9371846796239801221150) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 130305886871749) (lf 138001058529300) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485231) (lf 7305649325995941199894) (lf 140203773485231) (lf 140203773485231)) (lf 3342663)))) (node (node (node (node (lf 1089541) (lf 3260771) (lf 1089541) (lf 1089541)) (node (lf 62125695672361) (lf 1080958476085461032) (lf 62125695672361) (lf 62125695672361)) (node (lf 130856783495310) (lf 891797948437413910) (lf 130856783495310) (lf 130856783495310)) (node (lf 13577312605488242360368) (lf 1153049058022850582) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1171471) (lf 17046683715) (lf 1171471) (lf 1171471)) (node (lf 105015777091735) (lf 9371810776238875213870) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728667) (lf 1130531062973005892) (lf 1728667) (lf 1728667)) (node (lf 140204444672215) (lf 8707908134668730171440) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782210711) (lf 117659287601196) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341871) (lf 9150666034429723279432) (lf 8523341871) (lf 8523341871)) (node (lf 15638241477) (lf 1153018270757289992) (lf 15638241477) (lf 15638241477)) (lf 69826975227967)) (node (node (lf 3154468875) (lf 16643981396) (lf 3154468875) (lf 3154468875)) (node (lf 4899528773) (lf 1107970729612066824) (lf 4899528773) (lf 4899528773)) (node (lf 68727060930605) (lf 8560027918612425900046) (lf 68727060930605) (lf 68727060930605)) (lf 3359007))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 16174817457) (lf 123151745450024) (lf 16174817457) (lf 16174817457)) (node (lf 1089988771729391762) (lf 137999715794980) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153054011731804336) (lf 101166076264484) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1433743) (lf 918844280247222307) (lf 1433743) (lf 1433743)) (node (lf 136351858475188) (lf 9298023803242437673012) (lf 136351858475188) (lf 136351858475188)) (node (lf 6510338079) (lf 1130537660177088582) (lf 6510338079) (lf 6510338079)) (node (lf 9372058511608756486326) (lf 130854232637520) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10551816850382935736334) (lf 138550143057966) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702576) (lf 9298239989218691383372) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040927463) (lf 140746615816200) (lf 16040927463) (lf 16040927463)) (lf 141304359002305)) (node (node (lf 90673421184014633310388236) (lf 139654620758136) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436416009) (lf 1130531059214909452) (lf 5436416009) (lf 5436416009)) (node (lf 139104396091597) (lf 738671708118220820) (lf 139104396091597) (lf 139104396091597)) (lf 3244337))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 11363464594523139899412) (lf 7084369473998944649260) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1108007568553951382) (lf 1130512369932877872) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329169461) (lf 1153030367264423972) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1450125) (lf 95668115193886) (lf 1450125) (lf 1450125)) (node (lf 1564843) (lf 9298167919530025418806) (lf 1564843) (lf 1564843)) (node (lf 17248821471) (lf 1130537662458789992) (lf 17248821471) (lf 17248821471)) (node (lf 141303956185273) (lf 140750642348100) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 29140078370853) (lf 123157516910646) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 9150593984532266614870) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820840) (lf 7231862344203410636812) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 9482770506747171700960)) (node (node (lf 6936768500368374268044) (lf 9371729702649489375262) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679563) (lf 1130531059349127182) (lf 1679563) (lf 1679563)) (node (lf 69826572574823) (lf 882786896194338836) (lf 69826572574823) (lf 69826572574823)) (lf 3547567))) (node (node (node (lf 5033287691) (lf 13087522846) (lf 5033287691) (lf 5033287691)) (node (lf 134702322458773) (lf 1080958476085788716) (lf 134702322458773) (lf 134702322458773)) (node (lf 991305) (lf 138001998348358) (lf 991305) (lf 991305)) (node (lf 2023543) (lf 882806693846089776) (lf 2023543) (lf 2023543))) (node (node (lf 12080816274) (lf 13422362664) (lf 12080816274) (lf 12080816274)) (node (lf 12953559221) (lf 9371909865326282195008) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 828743704423596040) (lf 1892547) (lf 1892547)) (node (lf 68727329366077) (lf 8781713156148537688168) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15503646895) (lf 117661166649416) (lf 15503646895) (lf 15503646895)) (node (lf 1026930679425286276) (lf 1130500272620437512) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1117024664621449416) (lf 1044912086343876620) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3547567)) (node (node (lf 16040468655) (lf 9371864810638310735902) (lf 16040468655) (lf 16040468655)) (node (lf 130305886822541) (lf 1130512368053829652) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 1153011674626949142) (lf 16040911023) (lf 16040911023)) (lf 3211601))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 286725) (lf 286725)) (node (lf 16040583343) (lf 8855446048566051340318) (lf 16040583343) (lf 16040583343)) (node (lf 8707854107422429315212) (lf 1071941933398343700) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946257) (lf 101165136740374) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 42334217674763) (lf 13423370312) (lf 42334217674763) (lf 42334217674763)) (node (lf 9002857884217955877012) (lf 9150593961442522431532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 138004548485228) (lf 1827037) (lf 1827037)) (node (lf 69826975260759) (lf 1098979475960266800) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3691241495) (lf 16107044904) (lf 3691241495) (lf 3691241495)) (node (lf 16980091053) (lf 9372062987713613070400) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 828744803935240200) (lf 7315726437) (lf 7315726437)) (node (lf 114852565098911132447113276) (lf 1153052362329145452) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 126456052433030) (lf 139651399532616) (lf 126456052433030) (lf 126456052433030)) (node (lf 12027736542807803314182) (lf 891797947497889800) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943819) (lf 1153051256375050252) (lf 16040943819) (lf 16040943819)) (lf 3293449))) (node (node (node (lf 1409392645) (lf 3228009) (lf 1409392645) (lf 1409392645)) (node (lf 11216124835161333678124) (lf 918844280247222312) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62128917192777) (lf 140747891458070) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363561) (lf 7231916400593078714404) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1215997189164187654) (lf 107213926793256) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135801968418967) (lf 9298077843139431333934) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321749) (lf 1098986071620747332) (lf 6510321749) (lf 6510321749)) (node (lf 140204310421719) (lf 1153051258790969392) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870385950048390) (lf 139649520484396) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114341567) (lf 1080976068271833164) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 1071957875511640072) (lf 16443547845) (lf 16443547845)) (lf 141304358953199)) (node (node (lf 11745452171) (lf 136353804124246) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453641) (lf 738675560435449868) (lf 44535120453641) (lf 44535120453641)) (node (lf 110016382146554406048989228) (lf 140747018469390) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3522847))) (node (node (node (lf 7231862348606289805445) (lf 3277173) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7717969971) (lf 1080987063388209192) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726246480931749908) (lf 1071946881670430756) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880275) (lf 140749837729828) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671480967) (lf 963880284506996808) (lf 10671480967) (lf 10671480967)) (node (lf 499755) (lf 1080962874132299828) (lf 499755) (lf 499755)) (node (lf 1843423) (lf 138004547862608) (lf 1843423) (lf 1843423)) (node (lf 8121131113) (lf 1099005864776204392) (lf 8121131113) (lf 8121131113))) (node (node (lf 10671546511) (lf 12080283700) (lf 10671546511) (lf 10671546511)) (node (lf 17248559293) (lf 1144031961552699476) (lf 17248559293) (lf 17248559293)) (node (lf 16040911047) (lf 1153052355618258952) (lf 16040911047) (lf 16040911047)) (lf 141304358904001)) (node (node (lf 130304007577771) (lf 7527046288075924013086) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 1130538755796418572) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307497500845) (lf 828759098391920660) (lf 130307497500845) (lf 130307497500845)) (lf 3424567))) (node (node (node (lf 13355901063) (lf 3441021) (lf 13355901063) (lf 13355901063)) (node (lf 101716973740181) (lf 8855301941074556616748) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120885333) (lf 1062946279485440048) (lf 8120885333) (lf 8120885333)) (node (lf 139104933028083) (lf 1107975676206120996) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10134659219) (lf 10603888670) (lf 10134659219) (lf 10134659219)) (node (lf 2056371) (lf 9150485886046581620800) (lf 2056371) (lf 2056371)) (node (lf 942181) (lf 1130537662727225452) (lf 942181) (lf 942181)) (node (lf 1153058410315186360) (lf 140750776565830) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88255274414891845003001860) (lf 109964048269376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904130) (lf 9372063005305799114848) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 136905372803303) (lf 9002749775282748817420) (lf 136905372803303) (lf 136905372803303)) (lf 9482761497348356702400)) (node (node (lf 8707709976289488437388) (lf 7379562407478526738462) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710789) (lf 140754333843470) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194347) (lf 1044916484390387732) (lf 16175194347) (lf 16175194347)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 26941189365801) (lf 9298275992726942973982) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040845511) (lf 140754333892628) (lf 16040845511) (lf 16040845511)) (node (lf 62129856716849) (lf 140749837615126) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11610988683) (lf 14362001475) (lf 11610988683) (lf 11610988683)) (node (lf 1396149973036711958) (lf 9372080991117006307372) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1810587) (lf 138005219573878) (lf 1810587) (lf 1810587)) (node (lf 113039213253971786519593046) (lf 8560172052492199690288) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 47832447049751) (lf 95669054717996) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592303) (lf 963880277192114248) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 6493992579054663139336) (lf 7852630117) (lf 7852630117)) (lf 9445872513900345131228)) (node (node (lf 57727649128457) (lf 131955086458956) (lf 57727649128457) (lf 57727649128457)) (node (lf 13490512007) (lf 1044920334828765192) (lf 13490512007) (lf 13490512007)) (node (lf 68727060930667) (lf 6051207674188580175886) (lf 68727060930667) (lf 68727060930667)) (lf 3162383))) (node (node (node (lf 4630683653) (lf 3195245) (lf 4630683653) (lf 4630683653)) (node (lf 132503030849709) (lf 1117002666804314152) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513271053890756680) (lf 101166076878884) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507057856689) (lf 8707655926492527198244) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11745222795) (lf 878301994572759086) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 9298167915131978907694) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369941) (lf 140754334285892) (lf 8389369941) (lf 8389369941)) (node (lf 140204310192311) (lf 1044942878038360132) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 188425) (lf 109962840309806) (lf 188425) (lf 188425)) (node (lf 12819226783) (lf 8265105227498765598796) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 8560172030501967134728) (lf 1892455) (lf 1892455)) (lf 9445881521099734106302)) (node (node (lf 26941055131685) (lf 136354475212896) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416069) (lf 101165472776204) (lf 5436416069) (lf 5436416069)) (node (lf 132507057873069) (lf 828744804740546580) (lf 132507057873069) (lf 132507057873069)) (lf 3457321))) (node (node (node (lf 4764803079) (lf 3211639) (lf 4764803079) (lf 4764803079)) (node (lf 12282388627) (lf 1135039055815114792) (lf 12282388627) (lf 12282388627)) (node (lf 7986667543) (lf 140748495478820) (lf 7986667543) (lf 7986667543)) (node (lf 68727597867123) (lf 8781532974780047196196) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1171597) (lf 1008918473160097827) (lf 1171597) (lf 1171597)) (node (lf 94905178124558540946620442) (lf 8855446060660679245876) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14967038111) (lf 138005084799056) (lf 14967038111) (lf 14967038111)) (node (lf 136905775554745) (lf 1108015263054217324) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1843359) (lf 136351522422836) (lf 1843359) (lf 1843359)) (node (lf 17248559281) (lf 1117024657037197396) (lf 17248559281) (lf 17248559281)) (node (lf 1892551) (lf 7231790286609372577804) (lf 1892551) (lf 1892551)) (lf 141304224751809)) (node (node (lf 103915728511141) (lf 9297933719155262193694) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044945627757707400) (lf 738675560569667598) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8855504637150434525356) (lf 882806691967041556) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3350935))) (node (node (node (lf 4899282953) (lf 3383707) (lf 4899282953) (lf 4899282953)) (node (lf 103916265447589) (lf 8265042159511796252716) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510256201) (lf 1130537658700693552) (lf 6510256201) (lf 6510256201)) (node (lf 139104933028021) (lf 9076843009546522525732) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161207443) (lf 136350046027806) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150015983770) (lf 9298077853035035983936) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 1130537662861443182) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1040507) (lf 1071984262045827152) (lf 1040507) (lf 1040507))) (node (node (lf 125905692565637) (lf 123158187999296) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943859833552900) (lf 16844980251) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136904835899593) (lf 1153018271025725452) (lf 136904835899593) (lf 136904835899593)) (lf 3227907)) (node (node (lf 11142112670088899674126) (lf 9371810767442782191646) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 59929625468997) (lf 101165002088468) (lf 59929625468997) (lf 59929625468997)) (node (lf 140203907735727) (lf 1153051256911921172) (lf 140203907735727) (lf 140203907735727)) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 62125695688745) (lf 94563637493800) (lf 62125695688745) (lf 62125695688745)) (node (lf 122059348295822) (lf 138001058545686) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129454063665) (lf 1153030366324899862) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13758734477) (lf 16643981379) (lf 13758734477) (lf 13758734477)) (node (lf 1396180759832092694) (lf 7527136368864564609070) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 1826971) (lf 107762542051396) (lf 1826971) (lf 1826971)) (node (lf 136905775538391) (lf 1062946276331094064) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 118209782145171) (lf 109962706092076) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309023) (lf 1144024264971288648) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 7231916385199915925512) (lf 6778560549) (lf 6778560549)) (lf 9335178535360133824700)) (node (node (lf 10920940892388331913224) (lf 14362001492) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 8486466154191170060422) (lf 1071941932593037320) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792478765) (lf 7231862345302922264590) (lf 68726792478765) (lf 68726792478765)) (lf 3293455))) (node (node (node (lf 11074084997) (lf 3244399) (lf 11074084997) (lf 11074084997)) (node (lf 12953460909) (lf 1080976068271767592) (lf 12953460909) (lf 12953460909)) (node (lf 16309215443) (lf 891802896575283236) (lf 16309215443) (lf 16309215443)) (node (lf 9445818464107210014896) (lf 1153018272636338212) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1171591) (lf 105558753960000) (lf 1171591) (lf 1171591)) (node (lf 136902151184565) (lf 9372080992216517935150) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980353229) (lf 1130531063107223622) (lf 16980353229) (lf 16980353229)) (node (lf 9372063017957968232630) (lf 140750777417798) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1269907) (lf 123156980039726) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702576) (lf 9298167931624653324364) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986864231) (lf 1153030365385375752) (lf 7986864231) (lf 7986864231)) (lf 141304359002361)) (node (node (lf 59926403915789) (lf 138554572243056) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899512329) (lf 85221547048972) (lf 4899512329) (lf 4899512329)) (node (lf 139104396091621) (lf 828752501322055700) (lf 139104396091621) (lf 139104396091621)) (lf 3359023))) (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 7084360466799689891884) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 882802294390292528) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727597867061) (lf 8707755005684329529380) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1450127) (lf 1144037459110920227) (lf 1450127) (lf 1450127)) (node (lf 1548443) (lf 8265006136212335362102) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 17181139024) (lf 1843297) (lf 1843297)) (node (lf 141303956283625) (lf 891820483728162884) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 352291) (lf 109963377180726) (lf 352291) (lf 352291)) (node (lf 614467) (lf 1144050653250650196) (lf 614467) (lf 614467)) (node (lf 66528037642281) (lf 1153003977374351372) (lf 66528037642281) (lf 66528037642281)) (lf 141303956250849)) (node (node (lf 130304007577741) (lf 8264925058224903012382) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 891797947900542990) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1071957876316946452) (lf 1957999) (lf 1957999)) (lf 3473729))) (node (node (node (lf 109960357789828) (lf 3506559) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702591025301) (lf 9150503889449974857772) (lf 134702591025301) (lf 134702591025301)) (node (lf 991317) (lf 107764488822852) (lf 991317) (lf 991317)) (node (lf 9298276040563618513076) (lf 9076870031144286797860) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5704687637) (lf 11677319208) (lf 5704687637) (lf 5704687637)) (node (lf 4094074925) (lf 1144019866924777536) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 140754334679156) (lf 1876163) (lf 1876163)) (node (lf 2056435) (lf 140753326932048) (lf 2056435) (lf 2056435))) (node (node (lf 125356406513796) (lf 139650862661696) (lf 125356406513796) (lf 125356406513796)) (node (lf 1026932878649893058) (lf 698139315229851656) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1080992019110461640) (lf 1062950676525318156) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3350935)) (node (node (lf 11879702699) (lf 8265060166213724373022) (lf 11879702699) (lf 11879702699)) (node (lf 112713566560397) (lf 882790749048438804) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 738672807629848598) (lf 16040943791) (lf 16040943791)) (lf 3293515)))) (node (node (node (node (lf 872488965) (lf 3309923) (lf 872488965) (lf 872488965)) (node (lf 62126769446957) (lf 1135001672419213352) (lf 62126769446957) (lf 62126769446957)) (node (lf 1071978770662473870) (lf 1130512368188047382) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13577312604388730732592) (lf 9076861016248450646038) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 25840603750411) (lf 17047249022) (lf 25840603750411) (lf 25840603750411)) (node (lf 12416639127) (lf 900815588623450158) (lf 12416639127) (lf 12416639127)) (node (lf 2056395) (lf 1062957274601717828) (lf 2056395) (lf 2056395)) (node (lf 140204444672183) (lf 8781695110963702595632) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 118209782145159) (lf 123156845821996) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341855) (lf 9298239987019668127816) (lf 8523341855) (lf 8523341855)) (node (lf 15638241445) (lf 882806691161735176) (lf 15638241445) (lf 15638241445)) (lf 14093884496544902529086)) (node (node (lf 7181033515) (lf 16912449620) (lf 7181033515) (lf 7181033515)) (node (lf 57729259987013) (lf 1130538755527983112) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129722466349) (lf 8781388847497343172622) (lf 62129722466349) (lf 62129722466349)) (lf 3408159))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 1080969475564880044) (lf 136347495596072) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7852433477) (lf 1044925283906158628) (lf 7852433477) (lf 7852433477)) (node (lf 1153054011597586608) (lf 1044936279626416164) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 96217938911371) (lf 918844288233209928) (lf 96217938911371) (lf 96217938911371)) (node (lf 136352328261814) (lf 7896107282434980642868) (lf 136352328261814) (lf 136352328261814)) (node (lf 8523604055) (lf 140754334302278) (lf 8523604055) (lf 8523604055)) (node (lf 2039929) (lf 134152767570000) (lf 2039929) (lf 2039929))) (node (node (lf 10551960965571011592206) (lf 139649654702126) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028272) (lf 9372026965513663807564) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577798375) (lf 8707908112678497615880) (lf 16577798375) (lf 16577798375)) (lf 141304358969585)) (node (node (lf 90673421238059478307651596) (lf 139654889193596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874249) (lf 1062934733606715404) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091565) (lf 8560027921910960783380) (lf 139104396091565) (lf 139104396091565)) (lf 3391797))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (node (lf 11363716799950764785700) (lf 8264961094718503436332) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1108003719927611542) (lf 96767425773616) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 112434676557187077582389332) (lf 1044925280483409956) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1450121) (lf 98966650126366) (lf 1450121) (lf 1450121)) (node (lf 1564827) (lf 9371954895824997842998) (lf 1564827) (lf 1564827)) (node (lf 17248821469) (lf 1130538761970434152) (lf 17248821469) (lf 17248821469)) (node (lf 1153058410315284712) (lf 1153049061109858372) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 24741763391493) (lf 131953610063926) (lf 24741763391493) (lf 24741763391493)) (node (lf 1663171) (lf 9372026971011221946454) (lf 1663171) (lf 1663171)) (node (lf 108807456308923179341512744) (lf 7305649320498383061004) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 9482770506747171700928)) (node (node (lf 8707709976289488486564) (lf 8264952079822667284510) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 1062934733740933134) (lf 13758980235) (lf 13758980235)) (node (lf 62129856897071) (lf 8560172037099036901396) (lf 62129856897071) (lf 62129856897071)) (lf 3178821))) (node (node (node (lf 9597722763) (lf 13087637548) (lf 9597722763) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 1135001672419541036) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778333) (lf 12349300816) (lf 778333) (lf 778333)) (node (lf 69827109511283) (lf 891813893100847152) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 98966046916740) (lf 13690830888) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953559213) (lf 8855446067257749012544) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 7231790284410349322248) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675347548) (lf 9076861061328427384936) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12215238790) (lf 123158724870216) (lf 12215238790) (lf 12215238790)) (node (lf 1026932878448541828) (lf 101165472743432) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449976939) (lf 1062926485121794060) (lf 7449976939) (lf 7449976939)) (lf 3383707)) (node (node (lf 131403519221903) (lf 1116979577060229150) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062970472097464516) (lf 85222083919892) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718383) (lf 828759098526138390) (lf 17114718383) (lf 17114718383)) (lf 3244369))))) (node (node (node (node (node (lf 90119) (lf 3539291) (lf 90119) (lf 90119)) (node (lf 16040452239) (lf 9150593953745941037086) (lf 16040452239) (lf 16040452239)) (node (lf 1062970472097415308) (lf 1098963531162615828) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856946225) (lf 1044936278686892054) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1206988890263601156) (lf 13690830915) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9002857885867424645268) (lf 9298167914032467279916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810643) (lf 130854233006190) (lf 1810643) (lf 1810643)) (node (lf 69826975260727) (lf 1107986675215024176) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5838725143) (lf 16643981352) (lf 5838725143) (lf 5838725143)) (node (lf 1135012671898681516) (lf 918844280784126024) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7852597349) (lf 7231799291609604079624) (lf 7852597349) (lf 7852597349)) (node (lf 141304224719085) (lf 9076897092324469669996) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 26940786647049) (lf 13690896460) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821732469624815622) (lf 1130512367248523272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 1153056753933271052) (lf 16040943787) (lf 16040943787)) (lf 3326217))) (node (node (node (lf 2483134469) (lf 3309929) (lf 2483134469) (lf 2483134469)) (node (lf 11216124835161333678120) (lf 109956800512040) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12396716473473078755400) (lf 140754333909014) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192074417) (lf 7305703376888051138596) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1215997190170861578) (lf 109955994943523) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 12819292311) (lf 8265105211006091182126) (lf 12819292311) (lf 12819292311)) (node (lf 6510321741) (lf 1130537660042870852) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421687) (lf 1153052358302613552) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870386419851398) (lf 98967723868206) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819292335) (lf 1117004865827668044) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 140749837500424) (lf 16443547813) (lf 16443547813)) (lf 141304358953151)) (node (node (lf 15772016811) (lf 138552827412566) (lf 15772016811) (lf 15772016811)) (node (lf 7047028807) (lf 1130493675819008012) (lf 7047028807) (lf 7047028807)) (node (lf 110016824868412175078228012) (lf 1153049057485979662) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3195173))) (node (node (node (lf 1105927) (lf 3309941) (lf 1105927) (lf 1105927)) (node (lf 12282405043) (lf 1117015860944044072) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 1098968479434702884) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 7305793448880598712356) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 1117002671837872200) (lf 11745222791) (lf 11745222791)) (node (lf 516147) (lf 1116991671688134708) (lf 516147) (lf 516147)) (node (lf 17114603743) (lf 130852286480464) (lf 17114603743) (lf 17114603743)) (node (lf 1693419988264583272) (lf 140753059119208) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14966579351) (lf 117659824472116) (lf 14966579351) (lf 14966579351)) (node (lf 12953526449) (lf 1080987063388209236) (lf 12953526449) (lf 12953526449)) (node (lf 1958119) (lf 6051171644292049518604) (lf 1958119) (lf 1958119)) (lf 141304358772929)) (node (node (lf 95119232770189) (lf 774706002963824670) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 140754333827084) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127393965) (lf 7231916391796985692180) (lf 139104127393965) (lf 139104127393965)) (lf 3359035))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (node (lf 99517816152213) (lf 7527172396562072010796) (lf 99517816152213) (lf 99517816152213)) (node (lf 712789) (lf 1130533260654116912) (lf 712789) (lf 712789)) (node (lf 136905641320629) (lf 140748494864420) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013707411) (lf 117658348077086) (lf 12013707411) (lf 12013707411)) (node (lf 1400987) (lf 918839882737614912) (lf 1400987) (lf 1400987)) (node (lf 942183) (lf 1108015261108060268) (lf 942183) (lf 942183)) (node (lf 1153058410180968632) (lf 9076861042636729712710) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 88255274414894044026257412) (lf 112163071557696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926090784102505085681668) (lf 9372081019704308629600) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136904835915977) (lf 9076536751577721241612) (lf 136904835915977) (lf 136904835915977)) (lf 3162371)) (node (node (lf 1433647) (lf 7896071241543333707806) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 698140415546802196) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735783) (lf 140747421122580) (lf 140203907735783) (lf 140203907735783)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (node (lf 35737416622125) (lf 9372062969021915398174) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966907023) (lf 738675561106538518) (lf 14966907023) (lf 14966907023)) (node (lf 62129722695761) (lf 882787995705966614) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13758472331) (lf 15033172003) (lf 13758472331) (lf 13758472331)) (node (lf 1396180759832092722) (lf 8264961095818015064110) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1827027) (lf 17181925560) (lf 1827027) (lf 1827027)) (node (lf 113039213253971786519593014) (lf 1153029268558086192) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 84023517546408279781031942) (lf 98967589650476) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362592287) (lf 1008916274136907848) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 828752500516749320) (lf 7315693637) (lf 7315693637)) (lf 9445872513900345131196)) (node (node (lf 1333091880732491784) (lf 136353133035596) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 127008023060679) (lf 1130531058946473992) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722712141) (lf 1153003977508569102) (lf 62129722712141) (lf 62129722712141)) (lf 3211535))) (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (node (lf 12953460911) (lf 1135017065582231592) (lf 12953460911) (lf 12953460911)) (node (lf 12396716473473078755400) (lf 138001058660388) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419347121) (lf 8781442902787499622436) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1171595) (lf 878307492130979886) (lf 1171595) (lf 1171595)) (node (lf 106115288719541) (lf 9371954891426951331886) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369933) (lf 108862053679174) (lf 8389369933) (lf 8389369933)) (node (lf 135805189939383) (lf 1062957276547874884) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 172041) (lf 112161863598126) (lf 172041) (lf 172041)) (node (lf 17114325167) (lf 8855401037858544992332) (lf 17114325167) (lf 17114325167)) (node (lf 7449944167) (lf 891787498379329544) (lf 7449944167) (lf 7449944167)) (lf 9445881521099733975230)) (node (node (lf 26941055082509) (lf 138553498501216) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874309) (lf 882790748511567884) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639757) (lf 675621313334919188) (lf 139104127639757) (lf 139104127639757)) (lf 3375405))) (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (node (lf 16308953267) (lf 8264925065921484406828) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 140754334023716) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415253) (lf 9076680879959936892964) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11879440525) (lf 1080976073842098252) (lf 11879440525) (lf 11879440525)) (node (lf 1564861) (lf 9150593965840568942644) (lf 1564861) (lf 1564861)) (node (lf 2089183) (lf 135250333057104) (lf 2089183) (lf 2089183)) (node (lf 141303956300009) (lf 140753327554668) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1843393) (lf 138550545711156) (lf 1843393) (lf 1843393)) (node (lf 9445602264933595545776) (lf 1135039055815114836) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1908841) (lf 1153002877862707212) (lf 1908841) (lf 1908841)) (lf 141304224686305)) (node (node (lf 97318390243469) (lf 7379481342685233922078) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044945627757707400) (lf 1130493675953225742) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298240007368015970476) (lf 101165002522644) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3375425))) (node (node (node (lf 9740205152082650513412) (lf 3408255) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103916265447573) (lf 918828887621337132) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120967253) (lf 1130538758212337712) (lf 8120967253) (lf 8120967253)) (node (lf 136905641205941) (lf 1153049058962374692) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7748434236364146507923) (lf 138549069316126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575925) (lf 963875879145603136) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 1108016360619688046) (lf 1892581) (lf 1892581)) (node (lf 1007723) (lf 140753058463824) (lf 1007723) (lf 1007723))) (node (node (lf 98967590576260) (lf 131954281152576) (lf 98967590576260) (lf 98967590576260)) (node (lf 125907840344261) (lf 698134917183275016) (lf 125907840344261) (lf 125907840344261)) (node (lf 136905372803273) (lf 882806691430170636) (lf 136905372803273) (lf 136905372803273)) (lf 3293443)) (node (node (lf 11142328850567662002218) (lf 900806792530427934) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 59928551661581) (lf 101165472841748) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194287) (lf 6493992586751244533782) (lf 16175194287) (lf 16175194287)) (lf 3260743)))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (node (lf 62126769446959) (lf 963864884028997672) (lf 62126769446959) (lf 62126769446959)) (node (lf 130855441318030) (lf 882790749182656534) (lf 130855441318030) (lf 130855441318030)) (node (lf 13577312605488510992432) (lf 1044917583902015510) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 112711552835717) (lf 16912449603) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416639155) (lf 7896071250339426730030) (lf 12416639155) (lf 12416639155)) (node (lf 1728715) (lf 138001863278660) (lf 1728715) (lf 1728715)) (node (lf 136905775538359) (lf 1071953475720052784) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 100615985488007) (lf 112161729380396) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341879) (lf 8265105225299742343240) (lf 8523341879) (lf 8523341879)) (node (lf 15906709733) (lf 7305703361494888349704) (lf 15906709733) (lf 15906709733)) (lf 2089087)) (node (node (lf 1400875) (lf 15033172052) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1130534357481406472) (lf 1646665) (lf 1646665)) (node (lf 62129722662957) (lf 7305649321597894688782) (lf 62129722662957) (lf 62129722662957)) (lf 3326223))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607917) (lf 1135019264605519912) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 1130512369127571492) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587504) (lf 882806693040783396) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11745353871) (lf 963875879145463872) (lf 11745353871) (lf 11745353871)) (node (lf 105565532897460) (lf 8264961099116549947444) (lf 105565532897460) (lf 105565532897460)) (node (lf 138553499295948) (lf 1130533262130511942) (lf 138553499295948) (lf 138553499295948)) (node (lf 9150697582724241866934) (lf 127555697705040) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269899) (lf 131953073193006) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702576) (lf 9371954907919625748556) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449927751) (lf 1044909887320621064) (lf 7449927751) (lf 7449927751)) (lf 141304359002353)) (node (node (lf 90671650296583557193433100) (lf 139654083887216) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259970569) (lf 137998105182220) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057823949) (lf 7231862348601457147924) (lf 132507057823949) (lf 132507057823949)) (lf 3457327))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (node (lf 64324987412517) (lf 8264952087519248678956) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951430) (lf 1130511270421233712) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528305913909) (lf 9002902910864219226148) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1155209) (lf 10603528222) (lf 1155209) (lf 1155209)) (node (lf 2056381) (lf 8265060179407863906358) (lf 2056381) (lf 2056381)) (node (lf 6510338129) (lf 17181925456) (lf 6510338129) (lf 6510338129)) (node (lf 141303956283577) (lf 8560181070686570725444) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 417827) (lf 12214501430) (lf 417827) (lf 417827)) (node (lf 680003) (lf 1144052852273938516) (lf 680003) (lf 680003)) (node (lf 62129453998121) (lf 6493992581253686394892) (lf 62129453998121) (lf 62129453998121)) (lf 141303956250817)) (node (node (lf 103915460010125) (lf 8855220868584682405918) (lf 103915460010125) (lf 103915460010125)) (node (lf 7181279307) (lf 1130512367651176462) (lf 7181279307) (lf 7181279307)) (node (lf 69826572574827) (lf 1098979474081218580) (lf 69826572574827) (lf 69826572574827)) (lf 3506497))) (node (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 103915996881045) (lf 9371864818334892130348) (lf 103915996881045) (lf 103915996881045)) (node (lf 794697) (lf 138001864130628) (lf 794697) (lf 794697)) (node (lf 1117027414004498612) (lf 9076897052742051069988) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 98966046916740) (lf 12080021544) (lf 98966046916740) (lf 98966046916740)) (node (lf 8389107765) (lf 8265105220901695832128) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 140754334695542) (lf 1925351) (lf 1925351)) (node (lf 2056427) (lf 140753461166160) (lf 2056427) (lf 2056427))) (node (node (lf 1026919682631049348) (lf 112163608428616) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 918844288368394372) (lf 738675560167014408) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1117020816129425608) (lf 140749837533196) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3449251)) (node (node (lf 12819243183) (lf 8855355976573503766558) (lf 12819243183) (lf 12819243183)) (node (lf 130306960629957) (lf 1130511268542185492) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 8560027923010472411158) (lf 17114718439) (lf 17114718439)) (lf 3391821)))) (node (node (node (node (lf 1409359877) (lf 3342691) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446953) (lf 1008901980485435432) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750395977) (lf 85222218137622) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107241) (lf 1153051257046138902) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 25840603750407) (lf 878297595452440606) (lf 25840603750407) (lf 25840603750407)) (node (lf 16577405111) (lf 9298059828740921819182) (lf 16577405111) (lf 16577405111)) (node (lf 1663131) (lf 1130533261996294212) (lf 1663131) (lf 1663131)) (node (lf 136905775440087) (lf 1153049059767681072) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 819742003734659206) (lf 131952938975276) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575607) (lf 9298276015816687157320) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 101164197216264) (lf 16443613413) (lf 16443613413)) (lf 14093884496544902398014)) (node (node (lf 11745468587) (lf 17046683732) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 140747891343368) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792429613) (lf 1153018271159943182) (lf 68726792429613) (lf 68726792429613)) (lf 3440927))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 139646433132584) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 1130531060825522212) (lf 5704818709) (lf 5704818709)) (node (lf 7986913395) (lf 1062950678135930916) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671480971) (lf 109964249694280) (lf 10671480971) (lf 10671480971)) (node (lf 136352328261812) (lf 9371846808334429126708) (lf 136352328261812) (lf 136352328261812)) (node (lf 6376054815) (lf 127553751547984) (lf 6376054815) (lf 6376054815)) (node (lf 66528440393833) (lf 17181376592) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10551960982613777399830) (lf 105565196386356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223011888) (lf 9372081008709192351820) (lf 175926223011888) (lf 175926223011888)) (node (lf 15638257863) (lf 1153049057083326472) (lf 15638257863) (lf 15638257863)) (lf 141304358969569)) (node (node (lf 90673421238059478307602444) (lf 783713199668396062) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047028745) (lf 1130533258238197772) (lf 7047028745) (lf 7047028745)) (node (lf 132507057627309) (lf 9002749779680795328532) (lf 132507057627309) (lf 132507057627309)) (lf 3424565))) (node (node (node (lf 1171591) (lf 3375485) (lf 1171591) (lf 1171591)) (node (lf 11363716799950764785684) (lf 7527136367765052981292) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1108007568553853078) (lf 138000521101360) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 112434676557187077582258228) (lf 1062939679261327396) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 96766553849992) (lf 105563719991326) (lf 96766553849992) (lf 96766553849992)) (node (lf 2056383) (lf 7527172407557188288576) (lf 2056383) (lf 2056383)) (node (lf 140752589668572) (lf 140753058881640) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445854497302812360888) (lf 9076861041537218084932) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 55528357437477) (lf 136351656640566) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728707) (lf 9372081014206750490710) (lf 1728707) (lf 1728707)) (node (lf 108807751456828358694338600) (lf 738667310071709708) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 9482770506747171569856)) (node (node (lf 8707655931444491223180) (lf 7084369466302363254814) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1925323) (lf 1130533258372415502) (lf 1925323) (lf 1925323)) (node (lf 69826572574767) (lf 8707745989688981749780) (lf 69826572574767) (lf 69826572574767)) (lf 3195205))) (node (node (node (lf 11476787339) (lf 12885450816) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 1144008871808499756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761883) (lf 16845832272) (lf 761883) (lf 761883)) (node (lf 69827109511255) (lf 101166881570864) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12080816260) (lf 688168) (lf 12080816260) (lf 12080816260)) (node (lf 16980123837) (lf 9150593972437638709312) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 666607517010395144) (lf 1925315) (lf 1925315)) (node (lf 14020088513050675347516) (lf 1153051262549065832) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15436529838) (lf 131954818023496) (lf 15436529838) (lf 15436529838)) (node (lf 1630279) (lf 138001058430984) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261412394) (lf 140746884251660) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3178761)) (node (node (lf 11745452175) (lf 1144001175227105310) (lf 11745452175) (lf 11745452175)) (node (lf 990904631520952460) (lf 137998642053140) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9372026984762366017710) (lf 8707655918795945803798) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3375445))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959783715651726) (lf 9371954882630858309662) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040681671) (lf 1107970730417373204) (lf 16040681671) (lf 16040681671)) (node (lf 62129856913489) (lf 1062950677196406806) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1207006482449645572) (lf 688195) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1499191) (lf 9371954890327439704108) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 138004682702958) (lf 1810635) (lf 1810635)) (node (lf 69826975162423) (lf 140749837828144) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 3691175943) (lf 16912449576) (lf 3691175943) (lf 3691175943)) (node (lf 1564735) (lf 8855355999663247949896) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 675614716265152520) (lf 7047258181) (lf 7047258181)) (node (lf 141304224653501) (lf 1153055660864077932) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 57727649128485) (lf 117661435084876) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430052551) (lf 85221278613512) (lf 14430052551) (lf 14430052551)) (node (lf 9224444023324234301610) (lf 6051198666989325418510) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195149))) (node (node (node (lf 4630618117) (lf 3342697) (lf 4630618117) (lf 4630618117)) (node (lf 106114751783085) (lf 963880277192015912) (lf 106114751783085) (lf 106114751783085)) (node (lf 1513262256791060552) (lf 792723704772952100) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 141303419363505) (lf 792723699739787300) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1215997190170861574) (lf 112163272884264) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 135802505322647) (lf 8855446057362144362542) (lf 135802505322647) (lf 135802505322647)) (node (lf 8389402717) (lf 1107993270875504708) (lf 8389402717) (lf 8389402717)) (node (lf 140204310323415) (lf 1153055656837546032) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1543675913) (lf 100067235512366) (lf 1543675913) (lf 1543675913)) (node (lf 12819292319) (lf 1135019264605585484) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 7305793433487435923464) (lf 15369543845) (lf 15369543845)) (lf 140204310388927)) (node (node (lf 1053937981860438154) (lf 139652339056726) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 4899528713) (lf 792718755963994124) (lf 4899528713) (lf 4899528713)) (node (lf 139104396091627) (lf 9076861011850404134926) (lf 139104396091627) (lf 139104396091627)) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3342709) (lf 1006706695) (lf 1006706695)) (node (lf 12148170899) (lf 1135030259721961512) (lf 12148170899) (lf 12148170899)) (node (lf 7986667591) (lf 1107975678689460260) (lf 7986667591) (lf 7986667591)) (node (lf 9224480056519836713138) (lf 882795692287361060) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745353871) (lf 112155823800355) (lf 11745353871) (lf 11745353871)) (node (lf 516139) (lf 1135006070466052148) (lf 516139) (lf 516139)) (node (lf 1827031) (lf 138004682096720) (lf 1827031) (lf 1827031)) (node (lf 141303956300021) (lf 1071986466035187820) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 8191210140077751713934) (lf 123157382692916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197695665) (lf 1135030259721961556) (lf 141300197695665) (lf 141300197695665)) (node (lf 16577781959) (lf 1152999579327774732) (lf 16577781959) (lf 16577781959)) (lf 141304224751857)) (node (node (lf 130303739125925) (lf 8264916051025648255006) (lf 130303739125925) (lf 130303739125925)) (node (lf 127556839325892) (lf 698139315632504846) (lf 127556839325892) (lf 127556839325892)) (node (lf 9298240007368016167116) (lf 8560081965106489327636) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3391803))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 134702322573477) (lf 900814489111822380) (lf 134702322573477) (lf 134702322573477)) (node (lf 794711) (lf 1130534360165761072) (lf 794711) (lf 794711)) (node (lf 139104664576181) (lf 8707908128071660404772) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161191059) (lf 123155906297886) (lf 14161191059) (lf 14161191059)) (node (lf 2056363) (lf 8265060184905422045248) (lf 2056363) (lf 2056363)) (node (lf 942187) (lf 1130538762238869612) (lf 942187) (lf 942187)) (node (lf 2056315) (lf 1153051260267364422) (lf 2056315) (lf 2056315))) (node (node (lf 99517413499013) (lf 12885590080) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 9372081028500401651824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803301) (lf 828759097855049740) (lf 136905372803301) (lf 136905372803301)) (lf 3187075)) (node (node (lf 26941189349391) (lf 8265006123018195828766) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 738675560972320788) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 1153049057888632852) (lf 16175194343) (lf 16175194343)) (lf 3162439)))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 62125695688749) (lf 900814488306286632) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040648847) (lf 1130493676490096662) (lf 16040648847) (lf 16040648847)) (node (lf 62129722695729) (lf 8560172038198548529174) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11610988677) (lf 15033172035) (lf 11610988677) (lf 11610988677)) (node (lf 11437512784544503578646) (lf 9150404811357684154414) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827019) (lf 891820488761327684) (lf 1827019) (lf 1827019)) (node (lf 113038991888536552793096246) (lf 8560181059691454447664) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 100615985488019) (lf 100067101294636) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523358271) (lf 1080973869248577608) (lf 8523358271) (lf 8523358271)) (node (lf 7852564549) (lf 738665111048454152) (lf 7852564549) (lf 7852564549)) (lf 9445872513900345000124)) (node (node (lf 1333122667527872548) (lf 138552156323916) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 15503909063) (lf 1062934733338279944) (lf 15503909063) (lf 15503909063)) (node (lf 62129722712109) (lf 6493992582353198022670) (lf 62129722712109) (lf 62129722712109)) (lf 3244303))) (node (node (node (lf 9463472261) (lf 3309933) (lf 9463472261) (lf 9463472261)) (node (lf 132504104607919) (lf 1144024264971190312) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728595) (lf 882795697320525860) (lf 1728595) (lf 1728595)) (node (lf 141303419314353) (lf 9002803831672416895012) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671480967) (lf 963877534721294388) (lf 10671480967) (lf 10671480967)) (node (lf 136901614297269) (lf 9298276001523035996206) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305037) (lf 138001997496390) (lf 15101305037) (lf 15101305037)) (node (lf 9372063017957968363734) (lf 1098986073566904388) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 253979) (lf 11677630510) (lf 253979) (lf 253979)) (node (lf 17114325151) (lf 8855446073854818779212) (lf 17114325151) (lf 17114325151)) (node (lf 7986815079) (lf 8560181037701221892104) (lf 7986815079) (lf 7986815079)) (lf 9445881521099197104318)) (node (node (lf 59926672416805) (lf 139653010145376) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120437257) (lf 1130511268005314572) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639725) (lf 1153003977911222292) (lf 139104127639725) (lf 139104127639725)) (lf 3391789))) (node (node (node (lf 4764852231) (lf 3277175) (lf 4764852231) (lf 4764852231)) (node (lf 16308920467) (lf 9150368781461153497132) (lf 16308920467) (lf 16308920467)) (node (lf 118211661586583) (lf 101166882185264) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415221) (lf 891802891542118436) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1171593) (lf 117660831105108) (lf 1171593) (lf 1171593)) (node (lf 1548467) (lf 9371954894725486215220) (lf 1548467) (lf 1548467)) (node (lf 1826975) (lf 138005219033168) (lf 1826975) (lf 1826975)) (node (lf 141303956299961) (lf 140753461772398) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 15033958558) (lf 139650057355316) (lf 15033958558) (lf 15033958558)) (node (lf 565315) (lf 1144046255204073556) (lf 565315) (lf 565315)) (node (lf 62129454227497) (lf 6051207673089068548108) (lf 62129454227497) (lf 62129454227497)) (lf 141304224686273)) (node (node (lf 130304007577765) (lf 7527055295275178770462) (lf 130304007577765) (lf 130304007577765)) (node (lf 127556839325832) (lf 792718756098211854) (lf 127556839325832) (lf 127556839325832)) (node (lf 9298226494919463764140) (lf 1044936278552674324) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3408193))) (node (node (node (lf 13490004103) (lf 3441023) (lf 13490004103) (lf 13490004103)) (node (lf 101716973625493) (lf 8265060173910305767468) (lf 101716973625493) (lf 101716973625493)) (node (lf 794709) (lf 140749300785200) (lf 794709) (lf 794709)) (node (lf 139104664461493) (lf 9076861023945032040484) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3556941843) (lf 139648580960286) (lf 3556941843) (lf 3556941843)) (node (lf 4362575917) (lf 1008911876090396736) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 140754334629998) (lf 1925349) (lf 1925349)) (node (lf 2072827) (lf 1071986461069115472) (lf 2072827) (lf 2072827))) (node (node (lf 125356406571173) (lf 136352327729216) (lf 125356406571173) (lf 125356406571173)) (node (lf 112713432342661) (lf 1130480481410842632) (lf 112713432342661) (lf 112713432342661)) (node (lf 9150666052579048063176) (lf 101164465651724) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3318163)) (node (node (lf 11142328842871013457934) (lf 9150485867354883948574) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 100344827939109294114947140) (lf 101165002874900) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718443) (lf 7231862349700968775702) (lf 17114718443) (lf 17114718443)) (lf 3293511)))) (node (node (node (node (lf 873778601320824964) (lf 3195235) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 35737416605737) (lf 1008900880973791272) (lf 35737416605737) (lf 35737416605737)) (node (lf 130856783528078) (lf 1130511268676403222) (lf 130856783528078) (lf 130856783528078)) (node (lf 13577312605488510795824) (lf 140747555340310) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 918828891447050372) (lf 16913031292) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819308727) (lf 8265006131814288850990) (lf 12819308727) (lf 12819308727)) (node (lf 2056403) (lf 1044942876092203076) (lf 2056403) (lf 2056403)) (node (lf 140204444672231) (lf 140749300170800) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 118208171532423) (lf 11543412780) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228243487) (lf 9150548940839411433544) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 8560081958509419560968) (lf 16443580645) (lf 16443580645)) (lf 69826975227999)) (node (node (lf 3154485291) (lf 16107044948) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 1130537656016338952) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930637) (lf 738668409583337486) (lf 68727060930637) (lf 68727060930637)) (lf 3227927))) (node (node (node (lf 10000375941) (lf 3309935) (lf 10000375941) (lf 10000375941)) (node (lf 16174686381) (lf 117653516222504) (lf 16174686381) (lf 16174686381)) (node (lf 16309182611) (lf 90170356006948) (lf 16309182611) (lf 16309182611)) (node (lf 1153054011731837104) (lf 891813892295540772) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1302671) (lf 1144019866924638272) (lf 1302671) (lf 1302671)) (node (lf 1116998273120780468) (lf 8265006135112823734324) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8523620447) (lf 1130534361642156102) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957162926262) (lf 129754720993360) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1302559) (lf 136351119769646) (lf 1302559) (lf 1302559)) (node (lf 175926223028284) (lf 9150666036628746534988) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986798663) (lf 1062924286098538504) (lf 7986798663) (lf 7986798663)) (lf 141304359002337)) (node (node (lf 90673421238059478307651620) (lf 138555109113976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047094345) (lf 1044920335097200652) (lf 7047094345) (lf 7047094345)) (node (lf 132507057823917) (lf 7305649324896429572116) (lf 132507057823917) (lf 132507057823917)) (lf 3211569))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 64324987297813) (lf 9297969755648862617644) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 891809493645049904) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329300565) (lf 9076689887159191650340) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 11879424137) (lf 94568603549726) (lf 11879424137) (lf 11879424137)) (node (lf 1564851) (lf 8265105215404137693238) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348688) (lf 1130533264412213352) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905641238713) (lf 1044942872669454404) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1351717) (lf 117659958689846) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 8855446079352376918102) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487820872) (lf 828752500785184780) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 141303956119745)) (node (node (lf 130303739076749) (lf 9297942726354516951070) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175328511995280900106) (lf 85221681266702) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 62129856929839) (lf 140749837598740) (lf 62129856929839) (lf 62129856929839)) (lf 3522881))) (node (node (node (lf 1006739467) (lf 10603749406) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460757) (lf 1008900880974118956) (lf 134702859460757) (lf 134702859460757)) (node (lf 991329) (lf 108864000450630) (lf 991329) (lf 991329)) (node (lf 1135041812513980596) (lf 1153056755543883812) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10000416900) (lf 12885426216) (lf 10000416900) (lf 10000416900)) (node (lf 8389107757) (lf 9150548936441364922432) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 6493920521460625080328) (lf 1990887) (lf 1990887)) (node (lf 2072701) (lf 140753863868496) (lf 2072701) (lf 2072701))) (node (node (lf 12282355847) (lf 13422461000) (lf 12282355847) (lf 12282355847)) (node (lf 8412634141899923931268) (lf 792718755695558664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117024664621465800) (lf 1153029266142167052) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3482023)) (node (node (lf 11879702671) (lf 9298077834343338311710) (lf 11879702671) (lf 11879702671)) (node (lf 121509793800333) (lf 891797948303196180) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773452463) (lf 8781388851895389683734) (lf 140203773452463) (lf 140203773452463)) (lf 3178833)))) (node (node (node (node (lf 2483101701) (lf 3178857) (lf 2483101701) (lf 2483101701)) (node (lf 11215908654132681343016) (lf 900818886352863272) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 62127843418185) (lf 137998776270870) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363565) (lf 1153055655092715542) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9961448981879698046982) (lf 900827138461597726) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135802102669463) (lf 8265060175009817395246) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956932425629850) (lf 1071964473856475204) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775440055) (lf 8781713125362212110384) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 963857191810515078) (lf 136350985551916) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575599) (lf 9372062992111659581512) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 1044936277747367944) (lf 15906676933) (lf 15906676933)) (lf 14093884496544365527102)) (node (node (lf 11611234443) (lf 123159664394326) (lf 11611234443) (lf 11611234443)) (node (lf 5436416071) (lf 140754333794312) (lf 5436416071) (lf 5436416071)) (node (lf 68726792233005) (lf 140749837549582) (lf 68726792233005) (lf 68726792233005)) (lf 3473695))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 1008923970718318632) (lf 3691421747) (lf 3691421747)) (node (lf 7852433429) (lf 1062939682415673380) (lf 7852433429) (lf 7852433429)) (node (lf 16577896691) (lf 1071957877390688292) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 963880277192015907) (lf 11745222795) (lf 11745222795)) (node (lf 516157) (lf 8855355988668131672116) (lf 516157) (lf 516157)) (node (lf 8523603999) (lf 138004279394384) (lf 8523603999) (lf 8523603999)) (node (lf 8121147509) (lf 1062977067757174888) (lf 8121147509) (lf 8121147509))) (node (node (lf 10551960982613777399822) (lf 109963242962996) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559225) (lf 1117010363385823316) (lf 12953559225) (lf 12953559225)) (node (lf 1908967) (lf 9076861008551869251592) (lf 1908967) (lf 1908967)) (lf 141304358969537)) (node (node (lf 97318390292645) (lf 86867056066590) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147973) (lf 1130537656284774412) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590605) (lf 9076536755975767752724) (lf 139104127590605) (lf 139104127590605)) (lf 3359031))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (node (lf 11363716799950764670996) (lf 864785692092792876) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9076798001593970114710) (lf 1044931880975925296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434528969722038816768052) (lf 1071946878650286116) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1204243) (lf 109961766567966) (lf 1204243) (lf 1204243)) (node (lf 1466539) (lf 900825484228100160) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 140754334580840) (lf 843877) (lf 843877)) (node (lf 1153058410315284664) (lf 1153051260133146692) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29139809902597) (lf 138550679928886) (lf 29139809902597) (lf 29139809902597)) (node (lf 1613893) (lf 9150666047623862812768) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487591464) (lf 8560027917512914272268) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 9482770506746634698944)) (node (node (lf 8707709976289488486540) (lf 7896026205547059920926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663115) (lf 1130537656418992142) (lf 1663115) (lf 1663115)) (node (lf 13503521126143666995246) (lf 1153029266679037972) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3227973))) (node (node (node (lf 7453250302387237781643) (lf 13422362659) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759956) (lf 8265105209906579554348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778267) (lf 127555698122856) (lf 778267) (lf 778267)) (node (lf 69827109511223) (lf 1044936280431722544) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1237015) (lf 14362001448) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 9371954901322555981888) (lf 12685058221) (lf 12685058221)) (node (lf 1089999768121016514) (lf 1153002877594271752) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 14020088513050675216444) (lf 1153052362060709992) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15436464262) (lf 136352864600136) (lf 15436464262) (lf 15436464262)) (node (lf 12027736550504451858498) (lf 882790748243132424) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040960235) (lf 1153049057351761932) (lf 16040960235) (lf 16040960235)) (lf 3211529)) (node (node (lf 16040452267) (lf 8265105202209998159902) (lf 16040452267) (lf 16040452267)) (node (lf 1062962225558880396) (lf 1044920335634071572) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974385) (lf 1153018271696814102) (lf 1974385) (lf 1974385)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p27481 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb2a82ec39500e51e263c4805720b9419e06c81e0a0bb41743c4500da01a343a832c4c309b940f628c8517207a391a82ed05d1a1d418e82a9038a0bb01846f980090022049c07b8db8a05714542bf861d0b95409626f8382a01f04a46f94789a01e343c72d905d205614f41e18e391fd640742bb85751cc2391c2ff85010a2a0d3c72e8073003200c40178db91aba11041f683690fc61f7c403884d105e1e2481281b120c140962d180890af601dc812505980ee4162830c0db1c4d417e350845aa0bb393c8078d0f1cb638e482e90151be5417606a8d5d019e365c03b805106a214fc0c0817f053a079473190551fdd416e1ab8378a0b3415480450578706415605190539fca1faa828c495091e1152827c0cf1b2d413628b8574a023404472f503f86ae00ec81f504b84da0af2824c29f0575098e136826305d5411e1ec8416a08b15ec2d150438a3215c2820c1f71edd40fe1fc8376a07b1104730503b9cbe40e629a8382a06f1a4427f503580964022819c4df1f5940c6036812b025a006471c8df31b7209cc7e6502f877e15ca40bc85b102e13aa3b7c76f0fc540b642c8848a03b14f41df901ca04f409c713502ba03238e2814c2730ce9409e3178e64a04b397c2078d96a0470a740c05021869e00841b4501f8c7e1c14338501d8a3215d280dc51906f1406636c8e64834b0694175501780423eaa807d00f1cb5405629f8f72a02714dc7d650118c463992807c53f1c723dcc806c12b1be5402e01b8f9aa0130d4429b8447070907460fc8f6e838307440e082eaa00f04b46dc50059e7e1fa2801c27301f54006004801101ed3ffe24783fa9f9f3f3c3ed4ffd89f617f27fdc55d1ff33e8c40f4ff78b9213ec3384fab869e143c21d836887030d441c0445d86b20f047d5445b88b6123422e4ff58c7e148c27f4ff3887a0da27f8c01f003635727f7c537089a0e123c1c8070f053fb602a80729fd7145c36b85749fd300cc7f3c05900e53f96426878e9fc7002c004811c850b002408f4281850a0b3c1404f3d898e0e1c22a484b80ca3cf2345c4eb0d16205c42d884a9e9713342f4872895730cb47a54a5794ae2ae417b8a5294af0bc417682ef14ad0496244848306521cb2090c125002204827b8c69b1ee11a3629785050c7a155c40f885910921a327f0c03902d917461ec84128b9b174427785cc9fbf21943d8c83f0f613f76298855c9fb7149c0ba4fd98afe17f27ebc0e3023d3f562768fd389de17f275cceb51d72180475b48278f96209a7e8c51f10d13f3e42c87e707053f3607180fa9d2b15fc2e746b78c7e19d2359c6b309ee1ada748ce931d2a18047484fcb8a92060a7c5c31f1f153f261ab84af06f53f1e147886f0f87215c3e14fc58a821c8c3584fc386ae149c1bd4fc18d621abc15484569083216c4204fbf833e005a7dec7230bf93eb60258fac87070d441c14843906a210a7ddc24505d53ee601f80f69f6f151427f4fb58986104a7d9c54500ae05fa3d2c06d0f4a216c3bf4fb190461ee642687b89f5f3e8c3fb4fad86a20e0c03687e710b21df27d5c03506f1190e27f86f30c86127a7d4c5390ae13e9e0a88f3702c9215618583348eeb1dd442a4fa585e21bf21b3c34f06cd3e8e42c87e682c305440b046fd8dd21bf237dc6e90df53e8637482f50df9190637986409f3f0d3c28383ad06cd1906320849e9f3b141c1d8855c9f37038c07b4f9989a20cbc3974f978de21324355872c9f2b04bc189810302793e4e2b6863a9ed30c2c7b44f9185ee167c3804f8f89ae0ce47c6c80f10221f527c5c19d044e081a41dc4ad0b2e20ea7c4c3230e5d1c4625987109f0f0f7437a84cd0bde1cbc16c85869f0b1bbc38787110c7e147427f40f981f2002c07e4f8380663e062928f7f84e205ca7bec03f06e93dee26b871f1e2220227bcc32d0e613dde28c83729eeb14240b04f73853606027b8c3290e553dbe29f817e9edb145c2b84f6b849a0baa7b4c2f106713d9e01f80fa9ecb038c09147318de21cc2422c51f07ea0dea418c85910611dbe3b788449ec7149c02083769ec3201c3f14f5f90b61e923d4c253056d1dce07282ea83eb1dcc3d4407f826a01fa0f9c1f503e60baa7aec4af1e9b0f641fe47999e9a1e627adc5d3040d1dee3cc877b1012135a7acc5210b953d5e6ff83491bf53d5637881830a8a15243984f538a9206027a8c0e302393d3e06382069e9b21ac4044f399e72135a7a5c6f1099a17ec3974f498a96060a7a3c7df1e8b21343c4482d909a20b27a1c4b1131d3d0637787109e7f216c3ee4f3d8a96060279dc82d109a1f7a3d7c8610f5d3ce642f880a9e6f1f8c40387a69e6b0bec796472b8de21caa799c7dd10b62082798c65305ea1bfa434c57f0b9120f63de885710c515e627686b08aef15dc2768578907321a443588388eef1ddc41e4f2f9e222172796c19d03bd3cae78d83369e533c6c19a47bb90c21eea793c35b06ba127a792c2611e393c8e2cc81ba9e43091478e4f1f85e2260278ec19d05fe0baa78dc85f0f9d205611f828e8faf0cec15f47798ef21f5a3b3c767102a13aa78cc8710f6b20fc3da47b390d61eca41dc6170e0220ec42fc86110bd3c5e3e68f1590d61e62789c8730f4320443d04f1190d621a2787c2ff03b50cf619c833b90d221ac3e642bf867a0afc19d4f0d86120cea785c3dd0821) (q (ReplayFast.packedGroup 6 0x1bac38f437987620de23ecc6c7203d1e8e3ec87a28f97204440747718f961dc23cac7cb0f291e163e5878487af201c1eb476d900e1db23f7c8070fdd1e4e40387928f5720fc3d547bd90ae1ef23e3c8610f8d1dae430876a8feb21843fa457d90d615f23e4c86b0f911efe43587be900320d442747fb909a1fea3c3c85b0f0d1d9642c87648afb20a42be44eb903a13aa3ffc81b09d51fce40c84ea8903201424047c98ffe12023e3c80109010f5e3f983d685971f24165476b8f8e0b2a003c76b000d1d963b280068edb1db400347718ee2001a72fc7050a3a3fda72dc04f2071393e1d390349c8f1bc47a547118dde1c4271cc3571ef9389e3788f88908b0d5c4224df386ae3dda6dcc0611ee51cbe2578f4281db04cc07646478de6191a394c6f10e511cb6378872c8e1f1bc4397437586ae0dd21bdc35706f5161e37a85868e1b1bbc387470b8dde1c3221cc6ef0e150e4e1ac839286bb0d7421c41478262051a389c6ef0e250dde1ab837686e70d5c1b94d9780c2396a3f1c4cd0fc535762a390729873018480a4c3780ba4102428c3291f2d21263788f988fcf01947a4434186ae3d8a086c7e7021a393c1a0804f209d0dfe29883511ff60dfa401c2771f990436086901b1c711f763c587da815302a400b479780aa40423c7c3b11ea509a613482ea83c7015c0fb817e83bb077416881e28f13121c20b410d8fce37cc086804d209d04363f380571be60d040948db920d6036c1ca83c1021a389a3b4c6010aad13a624082cb10a2200a086c7891c8e141c1a783410fce38e442582871be64224731844b0d8214bc61c8c37025236e401880d51aba033c0138d9700ee043408084e90aae182472f80fd209513a6410881f10b621643b48849000e13a4347410d9be61f9c1a080591c7204a46dc80d51aba00c40678d9700ee009c2a5817f03ca212c14390891cc6112c04f878d0f1e216c42687dd0f2e3eac0868e6101be400a81fc035078201ca81ec07701450de6015837886830d043f387891c721b048448e62a04f15fc2e3500f806a0f1a790c51f207d39961928f2086831e2472787e700ae0d041ca839b2079214640887c886831f9c3c48e4f0a62403c6dc8e392112409c73187ef100e20944288447068241843f390891cc6015c3c48e650daa3984282863d0aae1a3c3048287210e397a1a0c7e7187230dc732834120961f9c0678414a097015c7d9854503fe080c84243418682412a845c25301f5403e3f380570f12393c2988e39204e1fbc4038825201e06042a28e5f1cca0d2415d86d501b6398471385050c12155a813c7e72112398c02b87891c9e14c41a883851fde11146f9829b030205ec2a290271cbd422602b8ff0a10f15140c050858302420e14a82eaa0ff0f64200500f8536403a813c1e5024204dc05a8d9720721fac7f280a6a01b13247bc4f5380563e7479983789cb70aa47a94d0f892a117a3f3cd0f1c721f9c02590271c9d1f9e6878e390fce389c61b8c391cb601942a58f65203637cc093907e9cb71e246878e391c9e0d4429883a9201a11141c287eb109a1e3c72d8db9025637cc14d80611ea2050c0bd81371b2e0794053507d83ca028a81dc68f09c6155a72dce390fce389c72d907d1be540363c48d0f1c9e0ea471c87e71c4e403414d806102f640ec3f5884d0f1e1f9c71380611c720a6c0bd81f71b2e41d60f28121026e029a811c29d200f15240be4ff387b210427b2c18102fe0a540f940fd84da03f272dc1271a1d0da61b48e392046343a1bcc34f0a0e3fca1b4ce391cb6111468787890a9a393c1e783510a62012c1c287e90fde216c40387dd104a41ec0968e611b720da47ee8f9d0a02391c1ab837886d304b46dc87890d761b0473190071c8e141c010847306d1396e71c900d20361e2472d8e630a9a393c1e78447144d396e8068e390fce389c687829f210636e47b2804500c6393c83a8e5aa10704b4687506986a241a272dc0d91cb542061a78368a0ff36e413680f8a0fb0a6c0308f7302f615140fb8414a0f301841548fcaa07707e481d501f8a3a407a83ac7850f961fc43c490318a620e0a3f3cd0f20ea11143f390791c9d1f9e3c483bd03160d44298804b070a1fbc3f3880710b220943be907b2062398283dc5050d863f7283acd0f20ea41e671c90238256408a83bc0bf002d41d63c48d0f0a9a0f3c3c4818b077a289c2328a24a0d311241c2502984e60d2415e50278092408e6f9901b8536212a80cc5070a5a18242ad50078c7e148c8144ff18a92408a72dcff100d9209e3c288270ab51f8e2fd8f788f13396c71c90191cb61e241ca8577204e1e241ca90071a1e406c02c8e5b20d636e480e8e47069e14f43f1906900e5401e72d901b06b21e241ca83b31c8e14641bc9006881b103424f507386b2018c2298392a0e3177c273868e86f300fc1bc4f7b896e3dea836c6250ae5406e836901b00ae343a80dd06d0012004c7278789072a396c1ce901b1c8d20ae42d882a88330f6424f4415882a123c20c506f8a1e110432f506d9c9e1e241ca83a70732343c81ece47202300d4039478b90b21e2a419c84d106539760d8850d07da41123f1c789072a396c2bb85ff0aea140428a8e5d03620fb481e87e3100e20bc2d1857b202141ae0188072a07b14647238501207a00ac1b55069805e35723e2c86b0f8a) (ReplayFast.packedGroup 6 0x112473582a91be91e460278e5b03d241523c6c0a7013e013c02b83950a620e0c3f58fe50f1a151406a817f03ca028c03b8d568f1b0df420a47658c26181c716475f814e0df402b886b0829177e122827a89bf15240bf40a7821a036c3af80a71ca2216406a8d5b00ee027c1ca84152112395c360852f00ae15147d9818103ca0a1c14d8df1009a3d4c05187910f16200440f903a814f027c03880db0ebe015c2a5908902fe1f8c4258295052e0a1c80d809f07820d6408680d5072a423c2ef80a7080e17b40ff807f002e04cc3c68765021a137c452478d821a12245d28c49181e30c47a683e708962cb23b2c0fd05d5137e3b2878d0fbe1fec21483e71b29029e0f2810d00ae035405387931c92357c01384de8f27035484487930d761b043618e77205239d23c9c7931c96141c71f8821103e3cfc418902d0ee2353c6b28d61089614bc83845df8c2639246af80270bbd137e6af83e709bd177e2ff86131e461fc461e8c3b1abe15fc0ff8e6d05d60f9c2ef475f9c6e212c02b854b02fe0c940f2809f07820d6406d8395021a01c406a8837187a30ec7248e291abe009c1f390931cce137c20381ff0be617ec2f6807f002e092c1758e6d0bbf0d0c383875f09a63d7421385c70ff2140479f836689bf39a43f884290ff21fdc79f883106ce138426f85de906f027c1ca810d106e184c71a8f63212a355a725cdef1ab2013481e48379c46355403b8771004e0f9c04347938f161e4c40f88371c95029e10382df0346005c07680a5891a125420b4005814e001405250a388961a3a850c8210aad41d614d907502f515867d18560a13f124c24e8412a13b07a42ef509b899e051a725ce4b0a0e38fe2ab852d0a5e38fc8448e729c97392c29685df09c2155c3608e352112393284cc6c11c42422471850978ee20f9c83950958852216c3b850938a1a01dc01381b1212302247a38366a11f388c6aa83e700ee009c7148771010f1f7c7a28086a11b134c0a750858a72145430e8570a0f70f947cf507390b610a2830c6251f51413e1ec83faa0830ca41755011896210e27e1c6d505793e6641f90649eeb140c30685569b7b147c1bd4d959a9e04a46a4478d86f21e32452d0411be91d963b28dee8f1b1dc46a44561903e3d0a06fc4af07f5027e08680df0ac2015c427809f1b1636540398035005e00c46c98d450f1a22946cc478d80a23f0a04fc10d01be158402b884f013e01cc00c8035005e14fc0bf81e501c200c4452878c8fbb028c3ee8364914b14fc3b288a51fd611240948b0b087636f2452c1291b651e360268e451ab636dc71b807720223fac0518e550f1a11042878f3f06d503866f88def1a9e013c03b83e71eea028a04fc057109e158406f810d1f3201340398019006a00bc018809f01b603843b288a5208304a46dd48a58a62184c1c187e90fd63cfc3fd842b0a0e11bc8404765825236d2070ce291c463f0c6aa409f809a39447228d5b1b6e0d3c3b883e700ee03843ed87df0f161d947a288bf114a0224082809f01b6082c7124771804e1dc27ccc057109e01cc01a802f1f3140e67f287eb206b11241c050258bfe10a280fc50f210140562678327028d001e00380a2a0230f841f38e45200700d428c83768ac304342b08ffb806a3fde02b80729feb00d47f34fef8c4615ba003cfe5000d3f3e80283849f87009c3b885311f9d3f0602b886a9f33353c6fa8df11bde14c402780271f9e1dc27a9c4490896395a42dc7fb0fbd158642d8059109a3d4a2afc56109be157a7cbc4491a9d3e4628f907e9f1301644264f7389a2051a1a8cc33186a127a06fc10d00aa3fb40058019006a00bc06f8351023e04dc7b98f7d187236427bec04f1b2e14fc0bf81e5014e1e347f28f3f0fd60e0c26f85371c9a35947bbc3e706cd3dd63c68fe51e7e1fac81283669ee73fb40058055023e04dc1a880df109a00c40178035003204346ca8d5b1c8a36dc03b83e70a7e05fc0f2843d06ca1f6c3c580a486a3015406f884d1fda00d442d810c81bf04347f68035005e0d4400c805501be36646a28d9307ce1dc46cdc7df0ff610a430986071b1e21ac6cd40df80aa3fb40058123023e04dc7b9810d006a00bc1a88031082a365c14d854502fe079471b804f01be029c2988fe50fd60e0a7b9c055109d0d4602a884f06a13d8e71a83e71aad0d461a88e51075a39127a9c3b7075639227a5cf430a0e00ac4108f3f21013d2678a813c9e87141c2ad4f318a860e4a43fc5310c260e0c7d7842a8fe3184c3058e688ee30f9c7cf435187420e5c72440df86a236647358d5f1b76013c29b807700460e0c3f587f11fca028409b811f01be21fc3b84f238c2618447334e63891a12542094e618a32416a72ec4471c6121ae0fc88618a8a05fa42dc3ab073e391241fc483107d216671286131ca1215e26185d0909f152c1c9484d8a7a0e4a41fc487082520ee2a48fc0906b1ba441d482980823f0a346c6bd0d19207617b8f2290370e9483d48198c0a3972408c3571fe9203e1a88fee82a305447ba48078dd23e4209cc12f027104fe097813e8e071ba4381416582a205920b1c15102c50d8e1a7836286cb0d3c1b2436b869e0daa0a0c12f028104f6097813c827704bc09d438586a20e1238dc6eb0e351c8637587208e3b1bac38e48058dd23cc237fc6e90dfd1c0637487008e3f))) (q (q (ReplayFast.packedGroup 6 0x146c0378d3f01b2360400d8c37010a0f9c036877f046e3cfc2b883670a1e3c243698f049c5b36dc6f7851b01b236040428f0100de34fc7168e371c7f0efc6facee50a6a37d271bc2370ae538b66db80d91b0202140378d3f1bef14ac29e8ee51beb006c7d64df1848a0aaa6f7c51b02e200f46b14c3780de34fc0238c371b4d36fe0378d3f072a0ebc76e803b1cc1366e28c8edc9ac7366c6f440859e02358c0424d619ac2386a6b1cd631b33366477d4d9b80de04b469f4d9980de366469f4d63801201bc69f818b03123b2c7508e6f008200f401c8edd1bd236041da8d631dca012c6cd8e1b053605ec0f281f71b4e01dc8314d9b80de049c69f4d6380de34fc765901b024e386a042cf011ac636046cd80849b6f01bc69f83b91de1366e037806b1a7d02160378d3f010a3bec6cccecb187204ac70d478780de34fc0938ecb04de37a2042c06f1a7e006c6738ce5031606247658ea11cde07cc032806100ba3b9470d8da7024e01dc72d8de90fd209bc3c3816d035202120f9cd951eca13b40b9817104c206fc0f982eb052e05ea6cac1cb04d605b21bbc3bf06ed364e36c8f089b23152c0bf4d8b82e605c41358d87837e0baa6b1c06f1a7e358c737818501b23a826b2c3a31de1358e765806f1a7e339c6728c0f1ac63a82607cc0f039a05c47f084ed09de09847b281f3001e05f40d3829705d5358e0c58efb0a3630e40b98e1b04de35860938de8981f09ac6074d5f8ff610a26a7c3e7144528561b38f330ab520de01281ad02c10756292817280df3b2c0378a151cde0754137901b106d35161108fb10abd1f76241845883ab01bc6a283c11dba2854737803302e61494782843b09da05b47788d4f00b2339c6728ecb2036212c0bf87071c360a5414b81e5033a369c02682eb03aa1f746c04d5b85fe3cb26acc09307fd353e0378059142a39bc6a4c03320b901be0378d45942a39bc61ac0331fed29a61cf8ef08f23146c0b8406f9dca1e440378a151cde00cc6738ce5114a0f1a3c8c395142a39bc01980db1d42339c672852702e605c417f80cf1b4e03546c080771d961e448258f00942b033c77880db1d42285470d8c351b4e35140ab8a6901aa36040ee81ad1a923b941cf8797078a119c23b8efb0a120dfa6a4c3c108ea299e2378a6694d329a40278d4e94d329a46ac8d491df5356606d8ea1076e21fc6a7cee520363b2a6a4c0351cc1285606a8a1494d3036c750839507820f14772887f1df528566a2815701b63a846c081dd035a28547788ff501fe3b9422d8449073e29a250ac0db1d4236040d6815703ba03fc6a283c1078a3b9422d8efb0892061c50a4d459dba00b428980db1d42033c06a8da71de236041d581ad07ce01dc8484c498fca07d40b14c3d887a420261ac1871df630c661c8eca981f07540b64bcd88920e7c1c24b2d8a723fba41bc8371c35229629f851b10c306040bf81731cca05c242cc52702e520de0948de890670b640ef48038a4e05c2400c1cd02e11fae26390468ebf131c22a4405805a422c0b140899e8e02221ffc3ff090e1012383c54b017205fa29bc5bd0c69060e102854503051386102886081fb10dc32280ec814f094c07c409f80a241a2002c66309fd00060008005013e362c0538415179a2f2c825812901fa361a070c137029d029e0008d90813f00040028057082a15140c0829b1b210016000809f072a04341e183c11b32364c02b80d51a8a0f9c6cd87708003029c04f83c507860e540868707000a14dc02b853f02fe079406a84e1009e03847cb8d4f17462e941c087e90fd63cfc7f280a3025200046a48fab1ac6355c36b827320960cfc15e40e1809e01dc01380a320720382270c04f09c2392c8298380800b1c1c08680a700ae035429f817f03ca027c1e283951872365c027875f10023f5c09b80051efa3f9401387eb20123592400cd57009e01dc01380a30ff23f9421e87eb201236fa3afc04f1ab241647264707814e027c1e283c31c8a015c06a8d5b004e04341f380770a7e05fc0f28395082a07440ff8e252126394c30e857f210a1c1c6f8804d0ff210ec72a86d31cb11c1e28a805701aa0f0c6ad83c51c8a30d4619853f02fe06041928395021a30e46cb82a105d601c43af880301c61b7c07a87071cca17223afc02707ce36dc21e83650fbe39647a28707011206a42e44537813e029c1e1841489c311246f740a7813e0e54053837d009e1d7c84480d509c239ac6af853700ee0e0c3f58fe5014607947d9841489c3029c027809f072a14c41c187eb1fca1d7c02b907509c11fb682580fd806203f2270c10d009e0e5429883830fd63f9406a908901b620dc42c84e1100201dc3c880a30fda07947d948018d8235923f6c6c11ce51386027853107063e8c40f87ed10021fac4198fe52112015c2ab84e109c6427445285451f6606040f28287014601dc6b28f970d1d229602783830fda20043f58fe51ce635846fb844700ee1a3c08180a090b3013c29883831f46207c3f688010fd63f9402b90991cba38c46aa855700ee138c051868f03ca0a1c0bd48378c261d946aa8fb300ee41f23eec077004e1f723fcc0770fbb0f9c3ee47f7863a0d323f8c4e121391e4e28f878d87f20dea3afc75f014e013c02b809f072a1e3471480d51abe01dc3c88e690a8a05fc0c081e501463f943f583812012) (ReplayFast.packedGroup 6 0xf7c056807e9cb316dc2d584fe9bd312ec6f44e578afe14742e34e5585ea196437f4def860637ba725c08f1c95394e0ce8229017217ec19682069ca3087419a4e4d8bba1c7a725c08b002d392628f905a9c8b3ca437f4c0f897e303a71fc3351c6f3c6c3804e2d86061d24258870c9c371f0c3ce4def896237ba6fac54502f937be3a68d9a9bd319f438e4dbf83b214840b94db7871e13fa6d3c05d002d1fc627887f09b3716ec7a04d998b7a024c0ef4d9580c63d426c5cfdf036d273618c831b1399360618d871d1acb3c4c09f483d907a09726b0c2831a7f0b7c0ed4ce785b2076a672c4ab0ca21bfa61bc59f136530c6344871c981f0c5433f871c94d308fc3e248378a7215ca418c53f02f9209e292816e8ffb07640d085c68fe313ec2e3478b807a05b23c3c0ff0cf20aaa3bec51b02dd1b560b7816d09da00240bf45858a2620da29ac51b09d300cc0b844e187863e22221c519205d011628b804488631f243fe8442880b10c4274418380ba060a022c5390c461b4c2b8401b808a0cfc00d4377898a1cb21a3c441203d0cfe02e84e0852b00741d98c3c840700e40b8401b803636620e8c03d1be9029e053816281f7144c20240e58072037203ac52700822182037c17f1cca060200dc0450a8a006c6dc8eca803701bc69f8d6114d201bc69f80751d42062c6d380450a8a011c6738ce501ca0184071817f0302080c0ff82a105d603ec737801f0a12006c036877f1ebe10140b18edd04a63d9a07dc03d04ea3f32072ca6900de34fc6d3804700ea3a8470d80e501f23c14282806f1a7e062c12982950efe3d7c0e8816301f5074603781d11a7d0a560378d3f00da074600f80fb8f0e39ba072c0e504e63b2a072cda700ea3a8413c8e6f0036039407d401b80de34fc0c58037007e360476e80a3076a1e9c3c1801a81cb01142a28ce719ca0044072817f0302080c0ff82ab05d609cc19f82bd0daa3c220e0c03b06e9050e291837a8147142441b40858a620ea400f8509104d01d602285451b4e01bc69f8ce719ca07e403a817f02fa003c00480850c4a3bec0c48ecb1cde0a5c14a8d9505d606fc044c585034d021602281f90a8a05fc0328ee502fa01bc69f8ce719ca021427785fd099a0ca439681431df6028c28d85191cde3b7400f8ecb052a0d1c11d81a903823bc46c083e700ee02246fb4143808a07e42a2817f001205f40378d3f19ce33940c48ecb1cde0a541a38d951b0e08ea042c04503f215140bf800902fa01bc69f8ce719ca021477d81891d9639bc14b82951b1502160228def1f5101d602285451b4e01d477d81d10c4a01940308ee51c36028c042877d1f463b940378d3f1b4e011c81a40a380de34fc1ca839d1b3615ca03acda700de34fc03a8831010b01bc69f8047003636040518e6f003e01b203ac06f1a7e369c023806f1a7e1df47d1804503f215140bf80651dca0ea481840459e02021403a8efb181e050c73780450a1214b43f840458a6a386c0378d3f104a1e0c022401b8036011c036414380ea3bec780878b02861e0c4128c0f1e0201d477d852d010a3d0c2ad8edd0a0214140208d64828714d470d806f1a7e01161bb8045008e369c0a1806f1a7e04b46f48ecb05363d421bbcc0f06ed14d6607806f1a7e14d46c0801b010a01240368ecb186e39bc03a8efb0efe3cfc29a8d811de21dc476e804100de34fc7808085181e012461885051e0a14047bf4279807a09e40ea4d638a4e358a6b2cecb1efe3c126b1c04120b530de0378d3f0092303c29a8d811e0201d477d80850a123bc4618c01b0a5a181c413c82700d9303e03a8efb14d301bc4188d3e8a6b01d477d806f1a7e14d4418c3bb1de11e061f083668a6b01d477d85351cde1424780852d010a1e041bb8783104a1fc62ad878b8c0e3bc23c0c06f1a7e011c0658da686ef0ddc042806f00da34fa29ac377010a01bc69f80cb1b4e011c03680cb1b4e3c0403a8efb0a5a02143be8783014620c44128ea10c121fc42ad40a38072028a1bbc01900de34fc00f8e6f003a37a40958e1b1d96038c13780f48147339c6728c0f1d9501d60378d3f01463b946b283771dba3c040518ee50a6a01bc69f8075010a339c672805d0f0239bc00f8fac8f03010445243779e02028c772853500de34fc04280211f59028e0378d3f014601246188e1a8147358c778806f1a7e0ddc0518019003e00847378edd0a360efc82d437780de0ee469f40a3986e3a847808ef10c1602140378d3f00da1dfc3c08f3f0ff60ddc0518d8086ef0ddc01e803f1cde37dc76e437788520f841f38edd0a320dda206c4090819028e0658075986e3a840428f0100de34fc6d3804703d23b2c7168db71f461e2c29f80a300ea01dc6c08a691dca0194425817f052e081c0ce8e37006e025c1f08ef10c1636fc03684290ff61e0271bcecb00de34fc61c8d609b6f3b2c716806f1a7e011c042877d1b6e01b2716c06f1a7e006400f801d1cde37a46fac51b1b2709bc0b94a6994d2396a6a7c51306cd30de06c8d81010a3c040378d3f1de20ee46fa8ecb01b2021461b8d4f1b2640726a7cef11b0201bc69f8edd07fe0ebc6a74def9b263b2a61bcdef1cde3bc41ca806f1a7e03646c0801b186e0214780806d0efe3cfc6fb8e3f1db937de2898f769bdf01bc69f80d91b0202146db8df71de238b476e8db71bde)) (q (ReplayFast.packedGroup 6 0x2dc2451c09901b9088e3d3907d0446228c5d18cbc914742748658223192641f42a287a70266124c24c81350302228c290803302e6005c1ac8cad18f63fc46dc8f8304de0abc6668c1d08be33245fd844d0d7a110459f48a38446422c84e90cb1926127424583fd05ca0b4c0ec8bb3021a061c4518a1100e2283c1b08a12844742748658bab175a088c1d083ad191d088e5d68bab20fa15140bf81e51742174c84e90cb0446323c863853120ad088e09a8133176e005c2798bad21162eac309907d0a8a05fc0f28181067e2e8424e848b213a432c1fe87a705a6124c16d849902620f9c3b888cd114e1f7c30f81870f721fec21684d3029e0cc41a682231fe236e415681a908be05d40004bb7a1162eac30987a7213a432c83e8ba317420b94169803303b22eda5d6d08b1756184c3d3909d219641f42a28ba302fe2e84172813305a604d41ac8017006607645d68bb7a12e00cc86490d100e2283a5d6c613075a17b486490d114312eae3d3849d0916427486583fd20fa2e8c19f908b17420b9409982d3026a325c1f3909f06b2005c01981d9187606b448a4ba3867e12742498ba2974341f43d3849d09260cfc5d08bb7174742fc2094ba1a11641f419f909d093a04cc2498135174200cc5d14ba1a1962eb41d68613093a04cc249813517422e8e83a801697432e8c0c390cb175a00c45d08bab1fe22f04297843d1e95434664b8187185d433e1ac841097672ecc0d6810ca19343245d650cd8c5215c2865c133026a0d5c01a8016a19306b46174b6d893a0df45b648a3826604d44518016a18b02e406e503380da1dfc79f903306cd427684e90c4a18f327c19f8bd0a18b1274249841121870cfc2094df78c1610a22c2c3af1bee1612860c6630c8d42fe28a83590afe3edc30e854b093a122c17084991096110c842869507fa191c33185c68e0f36443838206814f1dfc7af80a69b0312fc6c050bd8a2a0b8424c857f210a13fc36b86d10c8d42ee28a85729bef3cdc6fb50b9a11e3082615c185185516160c28584a16f42dc1da83bb192542de5c383ad16fd02166478085185d42d67d68c8e89f713ec2e7408580960212859c49d0926104282bc077009e415a051c187014542c601f8fcca15b012c1c250a58afe3eda845cc4f026604c48458c11215a429485850ad982242b401890b182522fa2856d0ad182142be29786c10ab942b60958b76a157141c2848c530082309a854c16703b1429e0c48c4f1b26309a852c13301ed42663b887df0ff60f9c1d68428974f0f1482d44f589ea173a454c44716151e9e45487a7174e314c01f8be9006a04b45bb4ba78f4e2e9c63188a9213206cc6138033007a2ddc0968be8a133122c24e835f08061e9c5d38c6307da0b4c17281df122941667d3836696db124c20947a796da0b4c17281df1152429464d87a7171e00cc82c848b093a100c5dd8cc107ce24523d3cb6d1152429464d801917761e9c61f803d21311e9e0c285850f4e3d848538df71981429e1d78cc0a14b00d45c7803f213304b46004b6d91520b4c17281df21324294038848b006a12742018b6d006a06c48318a6508e229b2852c2d305ca077c454909916da06c416982e503be12742458401170e0fa448a4b6d893a122c5b68035006600c4201905920c62e845d6843d14d9427683e840f01b9426684c907ca1270fb48495099867e019c06e5095905e3d841b3507d85ca0b6c83e90918172081a60acc1518e6423e14d8fe2981b04cc098812718563034845c29b023941f624e84931b22104282ec1e90441416682e9059177541760d681b1187d22a616982e503be1274245905d18c62e9c83e8401184e06cc45483e918b541f616982e503be41c282ec2d305ca077c82e507586b2104a838c133026a05c42798016a0d30c3419b48a9826604d44548016a0c7418c1f483e51759418e5d983ed1925417624e8133091604d400b835709e6100c82e8bbb20c605c461f4fad8a623eb2831c357193606b445483e719814176245849d06ae100c82e848b093a0d5c20181af1152418c5d683e51765418e1ab9062a0bb13cc1ab905d036222a4831c3ed07d2324a82ec171174541660d78ba280eb152c032807482df09c40b745a98b5216d427f5055894e3cac380505386120a2c19b87c30fa1160e37a8583093d40f60888117002d40ee0d18206a07316cc2d384fea06b199c33784fea05f13dc2768674837b12542478458837306f416181b8a0533c4478a831b1e8e04fc2e980990835343e2638d0f0835407e190832f0ec14026059839108293ff629281749feb0cb47f7c69909921cb27f2c0b90bda08c41034e478e761a647234fb18b720fea7cbc7411f1317ac7be4f7f898a1cf47bec32d0e1d1ef632982f70b321bf443188650f7a1ec412d433b86761c723a8c4b10ea13dde21a80ec9ecf0e442e84f6585fa3d027b1c05d02f53d6e0cb81ec9ea7212c20a4f518bba3d1e18d84bf0e3d3d161ef807e9e4714840b847518ea23d02784c4f71ff93c162568700835706ac12c4f0185363bee0308f509de302647ad4ee5899a389a76ec06102f53b2e290816e9d431a6c39647c18ed61f04145425b843205640db82c904b539de2ee871a9ceb065c42e8e738f6607b2737cd5d0829201e25688069cdb17b405c84169cd71d24734c66b0e19399e2e9871e9cbb) (ReplayFast.packedGroup 6 0xda6289802d06d10896112805917410fe604985c6844b0fe400c822511450fe65dd8ba085b700b416d4369868e095c62443518196228a0b0c02d0a26058200cc019044a2eb200cc35900321e9a16dc3671e6e0582112c49d0926012606584128033002400c82e505b614fc0248225040e05fa112c00902eb032c11140498102006429f8493093a00241118175040a01242094175801a1454169848b0afe187427f85fd1842171c04a85c8809304b40244085801214f4006808105ca0b6c85e8706809300640048223010200dc29e8bed187e302200cc06701022eb400c83951e4242dc00c8bad01020e547908c97075e32f200ec039002d006600c8bad026202141ac87a7003a31fc02490b8803b00645d6801d192e02141ac87a7007230ec289803717fe01940108b7500da1dfc79f8f5f0b964202042c01d192e00845ba8081026a32c402580851876075c01c809707c240ca042c04b003a325c042803717fe144c025802116ea01b43bf8f3f1879021600e8c970a2600845ba813500da1e943bf81a91e7e1e0404b401d8102147c01d878c80332eb40338b75010204d4042801d0032008400f8c4f012e075c1b4401d975a00740ba83590f4e00ec01b849882eb2eb400e83590f4e00dc0428bfb16ea00745d68507010a05d43bf8f3f1ebe420403283590f4e00e428385ca82eb0d643d380370072141c35b806d02ea103c662901918b505d60238bd6810b00745d68b75010a05d4004803b006e00e41a8861307f2103c24c85070d6e40647a1855f1886300c29786bb19da321414e8fcb03ca0de43ef87e50f7207d4112816306621ea235bc009026220844128f3f1ebe1e0c840806d0092172c5f2908f17d9172e6258c0c893304c45f9812718290fe6309803b007200dc1ac8b75010212646178bf317a21424023806d0efe1e0c7af882502c6156c12b852f0a5a328c65383f9193d12663098039006e2dd424c81310fca3cfc3c2882100da3d0c02380490a5e2f245f082a91fc51266283861316ea420424c882108e6157a24cc50721022dd47af8499104a1e0c03680471796312c5e344999ebe141c8408b7501023d0c2af852f0d7612645f38c0702c6094c32a8c050a3a1ada24ccb751e8614bc80c8f5f0a0e42041ac8081068e312c6218c47188a0fe62bf863f0a3a3eda1a8cbad010a05d401d8039006e2dd46138c5321562fa40658bcf008e01b43bf8f3f1ebe312c8404175803a05461ac87a6810b2eb404080190042007c3c98bdb185d00765d68b75010242cc2bf8bc102a20064010801f003a1264309835107f202145f9852103ae05d41378c7286a304d41a84499810204d46278351812e075c6de8c2e82a3054462f8cac82a3172c5ba81510efe01b4025804701962f4a0a8cb7501021274249848b093204d479f8f5f18322fdc7cf83e1012e06a40eb815118be0d4260cc79301012fde5ba90b48b9702042bf808f012200e401b803b16ea04c42e5877f00da012c0248c19211e31da2e5cb7501023d7c5fb8bf3010a30bc2ff850902c6172c12b851d19452fde7af8f3f16ea141c8408c5f17ee30cc625c0f302c52f065ba8081026a315c0258531189601b43bf87831e7e3d7c4128c6318de025c01d80372156314c5f4855b1fba0d1c2ff86bb18d2397c5e04c6f87c20fe462d8f9f18a5318e5ba80810352075c0a88c26989704d46254c5f96ea3eb2627c3f91925312e00c8021003e314c61383f903ae025a5d6c22300ba2eb2610cc2b18423e12615c49305b60b8424c86470e0a1cb2610c57f0e46187c2fe4bada13e019c111805f01b92e3e79c870096eb02045d68b9d16ea30845ed822300ca2e745ba8c2117b6088c02e8b8e9843308462f8189184d30860c5818518752e3e5ba849d0926308420d4b75973a2e3c4518b7717162f6c0c38b7498432e742a28c2b1b72312c0c58185184230ec2908bdb044600240b9826f024e2ffa625cb9d1822317c0c48c270a422f6c1118009214e049c5f44c2b98fe062c6274b9d973a2f6c1118b8f00ba03725edc03917b52e765c7853f18562dec61f8b9c9857318c6138c2b0a7e312c61fc515187d318e29f8515030a313c6378c3f8db2433214ac04105292eb624e8493175a323c24e849318f530063b7906e8c5718ac29f90ba97b714840eb817097830b4c24585cd0b9614743864b8f81b62e3c5d04bbb80a6427a5d0c0d504452e3e24e849300a62e8214ac1cf1e45035e01880f68103330406b835701022eec01d82950f4f04cc09a8065002d035e06b82958f4e427a06bcbc1187e326c289802d091612741fd87a717b602045dd813501ae2e3c1d7804718c601b43d2877f03523cfc04b8037052a300206bc2e505a604d401780d703b6025a631c7a7178230fc24e8493030a318c0328c8f90d6105a3d2c513005a1e940b04bc1893a124c5e08c7b80ba31ea5e0c081177600e424e8133092604d400b835908261e9e04080cb177502065e08bdb010201743d34bad83ee01744358bac8f4f034c3d34bc18132127404084931782088c63dc06508252f0604c849d09262f0420b4c1d80c20a6c0bd4bc18132127424981f91746104a5dbc4bf027d216e42d8366976700f48384bad893a124c5d1841097573c5c19b4ba380ca364243fc3a110fd2e8602c8412914f12fc6078f131f29228e11188a30166)))) (q (q (q (ReplayFast.packedGroup 6 0x39ca87ecce5132943ee1878338a1f3132c0a350f78d360aaa87ac56d0dc915462a8861aa1e7133c82350f186461d0c1a650eb864643aa877c4170bce13fc2d4852307f543b62f2872aa1d71d0c73750c98a72432286fc5ef21bd43a6416882284cf0b7c13381da9f071bbc3d3884909a215047c14ce799ce0d32873c6ef05fe312c0ed848b04e21c4a73bc3111ced439607f8b98a13b0bfc0b3909ca1c715142fe50e18aa639fa86fc5f52069437617f866f0b821c2a86dc53f0ae143664d485dd1265435e2e98f46a1ab0e2420a50d38ac61b8a868c4330d2619946764cb19cb232c427f4f13863612fc7898f46a19f3464866cdc9024e37fa67fc12919fd432e3118414a19314ec39850c7870e42fe2638410a17b0b7c0ec4ca7898e329a85cc54900ba05fa85bc5711f5214ec3954f9f8ba63e7a383c4cd0f021c1c38750b5897a0c6c5dd810b1e2542ce13282eaa157015409150a78a823c24358509d805e076284bd085078d423e6fa90070e55422e02b8180987b0cb461e507d8d361e9a83bc43b1d6141d662d8d18a0e312ec5fb500d84560674806506f86563c72806c32b2019415e350811905554156081828ea06f12fc7ca50339cc6115a80cd0070fce05ec030845aa02f0cbc39d8e6e9f9f09147918e650de63f3a80ac309066d060e268832f03051bfe17886fea0271aac398500d8bda3d3a801c2ef12353f6e2dd87470f253d2e2e98f4a9cef19fc73b4fcf9cca1bd46064fcb8ada0f3a61ec5f70be230f27d6c5bd03b9126642485e109313e861c483c8994f329c22b4f9f8cf21cc27c8c3dd0bde161a7c6c38707913e0e7938f849b0f055c13e41839b0e060c6234f7b906239fa7b9c2d903c139be2f48e6e9eab16e43884f4b8132411a79dcc3110e93ce61c3841497070b5c16f8b829e273c4c09e478797821e1c09e4ca38456067419685eb0b9615246514ef19e8e3bc45db4f2987da3aa2792c6f503420baa791c2ff02d219b413e4f218d36353a782c599032e06da737c4cd0e1d030e39d8f708153030c0544c3b9e2e04f25bbcc3b16ed397e42f8700818b031483b40c18266091c78e40bb818202ea72ac06102fd3936338827e9b7b3cec2d14c63861a318c3f24da7861a2eac3f24d9986160c344e94d9185fe0b7c13281d89b0f41e47aa805d07e9060e0c18f5500c2051a6a7c4cd0e592b5e16f82d104f902ee05d801693c32b5c08289e09a7f12ac3804ced8492191a600cc01068d333613e827f007a05c2664c59914dd3316256898899831a648064cb187ba161a656c247002d30f678e824909fd1aa63548c3c994f12542084ca39926081a64fc03b07a1326e7ca88e6992f0c3418489e0951b0c2c5464c9380ba0602546c3091519323e12482ea990b0d5c1ac83c698ff13c427686b498f71a7c1414c7785d6068427f4c7386b6433a625c2ff189531be0b481dc98d32eac7ca4c639e2e0cca130c2ff04c2361a62fc0150245316e02b817a98af067417f80191e4a0762629c2c903d9313e0b381dc9897076c624c26105d5311e268832f0e6131162fb84fe988709840f04c3d8d4a13fa61dc69b0fc530ce1848f2a98631de419b4c2f861a04fa610c32705d5200601c88009833042c25e813c982b165c7824c0d82f213fa34fc2df03c11a5634a869f09fd30262f185e709fd301e2638416980b0e1c22d4c038dd63dea451c4c311450a4e1cd829297ff0bc482a4bfb874e404a5fbc3191c992e4e1ec8b9286a314b41a840858a2202122c2c01f0b092f3611b8d988ddb01445e6402b805630f22bec6ed0af90f5e1a983d6978312fc5e04bbb862a2eea5f9c4c3208d2fb62618b6c8f270c043c94781899a1e025f4c4af20fd2f9e0168d4e82df14940b74be589563952221c53d08852f861d99016868f00ac1a34bd78a3605ca407c051101d2f4e7948fa09733133c5cc43838a460e0a401c04110051d4617e875097a30f14801484f80ca213a5e7c0411fb52f2e18d8f151e2212fc5e0813d0cf203fc22c4bc9894a108426b4bc786823c840ec4bc186361c725ddc4bb18612eb625d830f0cfa0cec15f4ba1898a0ca43964b998656031c0a34b939f220ff25c1c24700f52dfe3a18e2696f7133419780b70e6239bc1fa4b778ec62ae25b9c73b10912dc608c901496db12bc26e48a3882e121c26e47e5897a041409e47a989721bac26b8f7b1012174c78a8f8b013204fa2e2c3d90966171420047a789a20cbc39647a59f1a135a3c9c66b0e151e362f4884880f7081c03d8da68f0b0bfc69f827c8f070bc467247818bea1a5c3944769807e3922383c5ef09fd1ade3bd813e8b970cb42f5872a8ac31a5c81b4499865e1344424872d0bca40da1fac32f1ee50fc61f883f5093d0b1628e90a4852714c4010850705263f7423984691f9e4202149c0211042207c79f8fa321021194856429185260b1414840fb9ebe03ea1c1c03f06f50d462818768844b146422e401d826604d400e408584ae058a00cc019044a0e0c1a88b8306b21e9c0428b7a86a30d445b64383844a00645c3835116e22ddc4518b7501022e2c30983b709322e0c1e7804f0a623c841c1856116fd126600c822516ea0d643d38b8717160edc5bb86131146002401d803716fe0f445b98b7b087a2c3c7a5852f0a5a2e645c985ed053a3f2a1a8c019044a0d4216dc51305b5) (ReplayFast.packedGroup 6 0x421623b846f15e1393625384a509462c9a62fc27f0c7e317a59fc46708ee11bc59f4dc79a2204b46e14c5fa21a3932007c00f18bd36ee18b915e8aa3107c2a8433d861e0cf46f440058f02133400285ad1f0d314e19e8bf6954b0c3c1868a06800b00148bc82cd0e59214e429894693ff0c8c847485393fe2ae4191908f13fe1334750885113522ae40a483230e5a19e46dd82fb04660d3414f890111ce214c62980f903e242142a98dc704262a92842caa916b2084c0828da890a726ac2a989ad0ca61b144298f151266267c7adc3170fc936ee4d489ff099a3a844808dbb05fa3d6a6ddc9ff099a26a4750890110a23d6c4138c5301f207c44d585531b76056453f846314ed3d6e4d589ad0f7a246a765c20b1eb53a9e897887093ff27fc4a34c9b843217747ad49ff935e27fc4ac823f0292239c25f919d020644ac64d49ff93fe251a752c8031d963f841ff49ffa2ca0c744d48ea70dde0bf48c1834d210a26bc48089ab21b2154c4ff8ea512654366245917316e942168b28ea705fa26a4413891b1202056410c8e329d4b17741098ea5210a3a72753c9a91d4e0bec8b34ea79352459418e8149230246ac4d788e7120226b44d582f50ca63a9c0ce8ef110ba43f2753c9ab0aa626bc49990d904263a9474e8ea71e1245228d5c9a922cf46ac4d65165935e08b41198209029226a447389331236240425f819702b20bcc8d589ad05fa45940db91670f5946ae480891b02b21ef48d582b113553f4e7d485391fa546ae2cc91aa9e5f2fdc7978c14a3430c548d089aaa37b3cbc38051bb841e24ca4ffc19d210527864ff89e0a33f0c4c8cf48698a2a21a2339c5250ce546e629286768c8b183474b42a3854619128dbc40f078d42de2e086690e153e0e0988f8298a70c8c17e90b70a2e1454385464581d21914128414181fe0502147c313051d0a36629828ca36b04bc47351b38a3a19da8d8c33d177546be1788be5235b3c6c42a516182064582842d0851f52145c3855125862a4492163c325058d2a065218159150146ae7668ecb1c85209e4138ecb0e15460618e9180a3070bf418e9182a33316648cc425d85da09728d4c11917310ce61768338907b0bc43804703907a1c0a8d3c433093d4696349843308a9468e349869d1cb1190e2a38642a34340dc33f919f8f3a1f0c82a519d86260c6c56d519b832e0bcc3b551998ca61bf282ac23f20a91c0e17a8702a1ff0c6c87f519790be305289bc6591da109563d7876b04aa06da599ccc916662a142cd8b60999344dc2cb8cc8a26f44dc540470d8606198c386519586060baa2e3c5210b8d464e2d785c10d5129a61888a68a323133427f86a90bea1cc28c7cf450e1544ee18d913a8f13120c3c44f3b861e3cea8c6c4370c8d414e11f9052a3171bcc12782ea9de33c547888ef0a3130bb48bf5125897644928c3c387079d461617a8c14a3071d2c8c0c2b106991a260848688a2ab45543e6517f861e0cda8bec7cd1e2237a28bac67f22e945ee184830f15b545e62b09171896645c28bbc3d903f2105a8bac315047e2f0443787c3051945ce2c48f64a2e316fc809c66908711c461949012800b12cc388870d0b5a16fc00246558caa09728b7c53d09fd45b625985b920fd45ae16782aaa2d31cd43c6507d8e6641f28b3cf1117ed45962c4859b0e2226228b1c73f0e593c861948f20a2c30c4c8afc7bf0515353e194869b0e7e353a100c73b20f901f6100807c9f8f1cfc55c4689862a1a247e38bbaa2bb0c34199515b83b214840b9515984960baa8abc19d1e5a076c01c8bd6a2ab3c545db5153831239fa0b9c03302e50b1e78a8f110f0e0b7c77841f181e626520f7c1f1058e07ba8a8c51b03b9453e32486de9de30c6c7784c19862630628a6c85d1009452e8038df50e6121660208858851f042c25e828f1c3604f2117c22f063e0d328a4c5170ce53d160ef81db00720752330c187030a347a32ec039006e09ea271c66109c61972793c4cf1e8a3c9c00b4c4585de06da2f8c5f11889451e7cd9126a28b09fc01e827ca28712fc18d813c976f0c6c5db5141806a0ffa89fc7870f9944f628b867109ee15c289dc3371e2e40da89cc5c9221144de2cf8b2ea26b1344063913387b217ec20b5131870e40ce263903293ff042408189fe8b9314742e44f3b9e761c7a88cc1a31e8903160629118a25f1ddc30a512d9d0238840d98d66a257386c1454d659e8e0c6c25f8d64a2530624688512784f644340b851258d121c82606c66d0cca30320d2c6f50349448e25d871ea24317cc2fc84fea23f3c4486b86eb062604bc78a8f11176e0a2404c87c5032a081a88ec115021e005a88dc27d007a3e6a88cd03b222f05dc00b4289862a12fc5e082890279323e3798c8e8113421c103407d80fa022288ac32f09a21cc4229c3f508a610527c1c4b30e2216b47c151138c961d9a552caa908d22a92888c435093d443e17783389b6f105c20a83dd1b6d415e193905695df2bbc2328af484074434101827a9b0f19246c34787897e0c6c3c34ce590ba33923c3cf151e221e1a750c3291d41443613d852504fd442e33c845ea1df018c09145e387b2105c2f190ee9fbf3f7c3814c21848a3082165c7a10595442613e85211999441e17b8ce4a20b039c07b5103896616e43895101802a03da87fcde910e61e843f24e738632)) (q (ReplayFast.packedGroup 6 0x143c5a282db0a763af406a8d7507ce0d8c3ef87fb02fe3acc1e190250ae505fe01383e71bee3b3c6cb805702fe0cfc70581e51b3e01443fc458b9b2e382a273c3ed004e425440c433b8da21b3471a8eb082bf057c28c86d10d9a47aa16dce4102bd0596016816482bf0b6c54085190a2a15ac36486cd02be28b46629171144a283c19d8a2282bf1b3436486d10a322d1436686d10a36390c36686c90da2146c28c82db0b16057c0ac82db0a32145428086d10d921b3435d8ed11d623b3484087df0fc220b4421865b09ce16941f28ebc8b17140435d8ed11d62390c5a2802d09c61dbc840433b8b36332216dc6cd0da2146c28a851915020cec7588ecd1c86165c2cc82da86770cec54086cd0a761b24368856b0a36145428c8a6515be08747438eb11d9a390c2cb8be70fb63e8c649884b200e367c75981f91cb63b3a19dc6cd0d921b442b585190d360cec5a28b12867719e436686c90da214042b5851b0a2a14645408a65168e2b7c350869b06760bc41878abb144e22fc4608e511d623b447668e430f9a193c2cb858b1e222f9c38d87db0bb21d9a55dc6cd0d921b442b5851914ca2a0456f86791fcd0cee55e8a1f1576087419d4fe78676087447c4adf968a2b7a5a3c2530a023ac47668e430b2e1664016905886770c3c25d833b21f52a0654086cd0d921b4428c856b0ace2d145874a8195021b24368851b05021b342b585191d6247ac018839907663acc7f38d249503159c54086cd0da21464561907723cd2a0636686c90da215ac28d85670a2a14645408b471c8244dc58751e78d9a1b243688ed09c831b3436885191d621b443668e3587563af2540c793198a10e4258897d120638d48f38a8108d62b0a71ace411c6a10ec4cb4a8195022b2a8f3c159150211ac53c4b478ace15ac8f38b1a94cb14542b586c90d9a29945a351e788e22d325a3d1e5168e26027ffc1591c412d1e8f2814d08ea11c45a34a658d9a1b24368851914ca2d16758843b1da1299653285671ffe05345a24fff94ca159c2b58475161d3e9e53c859f1645339e24684dc9993479c7834a779ba204b46904a6b85f247241a64a679a423a040c28e3c94cb1b3436885151d9a1b34532856b0a36145428c859923d23ffc53b8a6714d529de23a847114ed299628a85670a3615ac36886cd23de05342cc85971992339c23a8a6499933324673c23319cd0dae7d3836aa3df145436886cd1d9947b642786a11095339e17d8ce6a3d734941d98eb0a3d3024c11981dca3cf10ec76f4a1b8b36286a7ffc4af1ffe13728f2c2fd0e152f4e176821b0b322f4a621c2ff05be310a344c23f0d1145568aa82bea21f086c8874c319862204a5c1c24922422e0a71bc2f10436166471b910ea31b19ac8e640058e66001288cc32d0e5542de17683369a2b1ce44284d1380ba3dba1d4cd1508290a4e68983b507523a22025c04b052521fe027887e998b0c0c85b4085894e3312014c02901090b9605f9118849f093c8c642d385ca00642c482d303bd1ea618d87a89ceb084c73a5029897e40a212dc2f304b52e3e2538b8ea3c711d48f0c46f12ed477e23a8962a31704cc8c551dd8d421152880d101012d476e187830b06122a42461c4cf016e411a45ec0cb20fd118646184611179397e1788e5ea3b3124420951d7861a1f928eac84f0829474e248849b082d47462638456a39f018c1c947998f32135a68bc54b09fd345660383929a273a2c1ce8e8e86eb31ec1ba4cb189fe0684658439b9a2e344c1cd8d14a39b0c0438951cb87be104a8e4c2d7059a09f28e3cdf502fe0c9c08a909a9f1f12dc1878f8ea38b0c3c601519da33a31428e1c491093610428e0c51f008530860988c20812b025463d83fea33b2df40c58c80894712942518ae4a1f70bc487d51798a42173a6bdc1af035a35ea893d1bf0c6941e628b851b04f91e9625b87a4a09311bc4ce4f2b88de119c5764b4188de119c5a04b5588de2d52794c4a50946261263dc04118f5099e17f82669193129425188c89e4f0c0481a871298ff120c7954c7781ee449a27dc4f109f531ce83c84548ef70b5c141413b89721dec09d47d98122005a27ac4ed09e91ad617f8c768d4b11dc4bf41c58bd213340e2919d208d12d625384a31335071e7948eb6838b07142f48b7b22f107162f4919d09a61cd425a87430e7607143178231046e071c266841707ba0f7c0d3841507160e1c24e8c7301b60f440a783f501b21a9463f812300160dea352c3f50de2043c79383710d51071626985e9233a1d0c0e281c7988e053a0e2c5e9082a1cec3a18735099a31cc20b849d07ba0f7c86a838b070e07141e1863500e21bc439287d9038e053c1fa90491f360a020e2c0dd029e0cbc62383f52092402c35286b50c7e071414046a5848a1a9462f84ff05fe15a464f8096a0c7418c04041c78a42071c2e74d6185fe35820e2c039012e005c17f81c52315071e17f81c702ce44328dfc51f06e546ae0188282a33b02dc8bcc4d30e86053a8b9c3ed14c9312617782f112411e663cc813c84d709ac62450418de209148204c7b85fe00ec01f8c7aa2cf0b7c1688282a2cb0e4c27b835c962311dc23784751621457e1e3851f0b9d2bae25384a515d5443665682eaa1fb13dc27686709e57121c2084e4585e239124fdc47708de27ea3c1c78305e23caa86cc85f100d) (ReplayFast.packedGroup 6 0x10ec02c800315020f9c1b1861310d631921cbc3590dea1bcc64e8ca10a42150c27f4287850e05bc64e428780a614b400186070a0e0a1c2ab88211e7e1dc40b78840850f0d6454086f30d760e5c36186c119c633c42e387e10a8e39620b8c0c902de335a064c053019205c41438c99019e2f6406d80d518c2424c5dc4287880a328437986f506b2150c27f8525174e3294001860d0a060164029884b050e31d480d8ff1182e32a4297863d07c5101602c8ba3080a1396435842983ee474a202cc930a4a014c2028c6b19d60cfc5ef909301aa2efa202c00307ca18342c48a81080a18d433b440588760d8e5d185ed164505c6064835900062a0402986f50de62e345ca8b810c1a150c1f284ff0a4a2e5c3618171187a3dd20b8cb8d0a5e2e6c032886b1fe24674066c3d114450326001805301922e345c0817116f203345b787710fbe1fec3018428819b174c06691d282e3000c0648b8107ca0d3c5c6852d0a06180c2e9858906b22a0402982e705ba1bbc171849704121014273863515422dbc5198b390c8600e48ce805f20363fc403d8b8f01da2e6c5cb826f06c6196455f40c98006174c2c48a8100a6192c2818171041218d428584e70c8603242d1852509ca2efa321c2090ba60b9c16e86428a17082430185d305ce0b7428580c90c87081c5d1450b8412162417382d503be2ebc1f481b114e105c60018a8102e2149406d864289cb139428546438c06174c2c48c550c6a31ac1f2867682e3192c01980030c06174c2c483591502014c37a86f309fe05c42d181cd18aa18d41f28389160d168e01981710352140c00186b100a6190c56f8baf0ce60fa41a890e90b45190e0198171035212441ac84890dea126c17486430a5a140c001805307ca168c417882b1ec220843b88f750d822f0a325c0330006180c2bd858900a6326428683e50d1a31843258171100206a46a48bb88c97149466c800319320f94286834f0c0615ec2e985891502014c21d850b118e2c8c3ed86310c961d9c2998cdb21123202325c43b0dde2c9c31e864b19b62c943678c808d1b32642e98a81041218d4649852519b219de21d8b228b431b0c64444e59e7e1b0c410835089c709bc3c5440583ca2e8a1f5cfab1e662f9a001c6b1195e000c661816f8a42324a001cc7d0d6232bc5fa8cbf09c6332c361816f035232542838b6b00a61b9c425806520360a1c14e8c1f199e18f42978003198e21ac62e860f07c7155c40f902d2145000e297863d0a0e0d3c2bd860106a21a34410881f0e321c5c4158f3f102e40b42d185a102a6000c0aa868f07c60fac37c84052101138e37986ef0a4a19dc63e416f8d6232bc5fa8cbf1502014c2718bb50fc2330c272816f199513962728c7c8fc31bd4377917889cb1b0c64a83ed09ca3254377843b164d139664a8507143e3cfc4108351198e0fb466a84e50d9e333c297843b0aae166453644e594e606c42cc8c5d0c4e2cda271c6b1195e2fd465f8c951502014c5ed80391fc2330c0b882530a4a332c3618c7d04de2ff42208347180213943f0863d1086333c66a84e30d9e165c2cc8a7289cb141c1a38c011e7e13948504d499b7a287a0b7c16f18f9321624d84912185171e37a86ef0b8d07ee29c85fd03f6104a358c6b1067e0df45c4c49b23b110a61f484288b9f1bd43778521039e173a5a3c53923852aee31191c2945b3edc8e14a258876289250fc0271575283e29f84fe908303545de46b186fa470a2c8c56d19090e5e2928396876b1bcc3788549053a1ac21d1ca2d144a196450f43638a0e18f435e855710423cfc4208a0f21020d8c32d8591172107e637a86f103f2438a1cec03d1b250e5e37986ef0ce1014e1ca8053168e0d041da839707460e7464a439797120e5c5c043b580a60e545a38341076a2e1464883af195d2d1e1ca8d631503126c24483fd17b60fea029cd4900a612441da849b08250ed61ca83b51fd22a021dac3b517ea0e545a38d631931357e2938c928b4b126c24482950b4a10025a3c3b5072a0eec5a346738d761af463a86731949168e2bd86010b452d1e6b18c9495030ed41ca8a80876b2d1c1d683b5072a3fa45c44b4797ea2d1c5c683951fd12fd628d8b448ab718342ad88211e7e345c5fa8127182d345e010907a99271bd437983591a2d16462c88003102d319e37986f10a921aba61ecd5f104519ce37986ef0ce52f9e3618f9c974f1b0c6524a0f8a0e0ed481045598ab20eec2ad8613141d156637a849b05d212442448c5d195e332c3218543199e331c35e86090ab12e3e37986ef04e246e233bc2710ced19ce1388672968f0ebc65f467d8cfa33d25a2c6f50de60d648b74adf8dea126c1748491091232a46488abd86b2190a55dc3ed06cd2a066b18b8094cb1b046454a0f8c0e31642a18c6690b71bd437983570a4e13fa285c50b08760f941b1442d87ca143442d842c91831d54159822e8cbf10842cb8b8e8a1f10ec287865e917f14e4311857290330c34176823f066636ec3e647f98bba300a3b7c5bd0c6d1b2617b8599171d193e3788c3c86d70c042588e6a86770c8c8b142db8a260daa02ac05520d505fe0bf86d10d9a0b6c19d8d25006a2e9a19dc6cd0da20cea2d2c1cd1005162e0968dd682ff1b34368817f1a4a0cee095858a82ff1b34368817f01b63a1a0bfc33b0da21b243668ed11d62))) (q (q (ReplayFast.packedGroup 6 0x3429090a4905f003400e8222850b002c142482d816a053a415cf1523ad205e05a832b0ff306741148206889b113467a477f86563d3a395c4c50e5113e618e84f88b470c643fc439786460e5a273c10309cd164639c8e268a8f1d2c3c944f9855a37c2230c31b0fc90fee1a5839b869239fa1bec7550ada1b8a1b3c3230e550d662b68638801b00342a34357836606b4749400d801a0d6420a835707350d8e001810d035e31721adc2e709f10d4600181d8801b00342d18890801b0d441be83fb119200341b185d318060c6c18c814910550d461fd88c9001a0d8c25b877f09ad00361a883fb06b60d9c00688ba86cf0df41ad85ed06c612dc2e98359083a227c4e68f4710e61e8409f813d013203fc819846086b70df41ad859108ee22821adc363096e0df42e9835906b63d1c18d88730f4204fc04c8413098e16441b3436386fa0d8c44d477f86fa174c4048f110efd1a3617c868c8b4b0c5460143fb86b60d5c2d283fb06fa0d8c44d85d306b20d4441f8879013235922d2c35106fa16f42c485a506c6174c40b482b8bda227240bc89b112e21ec43c84a705ee20468de8f468eff1c7c18783190bda22b20bac0d302e913f6186910e89f3000c0ed44f3860239a21cbc2fd0e720d321bec37d09f213cc1ac8357072e0df400688c50b4611dc448437d8b46224427e84f90efe17f42d1889106b20d6c05c8413098e0df23bfc3510efd20061788c148fef0bb480a477f8efe423238cc2f90e311dfe43c873f1572353c3fb83130efd1fde25c84cd067619e439f83231fde0d641ad87f70f3a1f0c209880108ce22c482a88ae90030be415980d306991fde7ca87e511611f868cb87ce8f731ccc79047998662053a3c5c32f1fdd1dfe18b88aa8ecf0ca4158869b22d6460238cc2b306990d8e1ac835b099a0d8a38bc00310c11be618185bb0e151b9e1818d9a8b4b12cc2d246bd8e72214a358c74f0b763d92347cf1b20d118a618786288d1b0ab43fb468185e2369a33bc3e71c0519ce335830104fd192e122832921ed190e3288e448c530bb48be917e851f08fc340828e8b9f0bc480a45c78e7e0d322d2c35b06ae3ec22d1c4c3001a0d641ad83570826033c1e488828af7124c26e455b8962131439b84dc8ab3089c79a4547801a220a295c4c108ad143674783b11d110a56258801389821372006c295072a004c00680728a170e9c1de83b31da9141e264849e8a070e641d28d2a85b700b416d44e789720c4c3cc4295852a0d641ab84e51a4e0e7c69444e587560e64696429587660a52271c15302aa1daa202c2f911810f8e10a8f688737033c1e443978ae20f1a1a8c35906b6133c1a8437d88ce11bc467436788ee119c46843638bd210421a8c0b708250a561ac835707720e9c7694293805e327a143c2972105088607988fc83f7015c835417185260e6a0b7c2f70b32129c38040759e8212c40a740678a8e2042029c0410006054403a400380a631f4029800310b2216c293880304e20e746658bfd105210fc2d28c5d00ce32fc2a28cc70c1214dc4cb406780ce000a066c69d08a9032604f8c1280a7014c06480cf1711032600183c11fd1014e00180c900a6357c001885b0a7e32ca029c16f0006149c066839d10b209c4064805310b614ac40181a906ae1bd43798171196a32e45fc82950a0a31640c586130ab2208c7db87b9196e088482e812703ca2f5460d829b1ec505c66af800282df000c064852719262e12066c0c90006216c2a58c7881930df437a800306ae1bcc2938a2c80cf216c5fa8b4680a7000c4018829093612242c480930801000e0b88ba300ca13940b88c930a0205bc5fa80c90006014c0338c9918c200841f283670c2241ca033c17119261494280884b02de2fd4064806700062a04029860d03f60f9468b8f3f10420a1c63580cd233a0a74636852f0d7a155a143cd171e7e2084010860d0316157c23b842c83f731d400180c918aa062c0b7860d02e2324c2808ba303ca212c029901b053a32a4339852f1a8a156c0d484e282df05bc37986f502e20d641438ce10a8613fc2928ce301923274010805300ca21ac19f81fb17ba011c036877f1e7e2f82143c17105ce0b742e98ba3212205c45d185d3085105be0b7817083f707ec0b8816f18c907ee0b88bf506b2032454086f30316335c2e387e10a9639620b8c0c900ce000c54086b100a632440b88cb3079607ec65a8bdb0b9e2ec462c83e70316288a0fdc6b1192205c465985070006032403383cb069e2a04029849b09221bbc1f28d17161222e43ed8f3f104231e45c790c3197232dc2bd852d22260d420b8c0c90d623244010806700062a0402986f50de6146c0fd8cb50a1a0f941b387df105a05c40d48287196e14e427f83c911750a1e301904482e3146c37a86f30f22003450740c980062a0435880c90a362fd4648817103f632d41f291c30dea1bcc29c84ff119a188c65d41fb8d622fd454085c70c5232ea0b8c6b101922fd40b88c5900062a042ff86110b8e32d20b8c0c90d622fd45c285350352324428d80031502014c37a849b09221bc42e78801196a2ec428683e5143e1f7c41681710bfe180c0fd8cb682e31bd43799045196e14e431288cd09fd03260648c85238503260648171050e05bc5c8428782de2104143839702de1bcc37a835919c2150c27f852519c6) (ReplayFast.packedGroup 6 0x3d042bf80548d531a6c5d046958afe150c025467d979e0432327c56d0db518f6178821d22b918b625f831b1e2a3c445db871f0132174c5f9462b899a0f742f78416801b00345c145f1801a1ad22f1c00d196116a60068f268b4300346564561801a4432002c00d0009157600691928a5f003488e452d801a4642287c00d2345031600680c48a1300346064501801a448227fc00d0be1126600690de892f00342f14489801a36da22bc00d1811113600687068153003405440bb801a02ea223c00d0c9d10fe0068498882300347e74403801a1aa203dc00d00f50fae0068560803b003400e43b5801a4292162c00d05890de60068e5886d3003434a4363801a40f20fcc00d207107d600685a881f7003481a40c9801a392a04fc00d1f7d019e0068fb680ab00347c2404b801a13fa00bc00d002d00ae26486990e5100a601583630dea00a40258a650b42019c07d404b805200ac2a683630096015437091ed09361244861849b0922106c05c90b880ab003437a849b0de612442918c931f6e1042025c1f512fd00b626f82ab02f500a60fa802b06c600a40b18c7501f6142463c8531005a061c0c48c5116fa3f04643804b0aae181c63e404b8a62208440f8f3f1f460de404f8bf100aa304a016c5310a12012c7ee878f16fa208440f8bf1005a3e8c06440fb8de6124437884970d7620ec532402d81c600c407d402986c6000c6168c9303ea00ac1b18029076a0da42808c7516fa00b40c4840303f218b43138c8318fa321c1f2852d142907e601684030a021bbc58d81f9190e14b41f58f43142a3224410851d1ebe320c2cf8160880717fc0fc8c870a5a18041f58c830a3a32221dac1f500560d8c628818718a2126c2488ba318fa184c7368a2887470bc461986fe85bb129c72241f586c600ac1db8c7c805700ac06d836316fa0ed4015802906c618bc2bb886b0da631f41dc82dd03f207d216ec4970922115416e8c8b115231e216ecc89087e10ec5f88c75007e39820b1c003185900ae1da81630dde1bcc014836300560a74201851918a2111c3778c8905ba0e8a223c44716f9100e5a28402888f000c0c28c2c880722fc8e142dd98ea0ecc5be402b80060b54171827d20f21b4c5a2802a853b1b4c8a441b3800630b4644825717e1057e001815f18522ea40d98c6482c700341da83630dea0b9c37982dd01aa0a7407f853f09fe395484585190a2a033c10385d31712213c08c8403088e0b9c16a800303b21bc4226816302be0eac62a444d88e229f2223cf1305ce0b5400181d911ae057c628440391be3c4c3788982853b00a424d8491092e100c366829d08ae2e8c7368576885314fc8454403819e124424b845909c22e221dac36319010da67e081f4803f061400f8bfa86c70da419f849b09220d8c209437fa1b21f3a1b4d1c306c701944278491092e406c7f8845883eb10a45d1416386c6330a0afc00302c6057c6204163835e06b45de415f83622e92015cabb0aed00a66468163197600a466f815f0912302c0018c4d06d232ac289839900561f6c7d1837f173e10f461c81f5211230942268b0a86ff393c67a817f07690da6006802919be146437a86f3141d057e0af8163110632ea14ec6f30de214ec357415f8052337c0b18cbb191a1bc40af8445053a319c517867d14550a76368844719e9057e0b1815f238507d624884971872115a0afc00d144e00a466f8163191a000c62686f50de6124424b85391fd613fc679851919560da46058c3903f6117c0af83b48053058c65d8003189a14241d2802919ea111c36081f506fd00a66468003189a00a40c4889680530a746778163197632341da83a50a62000c62685090d761b2c2ae8cf31042207c7af8fa30052027c72d8c0b184a2f8c071829f00b6048c2229089215a2e7a14ec16319760e942988c8d0006313437984910de2125c2a2840310760a7484486cb0d722e7c6798445031242b47fc881a8807003437986f502c632ec7db83a50a9a124424b8cf508aa111c3608b170db6148c5858cab087a302c2448a2683eb000c6268187031231c406d8b9e82c7000c626849b02c607d466f8187031231c45cf8fc1109e152c0f18c0683eb058c2448c0b112233d46468003189a0b5437782e30a7a3fac679828304ae22746558441158e2d1428a8ce90c7a144435f850f158a211c2b381f5158616640b241639122124424b879702c632ac315800d112233d40b1840319be14f437a86f309fe32ac28b8a2519e5100e0018c4d195600b464686f30dde14bc36083b107d61e3c7ce8cf31816208413980e301f600dc8d9840282c7152c4488491092e058c3cbc459109d058e448889d11361e5c5cf8003189a33d466f8509215e20847af801f02c6094c09690b11815226e44e889b19bd227600686f50de6146427f489b876e3352448cc8d1122225e8448b9e912335740958c2491070e7c66a462b87563352244c00d0006313437a86f3091231c406d8b9f0312337c29f862b09fe14646558cd5075e03642014489800631340c281fb173d100e6558ce900063134173849b05aa12245e281e1080606cc8b9487b801a0c941228e65018204d4169865d222d21e616f82d104f521ae2bb853b02be15ca0dcc15903711f66006808d0fb1088611088f490c3218451c8467146d21862378465147d216e7958aee9083)) (q (ReplayFast.packedGroup 6 0x431a1a7c89517360d3c25f8898869f2e6c43e87570e8a04bc449834f110d21f65cd887d110a12ac44348858dd204bc1aa83530f921f34466487d916e04bc1aa8353172e0c6c436879b178204f43f2867901fe301445a4745825e0d541a981290e8a2e7c3cd889f11660bc43e3c30d11411d1609483310eae1d1444986e9025e450c78990ff0f36174c3e3887d095a2e044424b9fa28604f418688b697371cf438a8745061a224c3c18886972f227c45944318d323cf21a7c6e9069e0d541a984ab0ca210c243ec38711151d1643e87451131225e1c38896972b131439e84dc97230be47dd40bb8176051a5c7c53d08292e3610e82be97131c0425684ab1651289678a8f11144908ae0ce822b1e891f1e1a983550f8d20e630c88391e8d283602f884c915b12c438943579af60d5a236c4d7096e12e4506846d13f9015619182fd096601523eac4911fd91f2e3ea87cb0f9a3c4418784b7094e22b45614b858e7e0d9a5c1c73d0e552c6e2cb8b1a9703130c7f94b7d8c8e121424a8401105114ee29d86cd0add2de62b6905a96df04a40968d0096d71a6462341c5838a1e325a3cf951e2e3c3259cc779221d2cde6ba8ebd07d23b32593c239029d2c8e36b8dd6963712b44234b1785ee201c2cf8d8a9617130446442d582060b52584c2ff20810eb67578ec3075a3aea583c0ff22152b0e2538846944f0cac51647299bea401c39448f58c7215fc31d48ab8ea6004a452c7492021207e0b385a08e2f015c01985250e2d0a9615282a105d5001e0268077000d203e1258f768f6f145c36b90608a4f0194452439d8a4e0e72390c5170a2a10e2248c00b0012048a1a3c80f200a0d1a1fcc5390a3641b216ac30d221e0fe471b416382660324169416190b20ffa033c22906b61bd419287f90de6019c28a82d5103e058406a919c82c30c9411482d50de6207c3fc835b058a22ac0b08162843f14bc5cc4163892223d40d98ac3028e23520b0c2d5064a1bcc40f822906b61bd43fc80670b86147c16285890de222ac0bb8b070ba62bbc0b088f503662b0c155867912120c3425f872110da217c47d8a27120d058611481a903ca314463a821f0f6e3d7c0b08162960f0c94167824b049a032440f4aef864a06740bb86ef06062bbc064813322b12bbe18186ef064a06741698f6b103d22ae17f88aa943f0e1c82f435786ae35a2062c3250189123e2478a1e95bf1d4c1ac464f8ea6193a563c2ed1b4d2b16098906e8ecf1cfc3b3457b891615ea3b7c2370edd2a8619f8aa094e3083c53848a580062292517c237145d0b8639a82e090d3187443440bf865a02fa561c0371f99192e157864a82cb144c0b246a98e7a1aa20b9c51b02e50d6e16a835a957f000c614425585e6095255dc32521050a36188828c8913131c2444375a37e0dd2550c545238d178e22b85e295030c4464d4a7d85e64662539c2ed20a507de0fb91768a5b0ca4296426180060982538c2f71e091046157841083e7000c0f9426b800609aa21fc73b087d299626488830e5928e626482fd064601522c8c24d0c8d015639c80550b2128de16387cc94670c8c39f8fee8f1f1cdc3c74a2f81263eb2516c6ef232928a619682ea944f12b441e4a25976e07a47a34a238ba602923ebc2150fad097611f825c943f125420384548dc30e1c37047d7897e1f5c5fb4a158bba3c4a507cea71e8d23f639e8fee8ce31cf433848d1898a3e5a467c33101c12336178906891931d4c5b648c7816e2dc2462c4b70e3d23060cb85dd1ce522fe2c48bfe917712c43a69064917312e4458c2f70cbd22b638f860309ad1c3e71e8e81035a35ca1b0c41f06c23b5a2c3c4c30b0d19c62f488a28cc31cf43c545878ea61372285c30f093a2f92281c7490f2d12764338779216d0fe63e6847b1e910ed63b08f4085c3169c170870f0906123c7a082d10b0d0b8616682d91e82121c2c341358d4e1f6a05fc5eb0e61017635f8ec88093016c031883e803b04cc09a8016801b0be4281800d05c2124c24e82d304f600740328048801b0fe418f819d1e3a0174006831f05f2140c02e81d705020674647851d019600e61da8206801b3c3c0b48039001901761fc8e65063e3c740ce82f903b2059c02e85a1017e022202ec2f9033a076418f8d5b0a42323c280805d1f15140e0ce83f905f20c7c3308d9105a60baa272c50b09ca140c6934661863e0fe401b80c101ed0fee33083fb22523882330c6611c76062c68645c980961a5429c83c687f30c7c17c834d029a22b4171800304fa1bd417386f30dde19c446086c70b920d6c1fc81d88b930b8c001827b04fa1bd417386ef0b9222bc0af865d2016032c07b8df100220222457c91708de246a456c2e3000609f424d84910dde1bc43368e6d0eb122ae122887b0de6000c1ad82c504f922a626383870ba122865d5813c913f1ba425587c6913b174c601489b8b3e211a44bd033082a03fc2e98f129123083442a405580aa1cb2441c6a70d46012a229c5fb08a61f8a435c4c308b2121426e484785e238fa420c38723a120ee34c86630e1a1f6a410c19d1035207e0ce87f90452206e796884103b10fbe1b083ee8fb713243944797896241923c7c4c509621cb402a870e8e1b17d42f7804a8e0f0a6c62d46e19cc63cf2365c3a1084a3ebc81846b586061c346628f410d5f16bc02540558a82) (ReplayFast.packedGroup 6 0x327484284d70e8e202466887c4995b02dc6548965094a327484287471651128e65490850946305e3a38c168947128c64e4ca9983642125f3c31117cd329e65389b30b9e256a653c21507c63c344af4ca59272173c4934ca184220afa64fc2ef041a3e3a64ec96d0b4625ca64dc3010cde1c2a448c2ef112121de178887699330e1c1ee4b298f26434427985b30f13115c3c440bd870e02dc05e90cb18a52a2e2378b2895132a242cb8a8a98c34344336804a8d2b3f5434a4a579892318452b45238ada148c7e54c958d9e116a22cc6cf08b121e6019803110f2427209dc09901fe04ea649c4c910a21ca2648cba320460a6c22d4c67806a0dea5e3c387213e319a5cbc04b0d5e2e5a1a0c341178e076a633c387098e3ce44078e6318cd32360ce817918da0a1a532c5e114c9322e0be8df50a7e18ca307c60f1de515d631c8637082a14541c3838f0ae932262bf85390c3a17f2625c51d05050d6e1ad82fb18960d32532c32314c9321e23b846f1649179619185e4951f3e545474c8580fe207c0f04c83a05e1c2a0c0c00b0301141e378850697fb426c088888707be2ff2640c51522a103b616f80ed013d1c46264871098fb0f3c1e485191f5131e61c384c7079e3e3486490428af313c42bc483f926e24e440289248d5b131c38886ab17e21c3227bc4c7101e10542098e6308be13dc3568c66901f0e1c41f41138226203a1eec4c7082a104c82883dd0a823ef263ac45b08663f12638c46f132d31b637985b106b503362428483019931ae1e383cf006a050a2c5c58b1a492f665ec8e0a8ab3089c0ce82fb1b7e1562587c46f161d182674886051dd2182477746058c0a183c775477382661dca3fec7fd03b9179e263856d070e18e431d91a50bce0de2633c5830bf9170e24285c31b2a1152632c1df0a42076224dc49b218e00a2551c4a7094a2a8a630c2f512e131761de83b11a5104d62fa813498b310842d14c558cd6446c3394c53878e00d41e74c518ac60de2223c4c90b5e170422388831ef1313622b838f1fe5310633685670dc930f635787928a47403c05e437586e6148c1ba4c33870e329a616c5f50e1a16c46374c299336306c4ce40bf899202fa60fc73b0f15289e0ce8a2698371ccc3c54c17a01a131c3738cc50df2121433185e30d3a0e3c22f8061023205ea44fc2f113750dc626383870ada227c44540bd870e131c1b88363017a472a609cf151e222edc7a58f4693db11bc4f64c0d82664442459c3030cd222ca605c3cf079214641bd4b978342077a514c6f1033a28a2449c387218e3e345cb83ce8c4f311c31387a68fbb17a463f46b789721ada27bc4c911250946223807a8237046c08980168303094427b818089030abc24045c3890a1f722d8c5c30b62012a604c2450d5a17c2363c6c70d9e09fa600c00321652ff608b8363013e01fa5fdc5650ad6012a589c47508de2c4a05dc32b01752fe6705812b1a492fd6219864697e310cc79e4b5388ee11bc5a9428d8cfe0a325f3c23f05150b0e16181ec97c717ac6604be18806172a5efc679175d2f660938dd684571d1c18185bb04561be224bc3d90c82125a170c5eb05c23e2424185cb0d2e1a445ec81f920252f7666283ea97b30fac88c4ba98e662ea25eac69109fd2f4e07590ee8d5f170435747ff8e863e221ebc3d70ffd1db63b687fe979f0e2c00b4bc5895620f2500c6f31ed5277e187830d14010d7618689de869f0d747984007869e001a3ffc34f0ffd13ae1a784ea8fe70d3c3f9476d869e1db2345c34f0d152f0e5f48e491eb92e9617d8ba4977f0ca43a08e6e88fb0bc418583330f9e1ba471b8599032e2f4c23e82549757089c5d54bbd85ea197a5dcc46f13252ed63aa82350e31277e18489de9763154c30d478f86061e3a5d7d19f1f2911363998cc50e5a1a442264123861e085462940e981d2048a3e5c2150f960f8a091c06102452eae159800c97531e0435a428986361bac0978f151e220a243e24a6b8cd61d2c535435d80220d725d3c79b10da2f048a1867901fe13e25d2c23517431d548c0483585e2085441a4b9f81fe37c25cdc6ab09f12e5e28c870c8bcb17bc53245698ad218ea246c5b323c9093634d8ea1091a09340928f710bca17840fc90130095093612690c096731a74349804a95df0c3c5fb8b3910e922de2198cec916b178417048b38b821c4a05fc6ab017d223e2cb8215108d222e1c383d9217d1d16266888a869f0d3c3a2888e914310d4054488789960d8c0a3449d893a20f23a2c46f110d06f60de8c068e3f0e1c38f871d0ba619e43a2489fa34a0f1c1b684569133036431a87050c712256206845e91271aac388840708bd222e39687310bd21d8a440c099115121de403820d23591e8e2f2802a8e4f04a467d434f910e0d3c2388880869f0d3c0a588768903091482b4371870e47446539033086610d431191b708ae0dc4054435387be0f1c1e7803506c50d3e1a7855b06a622621aac22915dd0d4e1a784b120ca0d3c3a48897111611a4449434f869e222c2328886869f0d3c44a86e90982137424284a1070e474407f8355063612fc1a94355869e226426084dd070e20fc2428f3d090e431c2f78727019e29947c68519079d0d4e097835506a612043d1813c912f12fc442c31b10fb225c3abc099027e36043d0867910e6435c1c38745a0a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec05e8a330d6e129425c84d710123c540f4807d107e0ac418e84a50972135c4048925048a1e1c49d413b8d6e129425c84d710123c540f4843113b212943d286ab10a20e1c64c813b08b51e9625284b909ae202478a8a51176e1e948a1426b870e09aa41fc4b91f2a249a35bc6b7086107a6218807d017a07a441f89f083d302f403e8431107e08e42528a9114661d540f4814913f92a4605e807d086220fc547c14913f520fe11c84a50972135c4048f110d6e20fc519875506b2174c7a3893a907f1adc41f90eb14a311dc558483f8d6e129425c84d710123c5441f89d9897211dc547483f90123c445e086791e2a450c07f84f9107d1ade25284b909ae202478a83170d6e272e09e809901fe44c2218c9cb017a10c44f849cb817a2c442188a33127610c44ec84a50972135c4e5880893b3129425c84d710123c445e086791e2a450c07f80bd00fa2c4421889d909f2249625c893512722ef449249d993b227c60a488d893b328cc25284b909ae20244058f1510be276455988071f2a29445d28a9093b312943aa82390972135c404888513973c5481b8926910b0c741589181059e1e1a218c0bd162228cc2528885094a2c4c2d18430910b28cc3aa8239110a272c0a4847513e1272e3aa823903d1221658984b9110a135a44ec5b718dd0ae611c82fb057243c2442c809144a3a5a41fc80b10be20fa41dc47708ea27ba2f2c5451ca9158617a88da819b165c2cd89ca80fb02f417e807d0e9e033411c91812031148e331804a819b0334588407d819a01f425284311626316423a8522886311d45874353883a108423b8b1881a331cc8e840cd86a6034405e83530e960e1c03e80cd0f1603e421884d5884231c2218cde5019e04b469c435380fa10c41a984d508db2d4c21ac88513f510c61c3807d094a0d4c2368b5313f609ac40441e9863222740f4426b9e223c54263902922862f0424a8b0683d307a477a407d817a28cc58880bd0e7228e440785e5015a02cc06984c90e72389c5198d15064610c403e8a3909160bf41cb80cf01960ae43778c9b04d6158413191c088631ce411990dd05720e5a1a9c149017b134c0a780bd15360d4c21a847512e902f68468435017a276405e8435016e1e2c4ec83871cc610c441d4181801206021fdc34907f510d61f084348d2b3c2434a4ae199224062532c74314c9181630886048bcb1794772427584ea3002561c73317b929ae1598a6a889b133422647a38ea643d2293c31d172108ae7ed822a85c31ccc170448d8e761e8a126c7350499089e3a7848c82a30544293400d844e00321fdc34b07f517262bf85c890f70bfc43d46698e6619a2052c099014a2f2a551c3030b761c4a54dc435190d27664ba842313152746185830d139d148e2378a9a886b10d405e841d23c110d6291843513b2016c35289d1097221f482449d18d4a27f425b871f10ea1de423789d1194226fa4fec46f13f903461c3856d078e314c1bd851f18d63f2c3a384390c76034440749d986a6212434c80b70dc1212605b878b9e722f1c2a086e08d4b0c2c187830d13b1148e84680bd083a1a9429180bd084210744be80b716e23ce43c5883b865e0e1c26380b708260fd41ef8c7906c51e2e85386e08e470c244ad4523870e131c05b8f39082640cc1ef836300e20f241e7803b0c4a0372247c2f1131d06f6436879b17823d1c8a18bb70cf2174c07f8099037910d64b280bd086a10744b1443589a6123c0a7405b898e0e1c8d286990862301482886e1086a431c02d85ef17f6314c0568016891f421405e8353091e1c8c3c54353870e15b47e583530a460f1c0688c670a3e18ea41ac42112d90d4e26583870ada104c1a99130819b1e4c27980cd1fb231fa3d2c0ff013213da247c48f08de2b92247c4cb083a108457080b7070e2f1c79c84130a82123a391c0b7193119a6334883a89ef0e1c84f84f683d33a5c31c81e91a26368a05ec0bd2119128e39190dd110502f657580b716e202f42518aa3106a32943d2893a906b02dc49c878d16e224b41788ca50fc224d205ecaeb017a20d442480b716e2129c657892310ee2642545cc99130102f657580b716e2128c7268835109211dc5458caf137208dc58980bd0bcd2a2e72680b716e22a2c25b84d710261de46534a8b951611bc5a74a8b8616085456185971515212641a84a315d6393405b8b71195e2d5241ac4a315d602dc594847710921e2c5b585d31c8e2c9441a847508de32645824b259c8e31c2424c4d30f1a1d8c42485d308de2d2c41a8b24965311bc4cd469f8506162434f4aef88de11dc5a84aeb92522bbc05b84a315d625cc18c8c030ba63ce48ef4aefa10a02dc3c58e471932477a3c6c78d0bd202f45bd44a395de32a42518cb1016e2dc48ed893b096e24b42528b291216135c1778c30965302dc5b88927182e24d45e488130ef23c3410e88f295df32a425186f7016e2dc46588cb315de1d1c5948f2901f237946578c2901e6253a577d049096e327c252891515de262a64fc5a3193e2472659c4a3195232c48248f29096e305c2d184d710261de46508902996302dc5b88ca9094611dc4dc898d094a32be8e285d30fce1052656c477123d32a660d8c9d88de11dc4cc4c7980e231e2251c929094632a405b8b71195a25944a88973122224f425283110dd612dc0cb82f3047e) (ReplayFast.packedGroup 6 0xb7c62548358e7a1a64435481390ce1de4466480d8e7a3fd23e4c69917051c862b3804a8c972504079898488db1cec2364633855e091409887c91612068479186650a590d6611880b50bda0d648ea4037806e440226acf710bca192a084c109020a2772236c24506521a6c15785cb09a9100e45a85eb1f1208c45f084830b661c843194125847222d435885bb0df204942368402818b08c42f680c490171e8443991249013085448e47c982622c2415786c915ad030e39d85eb0186328a3d4c2ad0bbd1cb617c8121050a091415691468e473e9c5a6428b86220a2a1fac0d307e91b2637882ff1842067c194824502623c940b48167080614bc623833f07e91ade06583f48cbf0bec119873f23010d4617f819d06a22b122fbc245064e04c4516819f05fe3c942fb42c985da085c0ac8c45059209622c0cc21055e16047ac8ad68cab151c3359108837308640dc45f7855e19ac791914506d214bc6f845e788ca26722d2c07d0aeb119c5dc44d784720bf45d044d58dc60aac2b18e548843119c4d1441188ce269a174c41105d2108225bc4a71c6d114e187830d13f102fe42880bf0ec5096e1868c6882770bbc48a4089866e022415f407d80fa04ea063c0c704b502f62cd8b008113086c391407d811202f403e80b508a510be21787c88837132c063838f08351296179823f01e61952044c57509aa01f405e85750b4a0224824832b016a43e407f8b71094a12dc18784d71012204c3df87790bce256c887890e830343e4088811701922dc409881808b4b15d405e8149106a02f40a4897300fa02f40a480b516e212944a885a50ba608ac8ef4089865602d45b890f9022e06741148088830328b40c08bfc8bcf0c3c14582c122fd15d605e807d016a2dc41a945619392167c50444ff861e443a273c3251f75111e1188574817b02f48464421855e21ea12ac2f111d901ee19684c91efa1cb435185f70dde0674114830300f61abc8c742518bf608aa03dc303065a08a40ce80c104a2122c00c82d30b12023c787871300f605a433384fe84a30cb4114819d088e356c787808f02d20942115c0b91e7102f612a856100fa02f4116883f1466412425c831f112a0b7c2109183110a08ac4044421897226cc5e488091e2a1adc7ca895e84573c547888bb722863d1c5e0809901fe174c33c884b1a1d02f612a856100fa02f43aa840511da236c17e822b11ae03e447188d5104e03cc0ac8dc0817b0954519904904aa01f42b0822d08421d5411687a912be040c23a8f13017a2602210d18306a702e412dc5ed1ea508be17e822f045a0c7c0ce86f90b76179c7a2425593f61b242b0825504b60d4c25c8aef1a2a248c4da89b90b3610845e4880d0eee242410c8bb084b701f412d835388ee12944d8895d0842139a12dc4351ca626ea12ac4b90d9201f4116831f112a0d4c404880b1e2a3e5432f8f11178219e478a914301fe06740ca831b0dd604bc27c84770f761ebc4d8891f129624142cd821904aa096a3d2c0c121ce16242e0801918ae323c06480b1007110d605c835486a712e425284d7086a0d4a364c07d0ffe2d4c23a8477086a25fa32fc47712b9179e2dd90e68ac3179c3d2807d146608b445888ef11d212dc210865f0d9215845d588d6916328cc25c88b9124a3c547ca892705620b1c4da88b11245249e4ad88b1121d2496404885d1792201c48e48b9897228cc18f819d175622544da8bbd129d225625c8ef1101222165e48c708d6f0ac43c345e78f4a01f411686b70bce20fe23788e28bcf1d5451984a50972221426b847520920c6c41f85e6910b20244058f1510be3e54403890f110a248a3d4c22d063e2e84168c2d11fc91e9603e87a50f5211dc72989b111d622e448f47a98f4a01f423b87a9137212dc4d888b1123d1ea625289b9136223ac21087a88f4b01f43d287ff89921ffa2bac0b90bda15d23d2c4770f4920ee156800c8f4b01f435b89b911d6247c18d883a8dbb3bc48a646b7863e06747f246a786223b2a0a0c4c7070e431c79c8c7f092a02640a088948d3b166c61b44a38b3e2d9a113c4c906461cb435386a31c4e08e453281f9044e11b628b863a86b71324191872d0d4e1a8c51c848b1c4e08cc25186af03420d6a22dc4f30906121415990d10cd60bf41198c3d0e321a7416b86dd18aa14f422f44318cce107622b863683d305646d8407d80fa04ee2378984817b174c1ac407d8d6e02f422d87a508b602f411c8431035204ec20e807d029207a43aa8925153a273441f41e9835227c40de885f08ee07a222dc0bd047210c40d4813b083a01f422d90eb08da1d54492898288db43ac2368149100e217478a892711de12e418b89cb027d249e23b8b1e88b702f411c8431035204ec20e807d0632052422d8755107e2604492c3870ada3e4c47a915e907f12dc403885d10be3c440de871f13d9116e0a4831908b620ee25b880710ba217c78881bd0e3e20ea3d2d0eb127510c621886b789aa04ea218c0bd027610c405e82390276179e20e85e708de245a2f3c7550bce4782236d0eb1375116e21a8477163910d625b8434886310c48758b528863052423b84b70e2a1074236897e83d32abc4038a4e827707a409d89f1017907a605e81e9146604ec2188149094a116c26b84b711dd116e4048f1111de12dc18c871e83d304ec54780bc8277)) (q (ReplayFast.packedGroup 6 0x5241648227049a03e43a789af062a1bac0f8823f236a0bf4473810322861e6c4138901035607a2126c74f05c227fa113c2c900d2097c0a48227049a251c179d1a111cd089e3a7822711b50b260da895884bf246c4a3896b00d206d44ac823f056a03e40f8825f126608c46e182171201097e17988910f9e1eec12c8159120106ae17987bb03561daa126cb4908e62d8a0dac069036a135c2a741b592d601a40da8403049a2a1c118825f061e295417682bd0b0224948d489c683d307c40f4424d80d206d4126825f8e8e053c05a8b7106b1093603481b50806053c05a8b711202085c20941b592d6246c0a785070b5201a4126894704be0fbc0da82c887df1d1c25985b9087218ec07c81f10dae370a12fc5a900d2093412f82c9867222441f7425fa00601a43a387cf0f7606d425985b9087207c4324825f01a605645b88860836b16a448081590f9e1eec3d7900301f207c449989890592065c0da83e907da19f46ec45a9842e083450e45078a0e053c0349169135d160652a8a830c5229fa2a8c0b72135141e4d5830f2006053c19b87cd1e2237a428388c714fd141e0a789330e2a0834463841280d301a44d4449995023c647a8441b8172131c28343df855a091483c90da872f12cc24c4069872e052403443d3865602d409884cf17320f641ef81b8872f246c473814f0b020e5c116831f08361d2c38c4397872e0f4c4d78959206e1e7c3da89331502240220dc3d30aa2106a2c6d0370f4221cc4538f511551160620d83d3029e214c3a585519356229c4ac44a58696214a1e9c14f07a6091415684a50a9f26ac2398994894b0bf432a441b872e26ba1e9c14f07a6251c429822d01f207c41a489010432370a200c74b10a50f4e0a7885306960d244a380f903e246ec6e143a9820a3c4a1cbc069072e1ce47728ab91be90e5e1d48301048a01a41568d15072e1cb411684f909be0ed6008800918ed01a6034896a875301a435e896a80d326a448d806906621bbc3cc813108020ea405a841b131212cc25283b50b7e0f4c265850787b21fac24f84330a0112968bd832b016a26bc4ac89470d12443c4cf87cd21f21efc07f80f113290ea6200841b075112661da80b7099e12921d4c3a909321f32252d0470d2a174224cc21b135e2304499441b883612cc20087990dde126405b80ee89330cbc0dc441b80d22622200c79900d226242598401043f02d45b884cf17320f6420b8115021e17443ec8f3105ca3d341b7821e882726bc4cf8bad135510063cc8069131212cc2008327016e133c84d83d9082e045408785d10fb21a5483f44018f3241f44a789aa876b0c048c683b487df0c3c556408387b2020a1efc49f089e17421e9c32b09661bbc0dcc4cf03710ea68bd910e837304c41ec80b72136127c5e98e628107303426387eb0ba21a541c88082831b0c0426484b30dde0f640778c0d015a02cc3ec801720fe0ff45c9803f0b5a010424c88830fb61cc4382877a81df132425986ef07b2411c2e88c0d0c560e443ec840117261c3444184331856141a044c4cd017244ca041c7d920fd01a64d4891b01120bbc2cd821b094a01a48bd80ef135e256405b84cf066a175c3e687cf0fa6267c3fa8777118224cc195899501060e1c0c6841307be221a041c4a91732045c05b897b083e020c30b83d30ba6106c1d4418d870e01c4370817f079d03c640a84710cf21b844bd40ef85de26bc473913b12b1020e20f83ee80d3154419384a501120f84377858d016a2dc40348301048a19ac15785810e263154241814680d3086c2cd82ef111a26bc4a3899f061e0ce425d8f3b0f9a1f3c3e985d50bb23c443d787bb0f561c743418901059206e40ac80f101de020c0c6818f00d2153c3b6458d85de15f649989af024612ec4ae4551894a02245528551048a0abc4d788e70b1a443c192913e8aa32a9410d859b05de239c887888d135e251c3e784bf0afa1ebc3dd87c722aa040448082c9037203c400344a581121e6460d899f08ca2652044c9a91236252c177859b043602248bd83350fa61ddc4d5855122f60cd43e68f1112b226bc4bd867f1cee175c38d89330b5e267a044c9ab119e252c473821b0b360bbc04487cf0fa61eec3bb855112f625642528947116e02dc315832f213613441c39115101e104c2fa84990b520f7c28a851f06c601c41e544a5894a26524aec8c7133d252e467894b1355253e46388b6929722dc46388e6928309f44808829042239e474083e51cf9107637c86630839249e25f8f3a80730b7c1248038924b28dc19b48db935622de4ca8463133d1c2605980168bdf12b42cb821d108d175e18791b08b5f174c115458d926626a42bed003024612fc473419b8e66066a291c1a11f210ca61948df10bca1cc20bac30306aa032c05881751e5a28040bc86ae893317bc24c870d110622da226c21d042a28721eac19f1cb9066e66283030f0211345d482d703363e1c291870a833712142d786af0e122b0c323415587aa175c2c6819b0af9054e0a981550f890a362ee828c91731774408486f8e763a82146c8710f6a21bc3e1828c885f12fc09786eb085e2f2a405c80b183116de2b385b70c751cd61858211066908be3a7822e88071cd4201426784ce3d12458c3030b82145c38948959dae0ecc69a48859cf239f41f38d6690f7146c14147fd8ffa) (ReplayFast.packedGroup 6 0x2be27984830f2619ac2fb8303039e0a0c16b80ae81c301a403d800d014217dc800817a815f05ec03080e881532dbc6d4812b19ed0026050806900f600342fb866b060602a400480af10520dec45985c10906076c16c80f0815f01a403d80a1001a17dc3358fdb013e02a400480f70fce05f4803853f02f6316c0308171015e32541e68b1508ca2c32057ce831cf237ec6e18e7b068e3a12054c069001a01ec05085f70cd60c0c054918d090602bc07081bf039a20a407b80fb0db21f9c62d83cd09ca25ea07dc07b231a121c241800d00d20c0c33982d7048e060407440f781ee00440bd40e181c23e6c141828101b2310a070c0e905b2419a057c0a100f602a48c68483090a01a400685f70cd604c418186ef011e059c63d81e105be0b6456b80e90db21b3c248852919da11542f8838d049902a6034800d00f602842fb89330cd6073c18180a9050608f44ac8fdb013e0b5c2a880ff05161f0c3e880af022e0afc42d40af80d2074c0e7807b0152003405085f70e6619ac18182831fb60b5c05783d50b4102be2a8849110920dd406d8042815301a40e781c30b82003403d80a10bee19ac18186ef01524724070837b01b61b6405740e1814201ec3358069039e1bbc181800d0bee070c05491c90db200c401f80af87a20932054c77301ee0026004817a814301a4006807b06061bbc05480e10b7608dc37c86e7191603b4610819f014202ba076c08f189d02be0cf83270906121429780ed015e051a050c32704f20774047852f01410386054800d01c20aec46d84cb0fce401c0bd8c5b00c2117c0048d25220a2f62070c09f00f602a403490dd001a04c43778245064e038433388db18122dc408c80d3019e0aac13990ce81d3034c0a340e1801a02a4034807b06060c9c3778c21013e1c2c0e18e8705361542054c069001a01ec07085bb0152199c337828c815301a4006807b01c203ec15d82370b760c0c55187850906059c092827f05ae0b7c12381df0152022c0a3888701d1049603d806901c224cc07d82bb0b7608dc3c2826500f601a42dd8237060625ac4a0898881f70034098807b00d20c0c3778245064e3084792819f024a03ec0ba81671f0214bc2a48df082eb01ec006832700d204c418182451e4a049407d82370b76077429f85451131028613980f7014237c2092c6ef060630840cf8327048a08dc2dd8aa3090a120c07881670a5e051c05780ed04de00b2078c1dd1ac2023c07840e1801a1d840c1800d0ec2407c098807b00d20c0c12286c91e4a0384092828281c301a403d8761001a1b240ba819903ba023c070419980d21d842c4855d001a311c2e9809f12d626a448089ab057e154c89787d282eb00343b08175030506060548049190905d63b0800d07ea046446d41258cce19bc29640f19f36032c0a340e19f361ada006c07b00d20c0c377814f046603840ce800d063e1e92070c069029e08cc078807b02ea04947ed854714d6116c159882903ae04844f08e011aa237ec33b80e0824b01ec078814f02ea060403490dd046604942dd84310df10606034835b11b505d60a780f10e961d3c39c812592b204944e98a07140a27040fc8a02824b26ac45389ae820f150402540f1829e01a411991830a9d03865978a9f042628c2050c01109bd027e1138a9715f6084c510407b80d2027c070822f0292100404f806901c203c40508ab5159a276c4538acf0e7201ec564846315810286078810701420382078c069013e038418f819d046605d2070c069013e08cc070874b198a10042dd841c81c3027c07080f1128e01a415c8149020f041c4d740f181c2027c0788125156a2b2c56781490b1a276a092c0e1013e04940a48106824b03c44d7410785e62562078c6bd013d038604f80e10e9e01a437c85bb04660c0c641831d069a18ec28b86750c7e3fac46d80690d62121479e40e1813e052407089ab135224cc47389af21fe12fc2ee899f17ee3c4c43980ff0f422edc04c84f704990386034809f0e720494429409f813e03c455b8069033a038456980a115fe053c34480b50656060457a40f1928e027c0708959029e439453940e180d220b41aa40a19ca601a204fc96b128e01a412f809f0b7608dc3a38f930499027e12f809f01c201a40cd89af0dd61aec1768a8d135224cc47390b70246177410a80b70f9a1f3c23f84bb1e221ecc3df87bb09c61c6c4ac8989133e39cc342868702aa06640f8823f05da1bdc12e82590a2213ac3f987951086196c0788107014207ba146c237016e178c22b8b8f0c69097e146809f056e053c54690b70f9a01a40f8823701f2370c5f78beb12660bb405b8d8903ce097a146c09f01c2239c15b80f903e2375c0c1876084bf1f1411f8958849b2654238897a813f093407080690b760c0c4738327046e02dc2a88115021e03240ee81df01ba00cc04f424d92d6038412689a912661c5410a82bf0f9a3c44838825f13b6231c564425f85da15f4473424d8a9e1ee44d74227889a26a20fcce7704260a320d5c0930b8901a6034854f0e8e06ac4ca87930b66169c3358465133e434459c81f90ac61b6a048c5b90e8e12cc21c866322e245b4827845701222de431841e989661d1c2dc84390cc63d541669171116a0fac876804a813b02ac81d409b813a026c3b641b5981a1f620d5c91b128e01a40da825f0472))) (q (q (ReplayFast.packedGroup 6 0x2fa204ac78312ed017602e801a8123130c24f40838e921ad203ec5990b2e297202ac19d05fe0d4440f81d8800b11d423785a5000a15d40f78976801f19ec1eb40058272003c0a485a5000a0c6400780951186174c46288750ef211bc057400f907e04e400785a508ce11dc237899913260dc408b400f801e001402a814708de11dc25384670dee26644cb89930bba168c0de8f130846217c07f810312ee287c113400f801e2ca42d280911939003e2338bb91652131c2d280b307b21bbc2598083181a02b43ec80171e9a11bc23a836f12ed001682482df00aa051c07780050b4a073407785a5000a07a439d825305961bc41708131065e2dcc60f82010f4e01f42f080f1001d00161708005226a1692002c2e102f6169407780b7000a12d4088846f125e265c185825f093a245c2c4809308ce41fc4c9880f022f11d44bb4111816e1694233899b134a11ac08b40ef85c2044423784670b4a02dc077899282f70b2c0bd41118b4a0b2c2698b3f05c20cbc08842e1a11a0b2e16582df8112169216ec9370aa623ca165c0550596119c4a28a3319390b2e2338c9d029228cc39f88e509721334790833b17be255a10fc12f043d00060678000859307d416440e3862e038a164c6370c76178439042b98bda02e48ea42b781e6259a03ec43f07ea01f2151c69721d902be8c48966801f003c15180ae851b159c31d428393aa275c40089ce84ef1904127427381161c22134c2f907bd099e16f826684cb00bc8a041c38622070a11ecb3f11b5076e186823c8337023c0ed40b38166066a02ac25300a9022e04583d484bf085423e425d8906170a12cc4ab0c8509361ab810c817b167c05e42478b322cf211ec31b062e2a62117cee91dae0fb46bc422792be2f944aa41cd8e7608c42f585cb0d22073210fc23f059630620c1c20d042223c20b0c161030507e65448a7483470f6473640c1a0a2151485f40b184ee09a201cc6f1065a030417f8229012600e41698a2880730bfc0ce8229012601fc0ed81df18ca00e400b40ab861e38da046cf1709f901fe0d180ab07b6023403f4039816200e20f8c7d9044507be05c88a883d70914273800304f9079e70b84491dc5078601991aa81cb00cc07241db8452067417f90a883a7087c1e9405588ce01520c6c6f1099a10620b7cf57068a0d2c705413f8f9a2e3202ac055177101f62b385b50c7501560e9807d031a015411c8139062e04fc0b782b321a21d5462081d788ae073209fc07d14661d0c2648b7f14ca16d42b48b1080ab04e48f1831700fa015425c88a9013204fc3d088730e3e41220b7c07d09722d4c58887571151015603e8317097228cc02a8b111152222c04c813f0f36217c0b78cad0466024c61686a317e105be0b78c7080ab01f4263805514662bba0e9c095107d073631b86390ac607d20e2c5e90c71070e0cb820b03d506e6868873b0d32123401585e118c2012c2b386da836f177450741a78b320bdc45c419f81260772041c4c70dde12cc07780828337131c7b34199899221ba0c6c0952119060e485821b12690606336870c822304443a24095812a05240bdc46f12cd05d61908bb482e3174c461414788de250a04ac5a5012a051c2338944828f02dc4548475127d025604a813988de24ba04ac4770129049610a821112050446268832f016e17442a888a91ab9025609285a5012a0444210818d0129044618087331f06169204ac5a50222071404a8b3f0272060a04acb29028e129c319830b012a119c4d04147894e18cc197830b02e2129c4ad8bff028e0e8a04ac21505ba211c32485890126134419786f1016e0f642a883d50372148c2e884171ab2025424280491e620db42d0870d07d6191a0b8c21505ba211c0a3c6490b12024c05b809517f904460e285a502220c2c5a084a7028d04461858111165105861068808828f31c42378e37122d045e454898082230cbc05b85511152044408b87d9066208ec06e8073006a22fc1ff413996e20cfc3884125824a04e419884d3072e169209cc3010b4a12cc8818131016e133c24b4125824a0c2c0a385a5137210444dd84a701260cc426984cb090225845ff83a30b12192409c80b7208e1e2c1ff80951faa416a09cd0d101260bfc11b8bcd113a0b7c0d0819f1672012c09c854309960bfc0ef80ed05b2221c1b188a108bd051e09285a516521f2c04980b7099e174463885bd046e0ffc44e845d01b904e604985bd07fe28bc11b876f0a6e1d742b186cd0da62df402541258b4a02dc2679047024a174c09c892112461f2c48e4139861622443e68f11118a26ec25b89b4824b02dc8798125123e11d4233891306e22462092c5d3061622443e68f110f6623144dc8467134e12044b086a7121103ee10885d681ef04bc081912b0272079c3e040f1812616f40b08a2e81d31b5471040bb9fbe06da050c0a1017625aa071c23f1832042c89540e190ce1de45c640bb928e00244d68209057e1f3c42f8be5132902be0d3830505d5028611c84a4813f027c62e8894813f0eac1db83b91a5501a669a83a51a59002603481ab001101ee6e9812d1a4500360718fb8801301a418186ef00f600340988009033a08a43bf832b144e323c41080c1011e03242a280610d5e02ec133848323990026006814901c201a4006807b01423f6c2fb8009013e02bc83a8edd2199) (ReplayFast.packedGroup 6 0x23ac46f84690f162392130c55b02ae0afc3eb87cd0fa63c543d58909032606f43c58982845f05a41858b1b02ae241c18582bf0f9a3c543f287d30f562c6c0c98a8b134906de25d857682d30c2c58d88ec824f072c0df81cf08ea0c040a580db01b208dc1148233041201d409381b704c20a1c14c830b163623b43eb882913761aa44af808b0a461e0429b894d02ce05a41f5804b0e5643442c689a5045e168478f8c6285332e343e7885f100224e2143c8f306162c6c483426191f6123c4e8815706661f4c3d5818f00061534130860d0c023af466982870a8d09860018b751de6181c76682871e05064e0358555032508be2aa822e836f11d4119896501b611d4414830101a6228c130814b039608cc0e78075024e08a4104896312e2165c1e88f8d0a9a04c42b181b7152909861ca83f9013d049e180814b039608cc0e7807508ea082409388f7057e1f3c483885f100223ea093c2610aa611d41198229046e034c06d83010296072c0e78075053220a44518fd3013e049c7624299860208cc0df80d3098a1374243848b0b023b1428d9061082d049e1e8812684c30c040a581cb0466073c03a81bf08ea0364114882912de263459b8b8d0f9a1f3c788885f131a418c4008581155e282c7a88b68824f0af413782bb0b4e154c0938cdd053209822d3c98d15c62c742ae89ee824f386469e81271bcd168e75c85a31d8e183476045a58e7a16022d1ceb90b46181c75f45a38c063ae2124c2ff0492199413e406980d20ee41db839f1a5d11d618080d304522e8c42b43018466053c18082291542230a180c237045208cc004820906b60afc3e7885f09a60c2c23a8085060220f22d0c37b07d6012c1e58665049e2f3a2aec2f10ab901a603483bd074e3b822c6d061026220da143c2871be9160615d8b09057915f61668f728aeb12fc7974569820a25a22b2cead1d6e0f9c6b9456388ca259a0dbcaf9036e27922b0c9b3126a46bc4cb455d8fc218f2117c41f045d153e24682fd062e10022a3cf031dfe183477a45459362268435d8469136103ce4a480f3132d15060648c808a7714ec1d1821508f914ee107821b05f90f5675186451d390ce60a580ee85871ed4161425b947611c4515413f80120f5209cc0f711ae052c45740f7915e03dc0a6891081ef0ce445780f712461cf409c891681ef03dc48688af122e04e428589210e9211cc48f4139915e11cc48f8139124603dc486850b158e248414a891881ef03dc48e84bf115e0dac624812304b6242c4878325055e09144788787027d04e6239891f01ee247418688af098a3a8409c890f1232203448581610a6e24341b589210956211c2cb8bed09e514de08188188673247c239891681ef245c29b8911061a22bc19c84c101ee247c3c1892103331d3425884dc81ef0ce429b8911061a22bc3a988ab090a1284258892118921ba429d892317c606640dc890b121e2434081823f01ee206229dc8af098212fc2858bcb04b6243442e890f055e1bfc350914e8673119448c4139915e131439e8ea1121e0c4c25e91d71e2a1f34466892106d624345d783390cf204e40b04537829a22ba296c2f70e0214a625583508a230d2c17987bd06a9141e116830489ef12bc82744a39c0e37440938d20848f340c0968daa83f307e4251859b048d128e2518b3a89e724542cc898e819b03344e1859913ed13ae2b089f485c7247434e898a84f70b8c001827a89cf08fc32c870289c70f54328839684e309c47e1432d86e20ddc10d832c89bf119c457830510ee0d6a26bc3d50746173c1eb44d388ce0d5c18282f3010a223a265c6050c12182c3098ef886030c042cb8314897715c47d490d489730b3c85e419f8126067c1ff44b7800a211a0cfcd63033d078e2a581e2885b0ebc2164005800a3662050c005014100260028008896b0014365442d800a10b2259c00510a5129e0028aa4894b00148da4497800a2cca248c00522f512360028c9689030014546447f800a21fa23ec005149911de00289d288eb00145554427800a109a237c00511a511ae0028b6088cf00144d6445f800a2cc222ec005119510ae002842a88b700144ac4457800a2b52226c00515b110e60028ada886300145904425800a29fa211c005133d10860028b2a883b00145ac4419800a2d5a209c00511cd104600289f2880700144ed4401800a279a1f7c00515cd0f7e0028afc87b7001456743d7800a296a1eac00515090f4e00289c6879b001453743a3800a29821cbc00515050e360028a3e86ef001450b4375800a27021b8c00514410d8e0028a4686b700144b54359800a26ba1abc00513110d56002894686a300144ca434b800a26aa1a3c00514910d16002890086770014518432d800a290a195c00514890c860028424862b001454f4305800a24ca180c005154d0bf60028a9685e700144d442e1800a2d7a16fc00515fd0b2e0028b3484bf00145b24227800a2a1a100c5790a7507be25f887c83d32f2c5118f46839b12fc186810322763e54160912a837b23bc8eb89a6836338e401f8bc2835f1454813417d89621d2426e417b8de61bd402541318ad61594354813102f9051e8a786fe82631cf40988138810712c40414139865a0dda098cbd51efd045e16688328223082438781af0362355a077c00512f502ce7339046815f3e7c30a40ad8126)) (q (ReplayFast.packedGroup 6 0x114018826500e200d430f8869058a0d14077807f0aaa0bca03fc3ad1cfe3aac6b88dcf1c76110412b81ad05b5011611680dc803b0c94116819d02c60324500881a800708b401e8003049603d400b807f054200740648558803b0534004816d06aa019c00e80450271007603384a3003a188c24b40678c3e1732022c237068900761fd84a306c60ddc2cf833a800708b400e814d001205242e98325007a0aac10281ff01fe3f341758a010de2000c033809d03660a7402280d507f60d1204ec4031e260f6a022c2c502be04e201ec22d10760be4156868d029a02740d284f9007a07fc0588279008a0d141fd80311f3500f60d2817909f208b401e868c834b08b4346883b0552069409c40b182ee091413e8bb303d5027617c822d0d1a091404e86c7055a05340048218813b0be415685df04f608b434684f902ee05e4417852703fe00f6122822d055a05dc17c883b007a09ec2ef827f105e149c38b820303fa037201ec14d048a08b4156817702920be4192809d1fae046c32e9145007a00c4111834507f641e406e817b03fa02c20d2c14d047606943aa8261869611cc1a84219848a317a0d2c14d0292104c0a681a50e7e0d645d3885f05e6166429641a5855a09140a6800910760c941348759173608b40d2841d08320e3410c90e0834b002417c822d020a11a4170832b043216646088dfd034a44e211dc14d026908de06a81111ffd08ce015823a845311ac0f6c055029d07a66f9912683a715e41008373013d072e15b893c836f26044b189770a16260a0cfc5b5189a07d20b8c1710307015417941718f1a015417980b702e240345b8901882e301541798171016e2dc41a9830482e305c40cb813882e305241ad80b716e20794004849102e2137c1ab4171801205241ad80b716e205c43e687b31186174c0c181ec82e3224426b41698dd61ba412f40e18012119c10883590272065c44888770f9a0d5c0b88e72816b0bbc1bf83368113022475483b71d5502261d883ab1d6901560a4835b00aa0c1409a80b5061616640a48055011214ec2948846816b022409c40b385fe07743fe81d88113022400485ff02d20154182830b09a502260a4835b026a0bc402a8305042a3da43e7885f016e133c07083510b1234fa02ac08906b204d40448169016601541878357163608741a24055973200ac03088170bf2022c26780b501260384636805506b216240e9830f094212741aa40b3827205a404480b5026a0d6418784ff1c6e1f3423d80851e22133c059416982920d6a044c135029200242ff8b770112394c1ad85ff092e021441e88670ef2173c22d41358012119a070c02b0126174406e8d590782067a02ecae908f22b72015c0e108ea0c040a58229046608240e5802b11ee23ec479890711aa0c5c58d402b8396038402e84750602052c06980d9046e08a4119820903d200ac494896512e2237426181350e7a1aa43944135836e25ca015c26104ea05a42ae89390fae26ec39e8fef00561a6409a857d204e1b8485d851d0db509d6470892d0fae264439e8c9284c309844708987091e318a130c26102d305a446c4261861a157449c89a50fae1f940828c6313761e7416086a90f860a2c4af41e98396038423a83010296036c0698237045208240f482bf0f9a1f3c78a885f04c209c440088ed23ae2692138c8e123ae261a130c2bf0f9e217c130880113a2263412c898484c326dc23c8981045f0e1c63e8f3883d308cc4b7847312cd072e07084750602052c0698237045208cc10481cb09b21d2439b81cf03d224a44b288dd12de25cc2a985dd21fe20e44b4878b083e258a0f4cb8d0f9a1f4c788877703d2238446c88eb11de154c2ee90710c32239420f878b11bd07a65c687cd1e223c548eb822f126207a449d422f971a1f3478a87d7137206f43c584791305073e47b88f311aa1f5c48441cb8f2e0c020dfc96512de259c4b1855306c1064e23288e2824f158c4b440e18602052c0698237045208cc10480e1096223a44b68127002615144d0836b18c60bb44a441278e921cdc4d885450f1611e44be40e1846e0c040a588e9041208cc11482370602034c4d9896d05e2318c4d080e10982265c26e880f08e225f203ac2ff1c8a211c324869e80bb08dc114805d126a0c041198229046e034c06d814b08ea073c0e5805d12da01d410488e9057e1f3478a8f5b134203861ee838700f725f4238899680eb01d44d982f1041223a46318829132e26842388f8d12f9017623a83010296034c11b822904660824093805d125a25940ab88fb11c22e343e687d31e2a1eac7ad8193130e32644ba405d8602049c0e581cf08ea052c06c8237045208cc104805d00f606fc39b80e1061a2c6c49c40e1850603844de41bf8d4a2c6c49c8749115a09c429282dd21b6098203dc05d045208cc494405d8602049c0e581bf039e052c06d80d301b208dc1148233041208bc03d89710b2e0204143873d0b4a34842b2812d10b237444b7827904ea1c9402e428791ee25cc46e81b78bba0c642cb8f13141e04142aa896303de25a203dc749115a156c138852504f201ec47b8317036e15342aa85530b462b8c58185d303de3c4c0828af6836f06dc130cebf1d6a0fa46b8407b93d227ac23485dd13ca01ec022918708f2278a117c157045e1d242ad826111aa0afc3e987ab0326) (ReplayFast.packedGroup 6 0x130c01e804300e2022415e81e100831c1426e4033806605ac020812582ce00e42bb809e81ef0c0c04a812501ed059e1e88fa10ae1022601c857701110496047802b03363cb40ce915b218903de00484c302fa02540df81ab1052059c0158009011e05344c682bd110a00246f780f7024a24da0dfc02b00120254047814b1bde0c0c0ec82d90f1e03dc0898937136223ac3eb89b88227140c00440f78012130c0a6817d12dd039e20f8038812b00242618def007a00ac18181d701ce071c04a84dd02fa06fc07b8713039e044c0048def0056039c0e384c302fa00f426e81d7012a0c0c0df80f70e26073c23984691325073e79c8387212d06fe276838909760f1a07bc2d306061bbc38281dd022e099c29281d50cce17c204ac1c70012130c01e809501ee137204ac009098605f42ad80390356039c01581c701ba052c0eb814d1bde01cc7f680591cc602548e8854501120aec21a81cf043a06fa0e3c009098605f406781d7038e07261e8809f0071071e00481c70a7a033c0eb8def079215da0e3c0e70056320400480cf04e60b4c0eb8def007a0c0c3778b970ade10dc20683c88227266423289a281fb0fa40e340e78196039a07bc0090e9237bc01e88b10225039e004803d0606039c7a08749115a075c6f780d501fa03dc7b683d081fb00243a48def007a00e40e488b1013d039e06a820300121d2407e802b0b1200642e081d7011637bc01e86ef03ea074c1c5801701ce10340fe41f58196072601c8113013d03f610180091bde075c2e0874901fa09cc06481c90716074a0e4c0390226035404f4113965a2e3c2b740fd801206ac2e087370e921c140e48def0606004408980fd0d5e081401c80d5019607d2102c38903a703541e44113822603547c640fd849e462c07e82a70d65044e089803901aa032c04f81d3165a093c24442038f2e002207bc38921aa14e407b41fd801217046f7874909760f420fac09f109a2cb420a41eb88e200e20ebc1ab03ae17041bd41d7860600240d58143115906de0018f710bca1d9a0d1c5d3224505ee26181a2828f16d40fa817b234d03160a58171018a2e62063c2af0a120a02035c06b007101a61e78069007103160a5805505e60ae4062814b00aa031c17940c58296015417981470ada08c4062807105264312062c14b00aa0bcc08780c4828f052c11e41459892119c1ab835902720d14042830f0b3e085c71f41238aca35b41f28d6e81ef0f2c272803881db00ac07640ef890a339a075c6f7026a12c43a39064812b075c2864075914a002201cc039130203bc03a850312fd01d62398976807303bc01c814d12c500e601c89790dee3c7c0778da701d500e603a89830072254c077814b0dee3c7c46f84bf01ee25f4091892b012a25fc187833112ee06dc255893f1c6e244c01582e881ef03bc04a897f0072254c350814b11be130403a898306621bdc3a988ab036e1214250893f17960abc42e8146812b01d44c1830f012901d6077803912a61aa44bf814b11be0c3404a403980ea00e44be83090dee3c7c19c80f7012a25fa07bc8df01de234449580f71c8e25e207bcc63042223e203ac0ef130601d4075c14b11bd01d637b8f1f227500e637b8f1f0672237c01c913b130500e607587cf10be00e449f8be512ed00e619c88df028a25d4184803905aa03da01cc0ef095e00e4049892b042a3d3405689770ed2358c255807481d705144ba833911be1fdc1f180eb127e00e44954145861212b458d8e37042a244c729892a81d713f448940c18c263bf205ac30f016901866dc80610a9615240604061a03630e403083cf03d60a6c19c812080c330e414d80612156422c3838121210e1f5409980eb102e052c1e3805500120bcc118877f0c6a0b9c27a814507e107ae61c829b072a1f5403441d787320e9474541b3a1d60bca0d2c35508b6104c147834a805b091418e802c82f343ac1ac417785f21ea20b6c73f0965057614681d68177057432b859d0175057e3a68294823f12fc5a3411185e20bdc1d140b1895a124471f85d70b3e089a001c14d000502762a986c4800702740a4841301620d6409a80030cf22f0407ac86d10be03d2058c0030d561a6c11e4003829a0024001846681233a643018e9a807b12c40044003829a000c048803d0b960d64158834b0292104c87f8447084500f600182b1069600f41aa8345045a0c9428881490272104c0ce82fb02ee058c05883590dba323404240b1833a0bec116817702c6000c3788aba81230d24001c03d029a0d54048814d001205240018325007a119c1a2841305e602c41ac86f106ce1c443988b850686108c24985110696041409c85530ca606741528a011c0a0a7470440b1845a05340a48413001204442334091829a00240a4822d01221d0c058846708260d64088c2c710ba03d65f283508163053404ec03d06a90246116832505a20d32033c1112259000e001803d0bda019a03fcbf5049e047a033c14d0965000e0bb83430005011625783d90121007600e8045143628d2022c5990b2e284200ec98b1432167c5254003829a00240ff822d007a000c005801d008a019c1a2807f013a17b424b409d9d023afc0c3818b1c7a00cc690407f868a019c1aa86230efa125c71e815902710116116800300161f64111801d007a0814752822d064a28041f0814d0012)))) (q (q (q (ReplayFast.packedGroup 6 0xd4425582f70e0221943d882f300aa0284012824503ca29c40ab835b05f20ab42098177068a0ed418b8e75005a09f42e987111fad026e11c835a804b00941ad802b004a026c09a811106a212ac0708009041202ec17982310902391442380cd01f6167c1eb84e3202e02c40b8842481f700ac070809b026a08241a884ab01760bcc11880cd004a0444240864306760c5422b845f202e0b2c07d8266819b10441e9887708ed02ee09a800900aa033424688468137026c05d802501c20d44104835b026a0bdc255831703ca04dc43b8855096e3914321833b08ba115c3e6859d0b26193478a87b30f7e3b2c08181cd23ae0a44299868a8177026c09b802501c20d4410480bb046204d417e8005062a12ac44d410b81ce04ea05dc00906a2009401580e1092e173405d8971021612ac04d82f70e0221943bb885d1e220dc41f7823305e6082408f820110b6005416f85af1e8d047e30d861501ce174c115885a82170dc417983df0ec619442a98f07227a3bf205dc025005603840048229026e00240b5409b826e0094070800900560e8c09f809b08fa08c40b5409b805600941d1830d027e0f5c1a8820903ca09641cb809b002a047c113409b827e0e8c1788137021500960708351001200ac104850704720bcc02a8413062e070c012813f079a089c2ee8f510aea0b0c43840258486009425581a70595009612182f7032e05a418b812f095209040d38807162e20741a3846f087202ec42e8e75004a1ecc0aa87c50bb6026a121c44d06c6126412f42418f5a1ec478888651ea2201c12f41c3845a09d204dc1c30482090c04d4275864613348a540e18012119c13a82f304720d6c104835104ea0bcc1188305061612ac423858904f603641ff82f306a212ac104830b1c8a192411883450056200c05080e1001a307414040e180560fd4070427b84ea2c9c1794275805609d42cc813884eb00ac09c827b00aa09d418b841284eb09ec1a884ab0056099438083451cea09ec2e9802b04ca09d41a884ab0e020d6c02a827d1dca11cc39f834a84fb2174788827d1cea17741ac427d86ea3d441a3427584f60d44255802b061609d213dc05506a212ac01582090a0e09ec23b805507a600242cc84010bfe211c2468b77094d09ee0158351095609cc18682759c6e04e2139c50706b504ee100861a823308c411c802b0412117c1f7813b062a21543e687bf02320b2c19e826782e2108208cc3f50c4e03fc33c829108ae0464234842084cb0bdc09c425d8e7e1352085c54f06ee0e8c23e83d7084a0f4c25e810b18761cd212bc6211fa1092e7e48b94848f146459641078c7e041a11ec1f503d62bc20efc2ff03bd01b61ca806c84770e542ab4237872a109a110c3950855087e1ca908084330e541b24217872a0e12107c395070108161ca855e84070e541904039876600e2100c555007107f61d8803883eb11e401c41ed875e00e20f0c3b90071075e1d3803883ab0e9401c41d3874200e20e7c39f0071071e1cc8038837f0ef401c41b9877600e20dbc3b7007106be189821e83571cec164419f8e7e06da016c2ad0059060e3668200817f005405f417d898e067a0b3c02b0a81058e010842c828718740d7411d8e760a8a08bc02b02c5027e01e91cc812f0dac00440078fae001c8aa405b8846052c4724049934200560be866111fa1f24354873d02ce132434c809f041203e40df84dd10d612bc7f1805b1c8e060c0a180391cae0054079804901aa045c7fe813908e2093439183ab1bb901260d581b8802b05f43e481bf09921cf426e84af1c8e060c72b869910d61aa43308049023a005402d80391fc6050c250816701f2027c10488fd05b20b344068a33012e077c0e380d50c96072420f86d71d79071e10481df01aa2c8c0e440978b9a025c52b8ffd038e085410789710396297c5298a5900fa139a0e3c2090272086c126841f152506fe2ad817c837337641d98cfc83570ee41d58cfa813f05f433086a90e7a059c5198699106a2fb40c1809f1fc63bec0a181cb01de37946ef8f3d03370eac01c409f830619a40be8e47101a059c04f85611291060e0be86a90e7a059c5198699056a1b7a04fc17d11fa1a643e488350e7a2fb418386610d5213243248fe309ba03bc0a184a11e7a391401c872f083e3a5c75e80db0f6e027a0b5c11105e612340b588670ef20cd410e832c82fb05f4519814e8303033c449417d80aa307c17941679c8e059a0b5c2f31002125c5e2843082cf28cc0b381ed05e5059e34c873d02ce198435484c904ba13720b3c6990e7a06e447e82d7059a1f248688167026214e42b9866d10f5059e0c086da824b1d2400440f7819a13aa04ac30504220d6a048c14b03050106265860900820242021c44f08a20fc2020c6090c0e183474f4011801600440394035848e04a40958cf8806700cc094812d1a0d00ce6d6812b19f900c60158009012a023c6f780f70d7600cc0ee85c1006a00c401f8124806b0024181802b012a023c6f7814d01ee1aec01981d905b21e3c0ee814b098600f4021803501ba026402082bd09ba371c38280891b66375423986bf02ce061467c4167947a36044df408981e6072c10e8220808300ac04a808f001237bc07b86bb0066077418181d9098600f4020916680870024181802b012a023c6f7814d01ee1aec01981dd0972) (ReplayFast.packedGroup 6 0xd641878009035202bc062830509be22441ab87cd1e2205c446181a3084501ce004846700e6116c00c835b013a0c1405f80c508461a04209409d8032053c004846700e6116c00c835b00aa1344179886f069602744484073826a01cc057c019029d01ce00c835b018a0c14106830905de01cc1a58335013b1f3c42f80e280e700641ad80c5060a0834177887706ae04741ac85d70139006600c845b0012119c039813901860c14062841301da0d2c08188a706b203a43df80af0fc503b60618305018a104c00c845b01da0d54081831f0012119c03982650272001438c873f06b2447c85a8f1310ba108c2e9880701721fac1ab40ed81860c14062841301e23f1c1ac84bf01d903c600c845b047e094c0618305018a104c004846700e604e41a581a5084645d41ac87ff05e6458442e8a7c81db006422d823f01860c1406284130626040c8958f948187006422d80c306aa08fc0398139032e0c44004846704ca1ba4076834b02921294209919b14d221b442e8c0f14fa06cc1ac40ed81860d54004846700e6099409c86e90032116c0768149082503b611f8197062204bc0d7919b08461e6c00a903706b1030e00280190292104c061834b01da1c643aa873f05e60d6409d8a1481db0c8c1ac82d701860d2c159814908260be40398139032e00242338265000a006422d90b50512108c42e80ed21a2201c17983570eaa05f40ae40e990ba038e883835081871aec0a4841303ca001400c80c3028a0bcc08f8344818705240f28073027200641a28137041630740b740738292006422d80730696104c45383590186394c18240c380e60d2c00c845b0826229c1ac814505e60794191801900e60d2c00283450aa6084c8478831073502be33c829080e70bec00280190292104c09b80af00e62eac15982f3060a28541ac83230b8d02be00c814906aa02bc18280c306b2116c2098137206e386c5f340c3815e0c141aa801908b600540a4842301c6104a057c0af06b2030c0b640af8032116c0628413062604dc1aa823f225640da04ec17108450066004801900060c1200cc14908ce03a41798413063a00141a28213003204e413280f106aa0be43468245055a03d4076873f0f0e0d6200cc14908ce03a4179834504260014209831d02360d5c2cb8019022e0d5417a91850aea218c43283590eea1ddc0cf84cd0696194c2a980af0139045e17d814908ce03a4179834504260014209831d022d046e17d814908ce03a4179834504260014209831d01260b4c0788355022f09141568f2501ea197c791835906d217745cf8f1281eb0ab41a2814908ce03a4179834b04d24382078c00501e2067c13040f18292119c07482f308260d6407a8f5081db16643d6885d14e2361c37e40e981d20d2c076813f027103b6875841306b203a41a58003060a0c740788245055a43fc3c3842310ba045c29480ec822f03a41a5865106a103b604580030df61624076811b09f242e45d1903281e312fc18b835501e2021423488050846217478a8f1117823d1c33c85d32012126c08b814103e903a618e82390eaa1c641aa8ba502720ac40018305068a056410580e8828b0d2c22d88a702f104fe09f83570012119c17b8149082605e4004846721fe108c26383511826339209fc003060a065c00484670292104c8758359100e217442f8ba7144a0d5458b8159068904ee02a813788b6040c209411f8aa6084c7bd40c18c22030208ec32f00aa0014179843f023a13c40d540a18986036406980a0822318440b140a589823c540528bb6820f13048ee40e18d260e1c8c38bfb0be63c2a05dc56d15be1d4c3d186e30b6e23d4083404fa1963e62000c0011a16047c0958dec8003388405d800101c2044402783c11c4a0f147148531021a1bb409487ef1b6220941c18e2f0a0a319c11d851f0c1a38aa000c0e100023884088804f078a38a436186c11c5e38c41c1829f1b6204a46f640e1823e044402783e11c420f0471283c51c52043455f8c271bda014409480e10fda36c208fc0611c4104663fd8236800338840008db1025202ee0308dec80033884088804f078202ec71983490576325400040bb801a013e7118119021a044400080cf01aa363c6aa83e7009e0e1c712404f809e02ec1074119888a0002088c1111c4a073c0864111821a066c0db8e23044a38a207dc0ef0a5503863b284b481773ebc11b40b1829a0012050d0470c422fa2039c4050eaa08d438c82b305ae3c8c05885ab00e615b406640738566101411a87550e320bec16c8ba5016216ac16b8f2302ea0284067887900e6016405d80cd8dca1b8c08386388177187420a40a1979a0d0405080bb03b209e441886e481772f6c1248c51039102c65d28755046a322a050c27f006a1994090850f21a60de204dc75515be1e8c7c9857f020e0df2016c61f111500963e6915c800b04d400282f300aa1e64016400581c20d44255809b005a082411880250142001425b86430b3e117a050c231013600b4070811910ee0c12012c0e1005a00940508009005611b40a2409b805604e2016c0a1004a09140708351001200ac04d82f3092e173402a802d074604fc1e9822d05f2141c15684ab01620974266839706521aac231842481630bcc11385dd1ea221b442f86fb0c9233347ea8ec6805b0024233827300560384004809b092e)) (q (ReplayFast.packedGroup 6 0x22e00280850116037401c84e081170214067801900722832042c1a3022a0024064800501da012431d86390b12174c0f588e3010a266c0f584a105e220444ce4085802e259a01cc1a30072045c076808b010a159c08b80ed0dbe009434980cf0f1100e60af811701da121c73680ef0071057e0af86d302f9039e07980e70c95068e07a808a80e7033c027401980e600620cccc7523a1065e0cc81b7032d06660cc81cf03363b520ccc1991dad067e75481fd1d6906660e38ee0832f07540fe8ed2827b04f43e6405d8a3a0172012c0250336078468d4191807e21120c1c3ed131505f687e904c80130664004407980f200220bdc4f7001102ee05d800881f703ec004409b813600220bcc24b0011013e027800882ef22ec004417582f600220b8cb0b0011037e06f800882df3e6400440ef81de00220afc15f001105b64358008808b011400440ad815a0022098c131001105ae5df80088107020c0044169836200220b1c7a3001105765e1800882b32e540044157970200220aac8570011054e4648008829f2b7c004414d91a200220a5c587001105263278008828b1aa40044141a0ca002209fc8a3001104f631680088277156c00441378af6002209acbf3001104be5b6800882472fb4004411f97d2002208ec7510011046e716800882333f2400441178982002208ac4c30011042e3a68008820f1d040044103898a002207ec737001103d63a9800881e31cf400440ed89ba0022071c4db0011038626c800881b712bc00440c187aa03043078eec81b300242618501157a09da069c0d50391030e061800881a3350c3058d38819b10dc38640c98296002205bcdd1016e192a05fc387078d02f605e8cff1a1102f6096812b1b5d02d66ed81291c1d02c628a8b44815f3cdc10f40a59eba0022050c6d90069027608c87de81230bc418783371e761f3c23d8e5e811b20a40ee851f204d01e62f6863903c6228a039c1e1039e066c693406d80da32f40df8b8680db07840db8b8a80d70c34046813c80bb23d40664049800a0712023c3e9131500e65d180d080570fdc0da40259d5200e468e4019803234a40eb8ed2803300e40e38d2c802f053400c400f93ca040c5684005804a00140078016800b011c002804901d6034c338800f004a00ac09c80a1134e261c05a89a4809302f4012800f008e0014104805d098a1cf43548b6d06ba01244c38b1b0ab6269202ec025001e264c00780bd004a277c0158047000a08242818139134226942558599108d011e00780251326007623989a2802f02c44b4400f81b60014007801d01a6005c31288a2802f003c1188016803b003c118862f002f2e8c0344013808e01b2007c01301b2003a009c00509b6004a007c0db002e3e340e48577002e036c0e480130db23e34007805d0056173407180be802f001406d84c1002e1254076801d01e2038479e401d8056003c02e8115041201cc04e801d057e080403587d30f560642039c0db0056003c02e85cd022a01cc100806b1a6e34ec0e784431a6101ce0028017092a036c015800f00ba17340098115098201cc03c84070886168c030845880f30054260810708aa060c034401781a6003c00980b1180e005c3ad85fb0465005e00284c101a63ed41c38029181a0e4460380db0056003c02e85cd022a00540f580790a323f541728017007e02444c280e701fa007469b4079800a034c7da8387001e0dcc02ec005005612bc1ec80d301b203241fe400f801e034c02e88a903e90176002800f01b2036c06980130e9212c437781150162241411988a900d608042bb8b8b01e9003e00280130e92003c02e84a9133203c40fa405d801e11ec00280130e6e02c4015820912ca025415f89910f9a3cec2e980bd000a0294470400f815e042c02e80af021600ac05e8115000a004c39b87490982082404a8453027226344c8858f0b2a238415f87cd1e221bac0979155085e3d1c5e0815300f21764007410b805604542cd813880bb0014009874900ba0452057c0af000a004c3a480b101e208f2057c00500261d2408a8209057e1f4c3bb80f103ea26340858904802700142608b6d002612c406d80bd005617340578d41025604b47668e1d1e0237aa009c01300090456058896d0056025405e8115000a082409c88e922ba1f343e7885f022e262c40385031365045e00a862d1369045607881f51361043e76f83e91db103f603582011a69017602e85ff01db02c4119405d8bfe02c40788029000a036406d857701da01ac1008b8b00ba12bc07acb93083503c606d80d3045d03b62ff80d301b608bc03940e9895a2592012c0250162158a071c02b015d03265f4825717e5030e05c8bf2804b030c015820923ae025401240c3817a064a012cf15004902860508004817f3adc69081ed1d5902f60a58004816f159407e8122815f0b8c09c859b09e50276058802b00fb25c403e8a630b3202f44c5409585de04e2048c12d007206fc0f08dd91be6378a045c1f503d62662042c487090639b4570407383ea096a02acf3d053e2102004c01906b6002423382f100e6116c80a80af0f9a01540b88f1105e6108c5dd8359202e11a41a540738032053c039813901160024233800500320d6c0628327016e0244182855106160454087852f0192039451781dd010a16241a28095108d01ce00c835b00e6) (ReplayFast.packedGroup 6 0x4c02f8e10806b004c7088e190372074c68480351c25004e00980051bfe000c06a8d5300c60f0c0128e1880c7004c010c0cf02dd004e0028dff1a1200840f6835f039202f45fc81d11bf2161428981851aa6032c6c680a70025017e08a80ed17a2146408c803f017900de6118c25022a01942a5812f006e01bc07c4059984606240c58df91c1637fc03281f280ab045c09740538ad22372025c177002e2374476805311c6012c187878280a70174477404b91d601240014045808201ca007c109001d01064d189df0f06269201dc07311c62bb457890ff15e500e61328c4912e100d602c903e8057055406d88bc800300e403280350002004609981f0800300e40008065207e00d45d183d901b6030c86287d9000617cc1b680d8800300e406d8001002200ea000c03901b60004015844302964072015c001006a00e40bd80b1173a01140bd851501b63d3401c8ba30a9601940ba80c30fb215cc21b85c8800300ac01a800101b600e4032903f0077034c7a6402b8072014c015403580722e8c08a81f6800300d46868001031638ea01cc155067e055a01ac0351a3e061c6884035830a454a00cc3c9003100ae0bd8bdb0149007e00f801b006240ac29c811d1eda027c15e401f806200ac29a801e8057006c01585771f5214647c6402b8a72006c018902b00563db404f402b80621df4018902b003615dc002801f0192047407c8a77006a371c142802b1816373467c83bf0222015200fc0312056001406a80670271006e00d8003002e15b40028125012e00e407c86d71bae0224743401b80760104001856d0036032407b401b807640ac040804102fe000c2b585390192006c36986d901c6038446a801f078a0f0c27480d5019e017c73185830096093c06b405f850202da00fc6d90192000c002801f0792299c3c8840f01c9007e002880314ce235200dc0c90036000c0028ea31d9a1b5c02f83c5077e200c6a08ee7003e39c202fccc911c5010601d8003002e15b409885d300be05fc020405f80fa017c4b84041808203bc01d80030ada04c42e9830d012a369c19b87cd0f9e3c4442f8f4703f23cf45c48b5c8083000c098856d007640ac36686d90081017e132897301d22042020c017008200142e980b90dc201b404a892703f2369c7408b5b043a2902020c5d303b6010404a892702c226d44c88b1b137501064b8826512ca25b44b98575125100ee00180170ada04c429c85d3010600ec02f804101920e1c03188dd00db25a41d4897280c71a94031806d11b223a447088d504222c6a036c2f1124e24244da85ef1321018e4d288ed075226ea020c003002e15ac02086d90dae1b440778063056a16442804063808214e404180030ada00ec02f82af1095010629c80830076050c0208063011e162c7cd8bf880c7067403680028083067429c8083000615b401d805f028601b436986cd018a000c2b58005008203e48ab80a1059e018c03f85008083023c369800502a21e1201dc5390106050c001856d0262001403880d50a7207740208173007617f2036c005006607740ef840f10b20f2202fc0050792302c047808c80bb041c081814d01da05ac3f387dc80ab346c0968dca809303d402a856d0091015602a800501ea3e4c2b6805d02c5015607a805f01de015400280f51f26017c0a785d30b1201b4075812700ea02444cd807b88ca2692039c46512d101b607a823905623e4c0b1851d0135017e07a805f0ada00147c9806d0a3e02fa036c005029e03d47c9817101d601cc74a405f822a03240a9805f01d600140a785d300da01cc03d89bb134a202c476407b81ea01cc0368005029e174c7c98589002e01ec048808503262792042c80b12d101ee03980758bce269a039c005017603d42b688f5029e3e4c00b80ef0a1e05243af854318c20ad2036c00501ea053c2e98f930b12005c075895f12c202444a8405f81d603d40028f93029e13d427d8e950d7214740a4405784c603e2021c513015e0592020c1dd1ab62f5a01dc1a103bd00e608d902b00e900ce00280dc805f045c076402980521512015c1cb01e600a610d8138804b184c84c40118a7a048c1ec86d9187e407406f400b81aa047a001c00b1ff6000a005c003000a002c06e80290076070482d8e6102aa04d4278806d008a0d3c1f98115072200aa005c0cb000a004402f8223081e005c0018115017210240b4802501b6047c0ae800b0052127c8b2838f028e010c21980a90b6207ac0b08966804b000c0028df303d246fc020807a8023032c00180690a320dcc00180690a32055c08f8123048e187429c857f0022012c08180f1027604bc3f84011800a431464440038066009400181b7033600cc0028057186a07ec01c853f0aee10a47fb8573217600447b7802f09de059c1ff80c701ce37146da8d4b035a04e201cc197016a152c6dc8eaa800700e40f58003010a07ec0394085832e04a40cf901b1c1a07f470a40739bb207f46f14003986a015c01980050a7e15dc2148ff70ae642ec0088f6f000600bc28b816707fe0934062807514be284c53c8a7b138a15745364039806600960e480190aee213c0128c390da21b640b6403380e6022c06a8039006501ce0428073003100e60f0819b01aa006401c806320021c9c6824039810a14f401c83928067021400c853d007221348e790010065))) (q (q (ReplayFast.packedGroup 6 0x1e00e80190062001a00cc001003e2642003c0110272086c788801d0b36001c00183871e7230cc0678018800f004400585d31e8e18542a98908800b002c00087cd1e2a475c3e987ab0f9e1ebc7888011003a032400289a504e206f44d188890062229c8a18bb71e8e3d4404a81390052255c08080990ba624c42cd8325040e23fc0ca8553031e06ec0ad8006803b0044005800d027600844d28da723ae025478a87cd0039008600680138022000406480130f9a1f3c78a885f100209c2009c8cd00150036001825100190046005801712da0c3400889b1002604ec4d98783132d004e00b80110a8a25b4005830d004d004600b896d0022252400989b5022626cc2858996802700544d08465132d0046008801712da002c1868015004d004600b896d012e26cc178800b1b4e2682004c00900060e1c00c80fa801f005c0648015028a03c40078121002500360018387002200341ee80cf00320664619400d8012003200fc00b112e000a008c00304a20e1c42886ab0d5a0f7482884f10301002e06488e30002005c46e88e10952002c09c801111d2119402d801f11d6005408988ef015623b200fc0c908e6238a008c0c90095002e064800b009623a2005c0c9006223b400b88dd04aa00044708c1510ce1de45c688d48003002c00b800111ed002e012800b002216e400180490b1200ac00f807b0ca200845e2865110ba20ac4d1402b80060044005802d00a9009600880c90096002c2c480030022017402485b90b7a025400b80c9061a00944cd89bb08ca07bc02240258d1e3e92008c011019223a41868997004a15144d88783136604ec013402580220324474830d01b6000c0ac89b508ca07bc4d0401d857e0854729893880230074008800b0b120004064890711aa204c5e24021819223aa00ec01d01fa009400180310226032409c821b057e1f3401088eb04d626e2010c4730021007606d80110042044c017801c804b00c401080950192277c19b88e5027a269a010c4650023032401080110062238c00d813880230084064801111c5008606488e300420c340018993133604ec0f7899c8043032447182f10006002c2c48993119a1f343e78f1510be1c0423d8881185d007e00b80c911c6259c4c980118d02266a005c011001600ac4c9400b802e00444b3800b132e032401288e2802300ac00f8011095600ac019800b004226944d98025803602b409c4021805600cc0058031027604e40108113004a1512019c01700e50046008802b81b6000c83f80cb1151009e00181ef1369008e44f803101290046008801f88ca016a008c011000605ec1b6836f001602b409c801f0046008408289a1004b04f427f40238022000c0bd836d06de002c00f802122863c543e684ff08ca2682010c9b50036269a00fc30d02f204ec2a28e3700362692008c00302f60db406d80170192001446e811507b241fc06588a9082e174402985d307163c4c00887d9003e25ca005c17b0006001401086350c76042c00583c1070e032402580030092017400b840f0066024c01d80230082264a011c0170072369a005c021001601a2010c003077e00aa00fc0db019a063200dc4bd020a01aa00cc0690032008c00b8021082a04542fd85d102de007c00d875a804701a429f8e54803301a429f8018804314fc027801981723952004c0030042006406a8003000a002474b8eed1afa008c00980271d7a01341e38ee303ce14c410b87e91ebe028c086839d02523792011c00900c23af2004c0cf02de000c03880cf006a3e6c0048de701aa35fc011801900ee0f0476d83e7087a021c10c4009800601c406480cf006a3e6c07f801901aa005c002802502de0f0401b805d009218e402585d308163c4c0048973113e369c05f8041168500de01f861301e604fc002840b024603b401b803d0b9a409c29080b2807f000c0028d6b00ae3a32012cdc9004a11fc1e08de08033033c01f80191b4900fe00180218786008200cc005019e368c06a80030a9a00641e0816e806f001431d80c1131600dc1f380431db500de6bb83e51b0500966ef8de7004a353200ccda51b3a351c0128da0801b00dc0958013003200340958013187201a201bc069003214640028d391a3234cc01b803f0006004c028844904423ebc107403f80d2006461c800d801a162a01bcd390bfe03443088d41028200f406d9026806b05bc013c00300260f0c1e0800501aa00dc0138d7d1afe35ac3099089174630146c2807908962682013c00307860f0406a8013006e04dc0138cdf006a1fb4067813e804f000c1e183c101aa001400980370252033c09b8017007e009c09f404387fe262c087909907da3bca013c3c30246011c01380571bca010c77980c10305010e0a0803d01f2395c2e6825304de3bdc0d4810d0876010a02bc3e7013a1dc2023c543078232ac6ef908b1f660a5c0ff8056807f00142ff80490c720af40239099195600fc6ef404799aa379401fc26d209500de7628d751d7a3ac400280251d0d00d60948de68027385c0098e110246017c01a80691c26386400280cf1bfe11fc6c64035806a004c70883c11c3202f40098e11007e050409180370322354c70e860d008d00fe01a80131c220f0468481230bfe02f401f8383006e016470f8d530d86081441187fb022a080c07683e9108a387201ac0350246) (ReplayFast.packedGroup 3 0x400b800512ca004400580c90006001c4b9831b03de25a4029846121fe42d47898a150f3625bc4a885d31252217c0898325017225c43fc88070271001e0028017001e25bc003846912d1001e002800f00190016008800b0002001400380150012004c4c8855d1211004e00f8006801300140038113002a007c4dd40078022002c00980070036475c09c8f1500621f345c68906800f004c00281131349001600380130009001e00b801d000a1bdc3ad8008800b004400e800b002e001427e813900621d6c4db89bb21fe00244d24005803a1f343e98777000a0064003801f1371006608b800b002e1d6c4dd80ef1795)) (q (ReplayFast.packedGroup 1 0x8a003c003000201742398993003e2672001c0030002012402e89b91332119400f89a2800b000c000804900ba002c00b897312de43fc00f89688003) (ReplayFast.packedGroup 0 0x14000805d0016000c0038da721fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27481 : (runProg 6 (evenMask 217) (s27481,get4 s27481 0) p27481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h64 h72 h76 h78 h80 h83 h84 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s27481 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1190,Z5302,Z1190,Z1190⟩,⟨(R Z1974 u104 104),Z6214,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2841,(R Z7343 u28 28),Z2841,Z2841⟩⟩,⟨⟨Z247,(R (R Z4151 u14 14) u78 78),Z247,Z247⟩,⟨Z1357,Z5499,Z1357,Z1357⟩,⟨(R u45 Z2312 45),(R Z6512 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3009,(R Z7638 u28 28),Z3009,Z3009⟩⟩,⟨⟨(R u12 Z513 12),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1533 93),Z5748,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,Z6767,Z2522,Z2522⟩,⟨(R Z3182 u64 64),Z7844,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R u83 (R Z986 u81 81) 83) u84 84),(R (R Z5155 u14 14) u78 78),(R (R u83 (R Z986 u81 81) 83) u84 84),(R (R u83 (R Z986 u81 81) 83) u84 84)⟩,⟨(R Z1787 u39 39),Z5992,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2714 113),Z7029,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1224 u8 8),(R Z5368 u84 84),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2044,Z6270,Z2044,Z2044⟩,⟨Z2870,(R Z7501 u28 28),Z2870,Z2870⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4244,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u83 Z1400 83),Z5555,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2329,Z6556,Z2329,Z2329⟩,⟨Z3035,Z7680,Z3035,Z3035⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5100 u14 14) u78 78),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1582 93),(R Z5797 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2555 113),(R Z6834 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3237⟩,⟨⟨(R u93 Z1077 93),(R (R Z5179 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1824,Z6034,Z1824,Z1824⟩,⟨Z2756,(R Z7136 u64 64),Z2756,Z2756⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3843,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1266 29),(R Z5407 u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2156,Z6384,Z2156,Z2156⟩,⟨(R u113 Z2927 113),(R Z7519 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z343,Z4567,Z343,Z343⟩,⟨(R u29 Z1469 29),(R Z5633 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2409 109),(R Z6610 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u44 Z3060 44),(R Z7719 u28 28),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z750,(R (R Z5118 u14 14) u78 78),Z750,Z750⟩,⟨Z1645,(R Z5841 u106 106),Z1645,Z1645⟩,⟨(R u113 Z2612 113),(R Z6877 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3298⟩,⟨⟨Z1124,(R Z5203 u84 84),Z1124,Z1124⟩,⟨Z1848,Z6094,Z1848,Z1848⟩,⟨Z2778,(R Z7214 u64 64),Z2778,Z2778⟩,Z3574⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3875,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1335,Z5459,Z1335,Z1335⟩,⟨(R u44 Z2243 44),Z6472,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2972,(R Z7543 u104 104),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5064 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1494 93),Z5713,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2491 49),Z6676,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3102 u108 108),(R Z7770 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z906,(R (R Z5137 u14 14) u78 78),Z906,Z906⟩,⟨Z1723,Z5864,Z1723,Z1723⟩,⟨Z2654,Z6955,Z2654,Z2654⟩,Z3315⟩,⟨⟨Z1146,Z5253,Z1146,Z1146⟩,⟨Z1924,Z6162,Z1924,Z1924⟩,⟨Z2815,(R Z7264 u64 64),Z2815,Z2815⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1201,Z5308,Z1201,Z1201⟩,⟨(R u103 Z2016 103),(R Z6230 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2847,(R Z7350 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4165 u14 14) u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1376,Z5505,Z1376,Z1376⟩,⟨(R u109 Z2316 109),(R Z6524 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3018,Z7643,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z522 12),(R (R (R Z5087 u14 14) u78 78) u84 84),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1554 29),Z5759,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2526 49),(R Z6778 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3201,(R Z7848 u64 64),Z3201,Z3201⟩⟩,⟨⟨Z1005,(R (R Z5160 u14 14) u78 78),Z1005,Z1005⟩,⟨(R u103 Z1797 103),(R Z6000 u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2734,(R Z7042 u28 28),Z2734,Z2734⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3801,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u72 Z1230 72),(R Z5378 u84 84),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6356,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2877,Z7506,Z2877,Z2877⟩⟩,⟨⟨(R u72 Z328 72),Z4336,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u83 Z1406 83),Z5578,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u45 Z2334 45),Z6564,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3043,(R (R Z7689 u28 28) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R Z5104 u14 14) u78 78),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1592 93),(R Z5801 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2574,(R Z6840 u104 104),Z2574,Z2574⟩,Z3258⟩,⟨⟨Z1095,(R (R Z5183 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1828,Z6056,Z1828,Z1828⟩,⟨Z2763,Z7176,Z2763,Z2763⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3850,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1287 93),(R Z5411 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2198 44),Z6396,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2946,Z7525,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z380 72),(R Z4596 u106 106),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1477 29),Z5638,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2420 109),(R Z6618 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3080,(R Z7724 u28 28),Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5123 u14 14) u78 78),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u80 Z1651 80),(R Z5846 u106 106),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6903,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,Z3302⟩,⟨⟨Z1131,Z5218,Z1131,Z1131⟩,⟨(R (R Z1866 u104 104) u108 108),Z6106,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2782,(R Z7237 u64 64),Z2782,Z2782⟩,Z3595⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3880,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1343,Z5467,Z1343,Z1343⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6482,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2983,Z7553,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5069 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1498 93),Z5722,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2503 49),(R Z6688 u64 64),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7803 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z927,(R (R Z5142 u14 14) u78 78),Z927,Z927⟩,⟨Z1736,Z5872,Z1736,Z1736⟩,⟨Z2666,(R Z6974 u104 104),Z2666,Z2666⟩,Z3319⟩,⟨⟨Z1158,Z5265,Z1158,Z1158⟩,⟨Z1940,Z6186,Z1940,Z1940⟩,⟨(R u103 Z2821 103),Z7285,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1206,(R Z5318 u84 84),Z1206,Z1206⟩,⟨(R (R u103 Z2024 103) u104 104),Z6246,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2856,(R Z7361 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4172 u14 14) u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R Z1384 u19 19) u28 28),Z5531,(R (R Z1384 u19 19) u28 28),(R (R Z1384 u19 19) u28 28)⟩,⟨(R u109 Z2320 109),Z6536,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3026,(R Z7661 u104 104),Z3026,Z3026⟩⟩,⟨⟨Z551,(R (R Z5091 u14 14) u78 78),Z551,Z551⟩,⟨(R u29 Z1564 29),(R Z5771 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2531 49),(R Z6818 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3208⟩,⟨⟨(R (R Z1014 u19 19) u28 28),(R (R Z5164 u14 14) u78 78),(R (R Z1014 u19 19) u28 28),(R (R Z1014 u19 19) u28 28)⟩,⟨(R u103 Z1809 103),Z6012,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2742,(R Z7084 u28 28),Z2742,Z2742⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u72 Z1237 72),(R Z5385 u84 84),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u45 Z2084 45),Z6364,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2887 u104 104),Z7510,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u72 Z332 72),Z4492,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1446,Z5585,Z1446,Z1446⟩,⟨(R u109 Z2358 109),Z6578,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3047,(R (R Z7696 u28 28) u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5109 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,Z5808,Z1606,Z1606⟩,⟨(R u49 Z2578 49),Z6851,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3263⟩,⟨⟨Z1111,(R (R Z5187 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u44 Z1832 44),Z6068,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2770,Z7203,Z2770,Z2770⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3856,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1304 u81 81),Z5430,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2233,(R Z6452 u28 28),Z2233,Z2233⟩,⟨Z2958,Z7533,Z2958,Z2958⟩⟩,⟨⟨(R u72 Z385 72),Z4684,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u93 Z1486 93),Z5657,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2424 109),(R (R Z6625 u64 64) u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3087,(R (R Z7731 u28 28) u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5127 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5850 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,(R Z6921 u28 28),Z2645,Z2645⟩,Z3306⟩,⟨⟨Z1135,(R Z5228 u106 106),Z1135,Z1135⟩,⟨(R (R Z1870 u104 104) u108 108),Z6130,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2786,(R Z7243 u28 28),Z2786,Z2786⟩,Z3616⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3884,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1348,Z5477,Z1348,Z1348⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z6492 u64 64),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R Z2993 u106 106),(R Z7560 u64 64),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u12 Z473 12),(R (R (R Z5073 u14 14) u78 78) u84 84),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1504 29),(R Z5735 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2508 113),Z6704,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7810 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5146 u14 14) u78 78),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1754,Z5958,Z1754,Z1754⟩,⟨(R Z2676 u84 84),(R Z6986 u28 28),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3327⟩,⟨⟨(R Z1173 u19 19),Z5276,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z1956,(R Z6192 u28 28),Z1956,Z1956⟩,⟨Z2828,Z7311,Z2828,Z2828⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨Z35,Z3771,Z35,Z35⟩,⟨Z1214,(R Z5323 u84 84),Z1214,Z1214⟩,⟨(R (R u103 Z2028 103) u104 104),Z6258,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2865 u64 64),(R Z7387 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z300,(R (R Z4187 u14 14) u78 78),Z300,Z300⟩,⟨Z1392,Z5541,Z1392,Z1392⟩,⟨(R u109 Z2324 109),Z6548,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3031,Z7673,Z3031,Z3031⟩⟩,⟨⟨Z557,(R (R Z5096 u14 14) u78 78),Z557,Z557⟩,⟨(R u29 Z1568 29),Z5783,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2551 113),(R Z6828 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3229⟩,⟨⟨(R u29 Z1056 29),(R (R (R Z5175 u14 14) u78 78) u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u44 Z1820 44),Z6022,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2749,Z7089,Z2749,Z2749⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u72 Z1247 72),(R (R Z5398 u84 84) u106 106),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R Z2133 u106 106),(R Z6372 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2891 u104 104),(R (R Z7514 u28 28) u104 104),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4553,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5606,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2386 45),Z6592,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3051,(R (R Z7708 u28 28) u104 104),Z3051,Z3051⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5113 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5812,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3294⟩,⟨⟨Z1118,(R (R Z5191 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u44 Z1836 44),Z6080,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2774,(R Z7207 u104 104),Z2774,Z2774⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1328 u28 28),Z5443,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2238 u108 108),Z6460,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2965,(R Z7538 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R (R Z5059 u14 14) u78 78),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u93 Z1490 93),Z5700,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2471 80),Z6664,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3096,(R (R Z7747 u64 64) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z894,(R (R Z5133 u14 14) u78 78),Z894,Z894⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5854,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2650,Z6949,Z2650,Z2650⟩,Z3311⟩,⟨⟨Z1142,Z5234,Z1142,Z1142⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6148,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2792,(R Z7249 u104 104),Z2792,Z2792⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4124 u14 14) u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1353,(R Z5490 u106 106),Z1353,Z1353⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z6500 u28 28),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z2999,(R Z7633 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z5078 u14 14) u78 78) u84 84),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1527 93),Z5742,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),(R Z6753 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3176,Z7833,Z3176,Z3176⟩⟩,⟨⟨(R u83 Z980 83),(R (R Z5151 u14 14) u78 78),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨(R Z1762 u106 106),Z5984,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2680 u84 84),(R Z7010 u104 104),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3339⟩,⟨⟨(R u83 Z1181 83),Z5284,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z1969,Z6200,Z1969,Z1969⟩,⟨(R u103 Z2832 103),(R Z7319 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u83 Z1192 83),Z5303,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z1975,Z6218,Z1975,Z1975⟩,⟨Z2843,(R (R Z7345 u28 28) u104 104),Z2843,Z2843⟩⟩,⟨⟨Z257,(R (R Z4152 u14 14) u78 78),Z257,Z257⟩,⟨Z1358,Z5500,Z1358,Z1358⟩,⟨(R u109 Z2313 109),(R Z6516 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3011,(R Z7640 u28 28),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z518 12),(R (R (R Z5084 u14 14) u78 78) u84 84),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1535 93),Z5751,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),(R Z6768 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3183,(R Z7845 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u83 (R Z988 u81 81) 83),(R (R Z5156 u14 14) u78 78),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨(R Z1788 u39 39),Z5994,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2719 113),(R Z7030 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1225 u8 8),(R Z5373 u84 84),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2047,(R Z6290 u64 64),Z2047,Z2047⟩,⟨Z2871,Z7502,Z2871,Z2871⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4256 u84 84),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1402,Z5557,Z1402,Z1402⟩,⟨(R u45 Z2330 45),Z6558,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3037,(R Z7681 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5101 u14 14) u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1583 93),(R Z5798 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2556 113),(R Z6835 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3242⟩,⟨⟨(R u93 Z1082 93),(R (R Z5180 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1825,Z6046,Z1825,Z1825⟩,⟨Z2757,(R (R Z7151 u64 64) u104 104),Z2757,Z2757⟩,Z3467⟩⟩,⟨⟨⟨Z87,Z3847,Z87,Z87⟩,⟨(R u29 Z1267 29),(R Z5408 u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2161,Z6386,Z2161,Z2161⟩,⟨(R u113 Z2933 113),(R (R Z7521 u28 28) u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4568,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1470 29),(R Z5634 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6612 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u44 Z3066 44),(R Z7720 u28 28),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z5120 u14 14) u78 78) u106 106),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1648 80),(R Z5842 u106 106),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2613 113),(R Z6880 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3299⟩,⟨⟨Z1125,Z5213,Z1125,Z1125⟩,⟨Z1854,Z6096,Z1854,Z1854⟩,⟨Z2779,(R Z7227 u28 28),Z2779,Z2779⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1336,Z5460,Z1336,Z1336⟩,⟨(R u44 Z2245 44),Z6474,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2973,(R Z7544 u104 104),Z2973,Z2973⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5066 u14 14) u78 78) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1495 93),Z5714,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2492 49),Z6680,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3103 u108 108),(R (R Z7775 u64 64) u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z907,(R (R Z5138 u14 14) u78 78),Z907,Z907⟩,⟨Z1733,Z5867,Z1733,Z1733⟩,⟨Z2659,Z6956,Z2659,Z2659⟩,Z3316⟩,⟨⟨Z1147,Z5258,Z1147,Z1147⟩,⟨Z1930,(R Z6168 u64 64),Z1930,Z1930⟩,⟨(R u103 Z2816 103),(R Z7266 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1202,Z5310,Z1202,Z1202⟩,⟨(R u103 Z2020 103),(R Z6232 u64 64),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2850,(R (R Z7352 u28 28) u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4167 u14 14) u78 78),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R (R Z1381 u19 19) u28 28),Z5508,(R (R Z1381 u19 19) u28 28),(R (R Z1381 u19 19) u28 28)⟩,⟨(R u109 Z2317 109),(R Z6528 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3020,Z7646,Z3020,Z3020⟩⟩,⟨⟨Z531,(R (R Z5088 u14 14) u78 78),Z531,Z531⟩,⟨(R u29 Z1555 29),(R Z5768 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2527 49),Z6794,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3205⟩,⟨⟨Z1008,(R (R Z5161 u14 14) u78 78),Z1008,Z1008⟩,⟨(R u103 Z1798 103),Z6006,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2736,Z7054,Z2736,Z2736⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3811,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1231,(R Z5379 u84 84),Z1231,Z1231⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6358 u28 28),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2879,Z7507,Z2879,Z2879⟩⟩,⟨⟨(R u72 Z329 72),Z4376,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1409,Z5579,Z1409,Z1409⟩,⟨(R u45 Z2335 45),(R Z6568 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3044,(R Z7691 u28 28),Z3044,Z3044⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z5105 u14 14) u78 78),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1593 93),Z5802,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2575,Z6842,Z2575,Z2575⟩,Z3259⟩,⟨⟨Z1096,(R (R Z5184 u14 14) u78 78),Z1096,Z1096⟩,⟨(R u44 Z1829 44),(R Z6058 u28 28),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2764,(R Z7177 u28 28),Z2764,Z2764⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3852,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1292 93),(R Z5413 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2199 44),(R Z6398 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2947,Z7527,Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4601,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1483 29),Z5643,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2421 109),(R Z6620 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3082,(R Z7725 u28 28),Z3082,Z3082⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5124 u14 14) u78 78),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u80 Z1652 80),(R Z5847 u106 106),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 (R u83 Z2617 83) 113),Z6907,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,Z3303⟩,⟨⟨Z1132,Z5220,Z1132,Z1132⟩,⟨(R Z1867 u104 104),Z6114,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2783,(R Z7238 u28 28),Z2783,Z2783⟩,Z3613⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3881,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1344,Z5468,Z1344,Z1344⟩,⟨(R u44 Z2253 44),Z6484,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2985,Z7555,Z2985,Z2985⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5070 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1499 93),Z5723,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),Z6692,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7804 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z928,(R (R Z5143 u14 14) u78 78),Z928,Z928⟩,⟨Z1737,(R Z5922 u104 104),Z1737,Z1737⟩,⟨Z2668,(R Z6981 u64 64),Z2668,Z2668⟩,Z3321⟩,⟨⟨(R Z1169 u19 19),Z5267,(R Z1169 u19 19),(R Z1169 u19 19)⟩,⟨Z1941,(R Z6189 u28 28),Z1941,Z1941⟩,⟨Z2822,(R Z7286 u64 64),Z2822,Z2822⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1208,(R (R Z5320 u84 84) u106 106),Z1208,Z1208⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6252 u28 28),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2859,(R Z7369 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4179 u14 14) u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R (R Z1385 u19 19) u28 28),Z5533,(R (R Z1385 u19 19) u28 28),(R (R Z1385 u19 19) u28 28)⟩,⟨(R u109 Z2321 109),(R Z6538 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3028,(R Z7662 u104 104),Z3028,Z3028⟩⟩,⟨⟨Z554,(R (R Z5092 u14 14) u78 78),Z554,Z554⟩,⟨(R u29 Z1565 29),(R Z5773 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2532 49),Z6819,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3209⟩,⟨⟨(R Z1015 u28 28),(R (R (R Z5172 u14 14) u78 78) u106 106),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1815,Z6014,Z1815,Z1815⟩,⟨Z2743,Z7085,Z2743,Z2743⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3821,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u72 Z1241 72),(R Z5386 u84 84),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z2121 109),Z6366,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2888,(R Z7511 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z4527 u106 106),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1452,Z5586,Z1452,Z1452⟩,⟨(R u109 Z2363 109),Z6580,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3048,(R (R Z7704 u28 28) u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5110 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5809,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2586 49),(R Z6855 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3291⟩,⟨⟨Z1114,(R (R Z5188 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u44 Z1833 44),(R Z6070 u104 104),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2771,(R Z7204 u28 28),Z2771,Z2771⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,Z5432,Z1307,Z1307⟩,⟨Z2235,Z6454,Z2235,Z2235⟩,⟨Z2959,Z7534,Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4705,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u93 Z1487 93),Z5658,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,(R (R Z6626 u64 64) u104 104),Z2435,Z2435⟩,⟨Z3089,(R Z7733 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5128 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5851 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2646,(R Z6931 u64 64),Z2646,Z2646⟩,Z3307⟩,⟨⟨Z1137,Z5230,Z1137,Z1137⟩,⟨Z1871,Z6134,Z1871,Z1871⟩,⟨Z2787,(R Z7244 u28 28),Z2787,Z2787⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3885,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1349,Z5478,Z1349,Z1349⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z6494 u28 28),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z2994,Z7562,Z2994,Z2994⟩⟩,⟨⟨(R u12 Z475 12),(R (R (R Z5074 u14 14) u78 78) u84 84),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1505 29),(R Z5737 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),(R Z6708 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7811 u64 64) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5147 u14 14) u78 78),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1759 u106 106),Z5962,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2677 u84 84),(R Z6987 u28 28),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3328⟩,⟨⟨(R u83 Z1175 83),Z5280,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨Z1957,Z6194,Z1957,Z1957⟩,⟨(R u103 Z2829 103),(R Z7312 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3773,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1216,(R Z5325 u84 84),Z1216,Z1216⟩,⟨(R u103 Z2029 103),Z6260,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2866 u64 64),Z7390,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z314,(R (R Z4188 u14 14) u78 78),Z314,Z314⟩,⟨(R u83 Z1394 83),(R Z5544 u106 106),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u109 Z2325 109),Z6550,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3032,Z7674,Z3032,Z3032⟩⟩,⟨⟨Z558,(R (R Z5097 u14 14) u78 78),Z558,Z558⟩,⟨(R u29 Z1569 29),Z5784,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2552 113),(R Z6829 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u29 Z1057 29),(R (R (R Z5176 u14 14) u78 78) u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1821,Z6024,Z1821,Z1821⟩,⟨Z2750,Z7091,Z2750,Z2750⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1249 u84 84),(R (R Z5400 u84 84) u106 106),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u44 Z2150 44),Z6378,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2892 u104 104),(R Z7516 u28 28),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z340,Z4556,Z340,Z340⟩,⟨(R (R Z1464 u76 76) u84 84),Z5611,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2394 45),(R Z6600 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3052,(R (R Z7709 u28 28) u104 104),Z3052,Z3052⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5114 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5813,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2603 113),Z6869,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3295⟩,⟨⟨Z1119,(R (R Z5192 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1837,Z6082,Z1837,Z1837⟩,⟨Z2775,Z7209,Z2775,Z2775⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1329 u28 28),Z5449,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R Z2239 u108 108),(R Z6462 u104 104),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2967,(R Z7540 u104 104),Z2967,Z2967⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R Z5060 u14 14) u78 78),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u93 Z1491 93),Z5701,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2477 80),Z6668,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3099 u108 108),(R Z7758 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z895,(R (R Z5134 u14 14) u78 78),Z895,Z895⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5859,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2651,Z6950,Z2651,Z2651⟩,Z3312⟩,⟨⟨Z1143,Z5242,Z1143,Z1143⟩,⟨(R u109 Z1906 109),Z6150,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2794,Z7251,Z2794,Z2794⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4132 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1354,(R Z5492 u106 106),Z1354,Z1354⟩,⟨(R u45 Z2297 45),(R (R Z6502 u28 28) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3000,(R Z7634 u28 28),Z3000,Z3000⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z5079 u14 14) u78 78) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1528 93),Z5743,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),Z6754,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3179 u64 64),Z7835,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R u83 (R Z983 u81 81) 83) u84 84),(R (R Z5152 u14 14) u78 78),(R (R u83 (R Z983 u81 81) 83) u84 84),(R (R u83 (R Z983 u81 81) 83) u84 84)⟩,⟨(R Z1763 u106 106),(R Z5986 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2682 49),(R Z7011 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3341⟩,⟨⟨Z1184,(R Z5295 u106 106),Z1184,Z1184⟩,⟨(R Z1971 u104 104),(R Z6202 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2833 103),(R Z7332 u28 28),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3741,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u83 Z1193 83),Z5304,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R Z1976 u104 104),Z6222,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2844,(R Z7347 u28 28),Z2844,Z2844⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z4155 u14 14) u78 78),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1359,Z5501,Z1359,Z1359⟩,⟨(R u109 Z2314 109),(R Z6518 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3012,(R Z7641 u28 28),Z3012,Z3012⟩⟩,⟨⟨(R u12 Z519 12),(R (R (R Z5085 u14 14) u78 78) u84 84),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1552 u78 78),(R Z5754 u106 106),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2524 49),Z6769,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3195,Z7846,Z3195,Z3195⟩⟩,⟨⟨Z1001,(R (R (R Z5158 u14 14) u78 78) u106 106),Z1001,Z1001⟩,⟨Z1789,Z5996,Z1789,Z1789⟩,⟨(R u113 Z2720 113),(R Z7036 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1226 u8 8),(R (R Z5375 u84 84) u106 106),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2051 u39 39),(R Z6292 u64 64),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2873,Z7503,Z2873,Z2873⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4273 u84 84),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u83 Z1403 83),Z5572,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u45 Z2331 45),Z6560,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3038,(R Z7684 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5102 u14 14) u78 78),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1590 93),(R Z5799 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2557 113),(R (R Z6838 u28 28) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3244⟩,⟨⟨(R u93 Z1083 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1826 44),Z6048,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2759,(R Z7162 u64 64),Z2759,Z2759⟩,Z3489⟩⟩,⟨⟨⟨Z88,Z3848,Z88,Z88⟩,⟨(R u93 Z1281 93),(R Z5409 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,Z6390,Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z7522,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4580,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1473 29),(R Z5635 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2411 109),(R Z6614 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7722 u28 28) u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5121 u14 14) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1649 80),(R Z5843 u106 106),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 (R u83 Z2614 83) 113),Z6887,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,Z3300⟩,⟨⟨Z1127,(R Z5215 u106 106),Z1127,Z1127⟩,⟨Z1860,(R Z6100 u64 64),Z1860,Z1860⟩,⟨Z2780,Z7228,Z2780,Z2780⟩,Z3589⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3877,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1341,Z5464,Z1341,Z1341⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6476,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2976,(R (R Z7545 u64 64) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5067 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1496 93),(R Z5718 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2496 49),Z6682,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3104 u108 108),Z7789,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z908,(R (R Z5139 u14 14) u78 78),Z908,Z908⟩,⟨Z1734,Z5868,Z1734,Z1734⟩,⟨Z2662,Z6957,Z2662,Z2662⟩,Z3317⟩,⟨⟨Z1148,Z5262,Z1148,Z1148⟩,⟨Z1936,Z6170,Z1936,Z1936⟩,⟨Z2818,(R (R Z7271 u64 64) u104 104),Z2818,Z2818⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1203,Z5311,Z1203,Z1203⟩,⟨(R u103 Z2021 103),Z6238,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2852,(R Z7354 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4169 u14 14) u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R (R Z1382 u19 19) u28 28),Z5527,(R (R Z1382 u19 19) u28 28),(R (R Z1382 u19 19) u28 28)⟩,⟨(R u109 Z2318 109),(R (R Z6532 u28 28) u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3021,(R Z7651 u64 64),Z3021,Z3021⟩⟩,⟨⟨Z538,(R (R Z5089 u14 14) u78 78),Z538,Z538⟩,⟨(R u29 Z1556 29),(R Z5769 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2528 49),(R Z6795 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3206⟩,⟨⟨(R (R Z1010 u19 19) u28 28),(R (R Z5162 u14 14) u78 78),(R (R Z1010 u19 19) u28 28),(R (R Z1010 u19 19) u28 28)⟩,⟨Z1799,Z6008,Z1799,Z1799⟩,⟨Z2737,(R Z7067 u64 64),Z2737,Z2737⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u72 Z1235 72),(R Z5380 u84 84),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2056 u8 8),(R Z6360 u28 28),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2881,Z7508,Z2881,Z2881⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4380,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1440,Z5580,Z1440,Z1440⟩,⟨(R u45 Z2337 45),(R Z6570 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3045,(R Z7692 u28 28),Z3045,Z3045⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z5106 u14 14) u78 78),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1594 93),Z5803,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2576 49),(R Z6848 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3260⟩,⟨⟨Z1107,(R (R Z5185 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1830,Z6062,Z1830,Z1830⟩,⟨Z2768,(R Z7180 u104 104),Z2768,Z2768⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1293 93),Z5426,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,(R Z6400 u64 64),Z2209,Z2209⟩,⟨Z2952,Z7529,Z2952,Z2952⟩⟩,⟨⟨(R u72 Z382 72),Z4608,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 Z1484 93),Z5644,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6622 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3083,(R (R Z7726 u28 28) u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5125 u14 14) u78 78),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1654,(R Z5848 u106 106),Z1654,Z1654⟩,⟨Z2628,(R Z6916 u64 64),Z2628,Z2628⟩,Z3304⟩,⟨⟨Z1133,Z5225,Z1133,Z1133⟩,⟨(R Z1868 u108 108),Z6116,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2784,(R (R Z7240 u28 28) u104 104),Z2784,Z2784⟩,Z3614⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3882,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1345,(R Z5474 u106 106),Z1345,Z1345⟩,⟨(R u44 Z2254 44),Z6488,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2987,(R Z7556 u64 64),Z2987,Z2987⟩⟩,⟨⟨Z455,(R (R Z5071 u14 14) u78 78),Z455,Z455⟩,⟨(R u29 Z1501 29),(R Z5732 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),Z6694,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7807 u64 64) u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5144 u14 14) u78 78),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1750,Z5954,Z1750,Z1750⟩,⟨Z2671,(R Z6982 u28 28),Z2671,Z2671⟩,Z3325⟩,⟨⟨(R Z1170 u19 19),(R Z5270 u106 106),(R Z1170 u19 19),(R Z1170 u19 19)⟩,⟨Z1943,(R Z6190 u28 28),Z1943,Z1943⟩,⟨(R u103 Z2823 103),Z7308,(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1210,(R Z5321 u84 84),Z1210,Z1210⟩,⟨(R (R u103 Z2026 103) u104 104),Z6254,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2862 u64 64),(R Z7371 u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z292,(R (R Z4183 u14 14) u78 78),Z292,Z292⟩,⟨(R u83 Z1388 83),Z5536,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u109 Z2322 109),(R Z6540 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3029,(R Z7663 u104 104),Z3029,Z3029⟩⟩,⟨⟨Z555,(R (R Z5093 u14 14) u78 78),Z555,Z555⟩,⟨(R u29 Z1566 29),Z5774,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2549 113),Z6820,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3211⟩,⟨⟨Z1042,(R (R (R Z5173 u14 14) u78 78) u106 106),Z1042,Z1042⟩,⟨Z1818,Z6016,Z1818,Z1818⟩,⟨Z2747,Z7086,Z2747,Z2747⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1242,(R Z5388 u84 84),Z1242,Z1242⟩,⟨(R u109 Z2122 109),Z6368,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2889 u104 104),(R Z7512 u28 28),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u72 Z334 72),Z4531,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5593,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6584,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3049,(R (R Z7706 u28 28) u104 104),Z3049,Z3049⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5111 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5810,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2587 49),(R Z6857 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3292⟩,⟨⟨Z1116,(R (R Z5189 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1834,(R Z6072 u104 104),Z1834,Z1834⟩,⟨Z2772,Z7205,Z2772,Z2772⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1316,Z5438,Z1316,Z1316⟩,⟨(R Z2236 u108 108),Z6456,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2962,Z7536,Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R (R Z5057 u14 14) u78 78) u84 84),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1488 93),Z5675,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 Z2440 44),(R (R Z6628 u64 64) u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3091,Z7735,Z3091,Z3091⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5131 u14 14) u78 78) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5852 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,Z6947,Z2647,Z2647⟩,Z3308⟩,⟨⟨Z1138,Z5231,Z1138,Z1138⟩,⟨(R u45 Z1879 45),Z6136,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2789,(R Z7245 u28 28),Z2789,Z2789⟩,Z3618⟩⟩,⟨⟨⟨Z194,Z3886,Z194,Z194⟩,⟨Z1350,Z5480,Z1350,Z1350⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z6496 u28 28),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R Z2996 u106 106),Z7564,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R (R Z5075 u14 14) u78 78) u84 84),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1507 29),Z5738,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),(R Z6712 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7814 u64 64) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z5148 u14 14) u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1760 u106 106),Z5974,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2678 u84 84),(R (R Z6991 u28 28) u64 64),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3333⟩,⟨⟨(R u83 Z1179 83),Z5281,(R u83 Z1179 83),(R u83 Z1179 83)⟩,⟨Z1967,Z6196,Z1967,Z1967⟩,⟨(R u103 Z2830 103),Z7314,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3774,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1219,(R Z5335 u84 84),Z1219,Z1219⟩,⟨Z2041,(R Z6262 u104 104),Z2041,Z2041⟩,⟨Z2867,(R Z7391 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z317,Z4200,Z317,Z317⟩,⟨(R u83 Z1395 83),Z5549,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u109 Z2326 109),Z6552,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3033,(R Z7677 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5098 u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1580 93),Z5786,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2553 113),(R (R Z6831 u28 28) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5177 u14 14) u78 78) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,(R Z6026 u64 64),Z1822,Z1822⟩,⟨Z2752,(R Z7117 u64 64),Z2752,Z2752⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1254,(R (R Z5402 u84 84) u106 106),Z1254,Z1254⟩,⟨(R u44 Z2151 44),Z6380,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u49 Z2895 49),(R Z7517 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4564 u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5616,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 Z2395 45),(R Z6606 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3054,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3054,Z3054⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5116 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5816,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2604 113),(R Z6873 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3296⟩,⟨⟨Z1121,(R Z5194 u84 84),Z1121,Z1121⟩,⟨(R u44 Z1838 44),Z6084,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2776,Z7212,Z2776,Z2776⟩,Z3566⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3873,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R Z1330 u28 28),Z5455,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2240 u108 108),(R Z6464 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2969,(R Z7541 u104 104),Z2969,Z2969⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R (R Z5062 u14 14) u78 78),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u93 Z1492 93),Z5708,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6670 u64 64),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3100,Z7761,Z3100,Z3100⟩⟩,⟨⟨Z896,(R (R Z5135 u14 14) u78 78),Z896,Z896⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5862,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,(R Z6951 u104 104),Z2652,Z2652⟩,Z3313⟩,⟨⟨Z1144,Z5247,Z1144,Z1144⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6152,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2796,Z7252,Z2796,Z2796⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4147 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,(R Z5493 u106 106),Z1355,Z1355⟩,⟨(R u45 Z2301 45),(R (R Z6504 u28 28) u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3005,(R (R Z7635 u28 28) u104 104),Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R (R Z5081 u14 14) u78 78) u84 84) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1530 93),Z5744,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2516 113),(R Z6756 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3180 u64 64),(R Z7836 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u84 84),(R (R Z5153 u14 14) u78 78),(R (R u83 (R Z984 u81 81) 83) u84 84),(R (R u83 (R Z984 u81 81) 83) u84 84)⟩,⟨Z1765,(R Z5988 u28 28),Z1765,Z1765⟩,⟨Z2705,(R (R Z7015 u64 64) u104 104),Z2705,Z2705⟩,Z3351⟩,⟨⟨(R u83 Z1186 83),(R Z5297 u106 106),(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R Z1972 u104 104),(R Z6204 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2835,Z7338,Z2835,Z2835⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1198,Z5306,Z1198,Z1198⟩,⟨(R u103 Z2015 103),Z6226,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2846,(R Z7348 u28 28),Z2846,Z2846⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R (R Z4163 u14 14) u78 78) u106 106),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1360,Z5502,Z1360,Z1360⟩,⟨(R u109 Z2315 109),(R Z6520 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3017,(R (R Z7642 u28 28) u64 64),Z3017,Z3017⟩⟩,⟨⟨(R u12 Z520 12),(R (R (R Z5086 u14 14) u78 78) u84 84),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1553,Z5757,Z1553,Z1553⟩,⟨(R u49 Z2525 49),(R Z6771 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3199,(R Z7847 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z1002,(R (R Z5159 u14 14) u78 78),Z1002,Z1002⟩,⟨(R u103 Z1796 103),(R Z5998 u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2731,Z7039,Z2731,Z2731⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1229,(R Z5376 u84 84),Z1229,Z1229⟩,⟨(R (R Z2052 u8 8) u39 39),Z6354,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2875,(R Z7504 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4280 u84 84),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1405,Z5577,Z1405,Z1405⟩,⟨(R u45 Z2332 45),Z6562,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3042,(R Z7686 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5103 u14 14) u78 78),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1591 93),(R Z5800 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2558 113),Z6839,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3255⟩,⟨⟨(R Z1091 u81 81),(R (R Z5182 u14 14) u78 78),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u44 Z1827 44),Z6054,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2762,Z7165,Z2762,Z2762⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3849,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1286 93),(R Z5410 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2197 44),Z6394,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2942,(R Z7523 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u103 Z346 103),(R Z4593 u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1474 29),(R Z5636 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6616 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3079,(R Z7723 u28 28),Z3079,Z3079⟩⟩,⟨⟨Z776,(R (R Z5122 u14 14) u78 78),Z776,Z776⟩,⟨Z1650,(R Z5845 u106 106),Z1650,Z1650⟩,⟨(R u113 Z2615 113),(R Z6900 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3301⟩,⟨⟨Z1128,Z5217,Z1128,Z1128⟩,⟨(R (R Z1865 u104 104) u108 108),Z6102,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2781,Z7232,Z2781,Z2781⟩,Z3591⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨Z1342,(R Z5466 u106 106),Z1342,Z1342⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6480,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2979,Z7552,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5068 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1497 93),Z5720,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2499 49),Z6684,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3105,(R Z7790 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z926,(R (R (R Z5141 u14 14) u78 78) u106 106),Z926,Z926⟩,⟨Z1735,Z5871,Z1735,Z1735⟩,⟨Z2665,(R Z6971 u28 28),Z2665,Z2665⟩,Z3318⟩,⟨⟨Z1151,Z5263,Z1151,Z1151⟩,⟨Z1937,Z6178,Z1937,Z1937⟩,⟨(R u103 Z2819 103),(R Z7282 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1205,(R Z5317 u84 84),Z1205,Z1205⟩,⟨(R u103 Z2022 103),Z6240,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2853,Z7356,Z2853,Z2853⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4171 u14 14) u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1383 u28 28),Z5529,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2319 109),Z6534,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3023,Z7654,Z3023,Z3023⟩⟩,⟨⟨Z550,(R (R Z5090 u14 14) u78 78),Z550,Z550⟩,⟨(R u29 Z1557 29),(R Z5770 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2530 49),(R Z6798 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3207⟩,⟨⟨(R (R Z1011 u19 19) u28 28),(R (R Z5163 u14 14) u78 78),(R (R Z1011 u19 19) u28 28),(R (R Z1011 u19 19) u28 28)⟩,⟨(R u103 Z1808 103),Z6010,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2738,Z7083,Z2738,Z2738⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1236,(R Z5381 u84 84),Z1236,Z1236⟩,⟨Z2083,Z6362,Z2083,Z2083⟩,⟨Z2884,Z7509,Z2884,Z2884⟩⟩,⟨⟨(R u72 Z331 72),Z4448,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1443,Z5584,Z1443,Z1443⟩,⟨(R u109 Z2357 109),(R Z6572 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3046,(R Z7694 u28 28),Z3046,Z3046⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5108 u14 14) u78 78) u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1595 93),Z5807,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2577 49),Z6850,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3261⟩,⟨⟨Z1108,(R (R Z5186 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1831,Z6064,Z1831,Z1831⟩,⟨Z2769,(R Z7187 u64 64),Z2769,Z2769⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3855,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1299 93),Z5428,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2230,(R Z6450 u28 28),Z2230,Z2230⟩,⟨Z2953,(R Z7531 u104 104),Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4652 u106 106),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1485 93),Z5646,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6624 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3085,(R (R Z7729 u28 28) u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z5126 u14 14) u78 78),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5849 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2641,Z6918,Z2641,Z2641⟩,Z3305⟩,⟨⟨Z1134,Z5226,Z1134,Z1134⟩,⟨(R (R Z1869 u104 104) u108 108),Z6122,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2785,(R Z7242 u28 28),Z2785,Z2785⟩,Z3615⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3883,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1347,Z5476,Z1347,Z1347⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z6490 u64 64),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z2990,Z7559,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z5072 u14 14) u78 78),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1502 29),(R Z5733 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),(R Z6700 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7808 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5145 u14 14) u78 78),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1751,Z5956,Z1751,Z1751⟩,⟨Z2675,(R (R Z6984 u28 28) u104 104),Z2675,Z2675⟩,Z3326⟩,⟨⟨(R Z1171 u19 19),Z5274,(R Z1171 u19 19),(R Z1171 u19 19)⟩,⟨Z1945,(R Z6191 u28 28),Z1945,Z1945⟩,⟨(R u103 Z2827 103),Z7310,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3767,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1212,(R Z5322 u84 84),Z1212,Z1212⟩,⟨(R (R u103 Z2027 103) u104 104),Z6256,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2864 u64 64),(R (R Z7376 u64 64) u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4184 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u83 Z1391 83),Z5537,(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨(R u109 Z2323 109),Z6546,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3030,(R (R Z7666 u64 64) u104 104),Z3030,Z3030⟩⟩,⟨⟨Z556,(R (R (R Z5095 u14 14) u78 78) u106 106),Z556,Z556⟩,⟨(R u29 Z1567 29),Z5776,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2550 113),Z6823,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3228⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5174 u14 14) u78 78) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,Z6020,Z1819,Z1819⟩,⟨Z2748,(R Z7087 u104 104),Z2748,Z2748⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u72 Z1243 72),(R (R Z5397 u84 84) u106 106),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 Z2128 109),(R Z6370 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2890 u104 104),(R Z7513 u28 28),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4551,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R Z1462 u76 76),Z5603,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2385 45),Z6588,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3050,(R (R Z7707 u28 28) u104 104),Z3050,Z3050⟩⟩,⟨⟨Z724,(R (R Z5112 u14 14) u78 78),Z724,Z724⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5811,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2589 49),(R Z6858 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3293⟩,⟨⟨Z1117,(R (R Z5190 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u44 Z1835 44),Z6078,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2773,Z7206,Z2773,Z2773⟩,Z3546⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3861,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1327,Z5441,Z1327,Z1327⟩,⟨(R Z2237 u108 108),Z6458,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2963,Z7537,Z2963,Z2963⟩⟩,⟨⟨(R u72 Z391 72),(R (R Z5058 u14 14) u78 78),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u93 Z1489 93),Z5693,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6656,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3093,(R Z7742 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z883,(R (R Z5132 u14 14) u78 78),Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5853,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2649,(R Z6948 u28 28),Z2649,Z2649⟩,Z3309⟩,⟨⟨Z1140,Z5233,Z1140,Z1140⟩,⟨(R Z1894 u39 39),(R Z6138 u104 104),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2791,(R (R Z7247 u28 28) u64 64),Z2791,Z2791⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4123 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1352,(R Z5489 u106 106),Z1352,Z1352⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z6498 u28 28),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R Z2997 u106 106),(R Z7566 u64 64),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z5077 u14 14) u78 78) u84 84),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1509 29),Z5740,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),Z6752,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3158,(R (R Z7816 u64 64) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u83 Z979 83),(R (R (R Z5150 u14 14) u78 78) u106 106),(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1761,Z5982,Z1761,Z1761⟩,⟨(R Z2679 u84 84),(R Z7000 u64 64),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3335⟩,⟨⟨(R u83 Z1180 83),Z5283,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1968,Z6198,Z1968,Z1968⟩,⟨Z2831,Z7316,Z2831,Z2831⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3793,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1222 u8 8),(R Z5342 u84 84),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2042,(R Z6264 u104 104),Z2042,Z2042⟩,⟨Z2868,(R Z7396 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R Z321 u8 8),Z4216,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1396,Z5554,Z1396,Z1396⟩,⟨(R u109 Z2328 109),Z6554,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3034,Z7678,Z3034,Z3034⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z5099 u14 14) u78 78),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1581 93),Z5787,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),(R Z6833 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u93 Z1076 93),(R (R Z5178 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1823 44),(R Z6028 u64 64),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2754,(R (R Z7127 u28 28) u64 64),Z2754,Z2754⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1255 29),(R Z5403 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2152 44),Z6382,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2921 113),(R Z7518 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4565,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1468 29),Z5621,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2398 45),(R Z6608 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u44 Z3055 44),(R Z7718 u28 28),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5117 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u80 Z1644 80),(R Z5840 u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 (R u83 Z2605 83) 113),Z6876,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,Z3297⟩,⟨⟨Z1122,(R (R Z5201 u84 84) u106 106),Z1122,Z1122⟩,⟨Z1847,Z6092,Z1847,Z1847⟩,⟨Z2777,Z7213,Z2777,Z2777⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1333 u28 28),(R Z5457 u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2241,Z6470,Z2241,Z2241⟩,⟨Z2970,(R Z7542 u104 104),Z2970,Z2970⟩⟩,⟨⟨Z406,(R (R Z5063 u14 14) u78 78),Z406,Z406⟩,⟨(R u93 Z1493 93),(R Z5710 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),(R Z6672 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3101 u108 108),(R Z7762 u64 64),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z897,(R (R Z5136 u14 14) u78 78),Z897,Z897⟩,⟨Z1712,Z5863,Z1712,Z1712⟩,⟨Z2653,Z6953,Z2653,Z2653⟩,Z3314⟩,⟨⟨Z1145,Z5252,Z1145,Z1145⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6160,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2810 u39 39),(R Z7256 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3635⟩⟩,⟨⟨⟨Z244,(R (R Z4149 u14 14) u78 78),Z244,Z244⟩,⟨Z1356,Z5494,Z1356,Z1356⟩,⟨(R u45 Z2305 45),(R Z6510 u28 28),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3006,(R Z7637 u28 28),Z3006,Z3006⟩⟩,⟨⟨Z512,(R (R (R Z5082 u14 14) u78 78) u84 84),Z512,Z512⟩,⟨(R u93 Z1531 93),Z5746,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6763 u64 64),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨(R Z3181 u64 64),(R Z7839 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u83 (R Z985 u81 81) 83) u84 84),(R (R Z5154 u14 14) u78 78),(R (R u83 (R Z985 u81 81) 83) u84 84),(R (R u83 (R Z985 u81 81) 83) u84 84)⟩,⟨(R Z1786 u39 39),Z5990,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2708 113),(R Z7026 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3352⟩,⟨⟨(R u83 Z1187 83),Z5298,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R Z1973 u104 104),Z6210,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2840,(R Z7342 u64 64),Z2840,Z2840⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27481 ok27481)
