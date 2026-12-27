import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s41954 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326217) (lf 8707601874500905631764) (lf 90117)) (node (lf 100617059377319) (lf 6420178592157042720796) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362575929) (lf 8265060173910305767468) (lf 4362575929) (lf 4362575929)) (node (lf 14967038111) (lf 131956428636256) (lf 14967038111) (lf 14967038111))) (node (node (lf 1006739467) (lf 3293511) (lf 127554355527716) (lf 1006739467)) (node (lf 130303739076749) (lf 8265042150715703230492) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 9298167915131978907694) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 891797948437413910) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5704491029) (lf 3359103) (lf 9076689898154307928120) (lf 5704491029)) (node (lf 6936804533563976614036) (lf 8264952079822667284510) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308436063486623764) (lf 9371846809433940754486) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 69826438324271) (lf 1130531063107223622) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10537312397) (lf 1144013269854871604) (lf 10537312397) (lf 10537312397)) (node (lf 1007679) (lf 7822230227550390878248) (lf 1007679) (lf 1007679)) (node (lf 123709622493385) (lf 963880277192065096) (lf 123709622493385) (lf 123709622493385)) (node (lf 13798700558169410289718) (lf 1062924286098538504) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 8781541973183208931348) (lf 1409359877)) (node (lf 22542605918217) (lf 756690504540028956) (lf 22542605918217) (lf 22542605918217)) (node (lf 15369609349) (lf 9371954890327439704108) (lf 15369609349) (lf 15369609349)) (node (lf 1892581) (lf 1130512367248523272) (lf 1892581) (lf 1892581))) (node (node (lf 11610988683) (lf 3375445) (lf 108862791794726) (lf 11610988683)) (node (lf 131403384971407) (lf 8265096193911231774748) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906480269) (lf 8855301945472603127860) (lf 15906480269) (lf 15906480269)) (node (lf 1080992019110461640) (lf 1130512369127571492) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1237015) (lf 10940022812) (lf 1071965570347958342) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 7896071241543333707806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443416725) (lf 117659958689846) (lf 16443416725) (lf 16443416725)) (node (lf 1974385) (lf 8707493781512778776584) (lf 1974385) (lf 1974385))) (node (node (lf 14966579351) (lf 1144019866924638272) (lf 14966579351) (lf 14966579351)) (node (lf 2056363) (lf 9371846801737359360040) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 13690847308) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 108861046964236) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1006706695) (lf 3457325) (lf 10066984982) (lf 1006706695)) (node (lf 128105521160357) (lf 783712102304301084) (lf 128105521160357) (lf 128105521160357)) (node (lf 118210990497927) (lf 7896026214343152943150) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564517) (lf 972862741059141644) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789794827) (lf 3375457) (lf 129754720993336) (lf 43432789794827)) (node (lf 12282405043) (lf 9372026939125384740892) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 1080962874132250676) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727060930637) (lf 16845946950) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 963870386419851410) (lf 900812295390167080) (lf 8781695132953935151192) (lf 963870386419851410)) (node (lf 7010591510958326464662) (lf 963857187447881758) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 8855355995265201438784) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175169768) (lf 8559964864919107715080) (lf 16175169768) (lf 16175169768))) (node (node (lf 417827) (lf 116553870327875) (lf 417827) (lf 417827)) (node (lf 12953559197) (lf 9298167911833444024360) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 14227767374) (lf 6241820749) (lf 6241820749)) (node (lf 8523800687) (lf 8560027918612425900046) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 13355835527) (lf 3211577) (lf 1044917583902015510) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 7084369465202851627036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 112161863598126) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986864231) (lf 16845537300) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171597) (lf 3482023) (lf 16509747280) (lf 1171597)) (node (lf 93091568025198314593337364) (lf 7822194193255813709854) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839151123) (lf 138550545711156) (lf 5839151123) (lf 5839151123)) (node (lf 139104396091565) (lf 891813891691561016) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1261056277933637652) (lf 900815587818102830) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4362543145) (lf 123155906297886) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002144061472918) (lf 8265105220901695832128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664461525) (lf 129751499767816) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 125906229469349) (lf 14362632278) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341879) (lf 8264952087519248678956) (lf 8523341879) (lf 8523341879)) (node (lf 9298167940976408625308) (lf 9298122900026426048596) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8389533761) (lf 8560181040999756775438) (lf 8389533761) (lf 8389533761))))) (node (node (node (node (lf 1138821) (lf 3244303) (lf 118757188632596) (lf 1138821)) (node (lf 127005875314855) (lf 7379409283991684235292) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115624304824) (lf 11543363628) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510338137) (lf 139653010145376) (lf 6510338137) (lf 6510338137))) (node (node (lf 11476787339) (lf 3440973) (lf 135250937036836) (lf 11476787339)) (node (lf 1062952877763674252) (lf 7822338307344378200092) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388921869) (lf 138550143057966) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282160193960349040680) (lf 972862741730230294) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 117108525670547) (lf 98966985793588) (lf 1071957873766563896) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 7379517371482252951582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771155) (lf 9298077847537477845046) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192090799) (lf 1107994370387132486) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14832345229) (lf 12215148598) (lf 14832345229) (lf 14832345229)) (node (lf 1548467) (lf 7896026211044618059816) (lf 1548467) (lf 1548467)) (node (lf 123159866671304) (lf 116561655005256) (lf 123159866671304) (lf 123159866671304)) (node (lf 135805995245751) (lf 8707908112678497615880) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 8781623037976501747732) (lf 2483200005)) (node (lf 57727112241161) (lf 92369446043676) (lf 57727112241161) (lf 57727112241161)) (node (lf 125358554284164) (lf 139649520484396) (lf 125358554284164) (lf 125358554284164)) (node (lf 1925351) (lf 1130533257969762312) (lf 1925351) (lf 1925351))) (node (node (lf 10537246853) (lf 3359063) (lf 130853024677926) (lf 10537246853)) (node (lf 131404458745999) (lf 9371900838335818137628) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028331806791) (lf 7822320306140008218676) (lf 61028331806791) (lf 61028331806791)) (node (lf 1080992018976014504) (lf 1130504672680280102) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5838725143) (lf 783715955963707422) (lf 8707836089169320017990) (lf 5838725143)) (node (lf 105015777091751) (lf 9298023791147809767454) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 123157516910646) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913489) (lf 6789068426640514777096) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15100797085) (lf 1080973869248479299) (lf 15100797085) (lf 15100797085)) (node (lf 4362575925) (lf 9298077839840896450600) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 116561923440716) (lf 1826971) (lf 1826971)) (node (lf 2056427) (lf 134149814779916) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1543626759) (lf 3522863) (lf 135249997512726) (lf 1543626759)) (node (lf 1044936279962468516) (lf 95667980976156) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 126457260597382) (lf 864786791201767470) (lf 126457260597382) (lf 126457260597382)) (node (lf 15638241445) (lf 1130538755796418572) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863667727) (lf 3490145) (lf 13288210502) (lf 43433863667727)) (node (lf 16308953267) (lf 6420223629252828135454) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418185) (lf 116560312827956) (lf 62127843418185) (lf 62127843418185)) (node (lf 59930162339885) (lf 14496522328) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1543675913) (lf 900814494413422636) (lf 1543675913) (lf 1543675913)) (node (lf 9076653869361651826838) (lf 1144001175227056158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 954868679756595264) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662547) (lf 6789140484234552836104) (lf 16443662547) (lf 16443662547))) (node (node (lf 1466531) (lf 1335374) (lf 1466531) (lf 1466531)) (node (lf 16980091061) (lf 139649252048936) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1080981565829988430) (lf 6241755165) (lf 6241755165)) (node (lf 1148555360443678942) (lf 9076536752677232869390) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 8707836062781040951318) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 100066027552796) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512009) (lf 11677581358) (lf 13490512009) (lf 13490512009)) (node (lf 7986798631) (lf 891797948303196180) (lf 7986798631) (lf 7986798631))) (node (node (lf 1204243) (lf 3211639) (lf 134154915053656) (lf 1204243)) (node (lf 134702591025331) (lf 94568603549726) (lf 134702591025331) (lf 134702591025331)) (node (lf 14295916691) (lf 864791189248278582) (lf 14295916691) (lf 14295916691)) (node (lf 130307497500845) (lf 972878684984377400) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 237595) (lf 11677491246) (lf 237595) (lf 237595)) (node (lf 106115288719529) (lf 9372026940224896368670) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973401685) (lf 9371909865326282195008) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513980628) (lf 7969822176946659196936) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 125905692565637) (lf 15033720928) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575607) (lf 7084369473998944649260) (lf 12953575607) (lf 12953575607)) (node (lf 8523620447) (lf 131955623329876) (lf 8523620447) (lf 8523620447)) (node (lf 3219847) (lf 8560262105793049591822) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 7969822183543728963604) (lf 1204359)) (node (lf 127005338427527) (lf 7895918118056491204636) (lf 127005338427527) (lf 127005338427527)) (node (lf 14295867593) (lf 9371900847131911159852) (lf 14295867593) (lf 14295867593)) (node (lf 12986944728738600517712) (lf 9372081028500401651824) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1155085) (lf 3408207) (lf 7969885242734605287460) (lf 1155085)) (node (lf 25841409253391) (lf 9371864809538799108124) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052440094493458444) (lf 7896026217641687826484) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13282160193960214593576) (lf 1130534358420930582) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 117110136348821) (lf 864780749122306076) (lf 8707836081472738623544) (lf 117110136348821)) (node (lf 31339772698647) (lf 7896026205547059920926) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319253) (lf 12214452278) (lf 134704470319253) (lf 134704470319253)) (node (lf 140203773485231) (lf 138004279394384) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 34636696838159) (lf 954868679756505152) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564851) (lf 7896071247040891846696) (lf 1564851) (lf 1564851)) (node (lf 778323) (lf 9298167929425630068808) (lf 778323) (lf 778323)) (node (lf 135805189939383) (lf 6051171644292049518604) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1122437) (lf 3309861) (lf 91269531746326) (lf 1122437)) (node (lf 57728185999369) (lf 7895981168451274506268) (lf 57728185999369) (lf 57728185999369)) (node (lf 56630687948871) (lf 810743595673223214) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925283) (lf 738675560435449868) (lf 1925283) (lf 1925283))) (node (node (lf 13758603405) (lf 3539287) (lf 972868784883367974) (lf 13758603405)) (node (lf 1071961176664260750) (lf 9298122869240100470812) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028197523471) (lf 918833285265195060) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726091) (lf 1044926383417786406) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171532435) (lf 900806791725080606) (lf 9003056051943247773766) (lf 118208171532435)) (node (lf 135802102669479) (lf 8265042151815214858270) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 138550679928886) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584194641) (lf 8559955857719852957704) (lf 7584194641) (lf 7584194641))) (node (node (lf 1581213) (lf 1144024264971190339) (lf 1581213) (lf 1581213)) (node (lf 4094074925) (lf 1134999473396236328) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 9298167931624653324364) (lf 2056395) (lf 2056395)) (node (lf 114852565098911132447113276) (lf 6051207674188580175886) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 8560117995003019984918) (lf 4764917767)) (node (lf 1400875) (lf 7379508363183486566428) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 105564793733166) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007269) (lf 891797947900542990) (lf 2007269) (lf 2007269))) (node (node (lf 11745222795) (lf 3309923) (lf 130855172161606) (lf 11745222795)) (node (lf 29140480991253) (lf 756691604051656734) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716465226540220488) (lf 8855401024664405458996) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057873069) (lf 15838961772) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5972877321) (lf 11543085091) (lf 5972877321) (lf 5972877321)) (node (lf 31339772813353) (lf 9298113863140357341214) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804653068487) (lf 12885540928) (lf 135804653068487) (lf 135804653068487)) (node (lf 9224480056519836713138) (lf 6789149491433807593480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29140078338053) (lf 963886874261880899) (lf 29140078338053) (lf 29140078338053)) (node (lf 9298023808193998979228) (lf 8264925065921484406828) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980386013) (lf 15033172046) (lf 16980386013) (lf 16980386013)) (node (lf 9408965512754617893054) (lf 9530114062) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9740205152082650513412) (lf 3440961) (lf 91270471270436) (lf 9740205152082650513412)) (node (lf 11068532865973856059404) (lf 7896071240443822080028) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15638143177) (lf 116559910174766) (lf 15638143177) (lf 15638143177)) (node (lf 15638257863) (lf 1098963531162615828) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161191059) (lf 3449251) (lf 134155988795496) (lf 14161191059)) (node (lf 103916265447589) (lf 7895990176750040891422) (lf 103916265447589) (lf 103916265447589)) (node (lf 1089988771796639890) (lf 105565330604086) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8855504637150434525356) (lf 1130534360702631992) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269907) (lf 819754099167117364) (lf 1269907) (lf 1269907)) (node (lf 101717040857256) (lf 8855211866882985787432) (lf 101717040857256) (lf 101717040857256)) (node (lf 53332287332425) (lf 9371954901322555981888) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041811574325428) (lf 9076626821371245559816) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 8412526037914533249156) (lf 16107044931) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292335) (lf 7822284272944942678060) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 8855446079352376918102) (lf 6376054815) (lf 6376054815)) (node (lf 3482023) (lf 675621313334919188) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335443) (lf 3473693) (lf 9076626827968315326484) (lf 1335443)) (node (lf 8486322021408760414342) (lf 9297870667660967264284) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14295834757) (lf 9298122878036193493036) (lf 14295834757) (lf 14295834757)) (node (lf 843877) (lf 747682759421771784) (lf 843877) (lf 843877))) (node (node (lf 42334217805837) (lf 3178833) (lf 8560262117887677497380) (lf 42334217805837)) (node (lf 11142328850567594852366) (lf 10469621788) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758980237) (lf 864790089736650804) (lf 13758980237) (lf 13758980237)) (node (lf 132506789388489) (lf 747687708499165220) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 954862087519248530) (lf 954852741669879836) (lf 8781713129760258621496) (lf 954862087519248530)) (node (lf 65424633159703) (lf 9297978755151535980574) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368533) (lf 116560447045686) (lf 14564368533) (lf 14564368533)) (node (lf 1080995317913796782) (lf 1099009161364930670) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10551960982613777399822) (lf 12886237248) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466539) (lf 900812289685913640) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 139651399532616) (lf 1827037) (lf 1827037)) (node (lf 1112522164304265398) (lf 7969669056758351577100) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11074183301) (lf 3260711) (lf 8707610882799672016918) (lf 11074183301)) (node (lf 101716168335497) (lf 9297933718055750565916) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217785703672605851654) (lf 7084369475098456277038) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 16845471756) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552966797) (lf 3440987) (lf 108863999754296) (lf 112711552966797)) (node (lf 3691421747) (lf 9298167905236374257692) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644899552838074382) (lf 112162266251316) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15772246187) (lf 1130537658029604902) (lf 15772246187) (lf 15772246187))) (node (node (lf 118209782210711) (lf 10603749406) (lf 1062977062656868432) (lf 118209782210711)) (node (lf 135801968418967) (lf 7896125284738862252062) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215052822) (lf 109964048269376) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507124990184) (lf 6789077433839769534472) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 123158188507292) (lf 13691543628) (lf 123158188507292) (lf 123158188507292)) (node (lf 8389107757) (lf 117659019165736) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 139651667968076) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054572732) (lf 90169483231246) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11208302727) (lf 3408183) (lf 7969885235038023893014) (lf 11208302727)) (node (lf 15772000427) (lf 8855247889082935050268) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964745) (lf 109962840309806) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 675621316220600340) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911371) (lf 3260777) (lf 15570108496) (lf 96217938911371)) (node (lf 64325255864341) (lf 6641602572536254922782) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 123157382692916) (lf 1728595) (lf 1728595)) (node (lf 139104396091621) (lf 16375832692) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5973155861) (lf 1144008871808360492) (lf 5973155861) (lf 5973155861)) (node (lf 3825655849) (lf 117658348077086) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571270) (lf 8855392024062220468288) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724904574675183108148) (lf 108860778528776) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99517413531813) (lf 14227767363) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592287) (lf 7527082324569524437036) (lf 4362592287) (lf 4362592287)) (node (lf 14832803997) (lf 16912449614) (lf 14832803997) (lf 14832803997)) (node (lf 8523751521) (lf 7305739393590442262542) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 13490004101) (lf 3162439) (lf 101166076067876) (lf 13490004101)) (node (lf 130303739125925) (lf 9298023790048298139676) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874296258696) (lf 117659421818926) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040911015) (lf 10403102742) (lf 16040911015) (lf 16040911015))) (node (node (lf 1220629) (lf 3391869) (lf 891813886658396216) (lf 1220629)) (node (lf 134702591025317) (lf 9371729702649489375262) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610133) (lf 7822320307239519846454) (lf 64327403610133) (lf 64327403610133)) (node (lf 1957999) (lf 108859906195526) (lf 1957999) (lf 1957999))) (node (node (lf 10478164980977407000588) (lf 12080930868) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499763) (lf 783718699374067752) (lf 499763) (lf 499763)) (node (lf 12691792317210438565960) (lf 138551351017536) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 69826975031351) (lf 8707754990291166740488) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88859811120685952419553314) (lf 17046683715) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17114325167) (lf 105564659515436) (lf 17114325167) (lf 17114325167)) (node (lf 15101321431) (lf 9372026971011221946454) (lf 15101321431) (lf 15101321431)) (node (lf 3178761) (lf 90169885884436) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 6789149498030877360148) (lf 90119)) (node (lf 96218610196615) (lf 6641539521041959993372) (lf 96218610196615) (lf 96218610196615)) (node (lf 1441187619047702584) (lf 112161729380396) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114587295) (lf 9298240000213807661152) (lf 17114587295) (lf 17114587295))) (node (node (lf 9597722763) (lf 3342663) (lf 129753378816036) (lf 9597722763)) (node (lf 846771849111306380) (lf 109961632350236) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772246155) (lf 9371954891426951331886) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 1130512368188047382) (lf 1908841) (lf 1908841))) (node (node (lf 5704687637) (lf 3383707) (lf 972878680488017976) (lf 5704687637)) (node (lf 9002857885867424759972) (lf 8855247890182446678046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879316) (lf 7896125297933001785398) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 69826438291503) (lf 1130533262130511942) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12684861589) (lf 864791194952532022) (lf 12684861589) (lf 12684861589)) (node (lf 417835) (lf 8264952085320225423400) (lf 417835) (lf 417835)) (node (lf 123159866687700) (lf 1008916274136858696) (lf 123159866687700) (lf 123159866687700)) (node (lf 13798732086115580952630) (lf 1098953083654373384) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 2483101701) (lf 3440927) (lf 1044916484390387732) (lf 2483101701)) (node (lf 57727112241189) (lf 7822176177757792567324) (lf 57727112241189) (lf 57727112241189)) (node (lf 125358554317000) (lf 131952938975276) (lf 125358554317000) (lf 125358554317000)) (node (lf 1925349) (lf 137997836746760) (lf 1925349) (lf 1925349))) (node (node (lf 13758472331) (lf 3391829) (lf 11140726822) (lf 13758472331)) (node (lf 105015105872015) (lf 8855392004271011168284) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062970472097464460) (lf 105565196386356) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1080992019110461608) (lf 1044925283906158628) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2080563219) (lf 10469531676) (lf 1098987168514834502) (lf 2080563219)) (node (lf 101717107957927) (lf 8265006123018195828766) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 9298122883533751631926) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946281) (lf 8707502788712033533960) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8191210140077751713934) (lf 109956397858883) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056347) (lf 8265060171711282511912) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 1135019264605536332) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 9395896332) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1543577607) (lf 3359023) (lf 118757322850326) (lf 1543577607)) (node (lf 128104447385737) (lf 7822203199355556839452) (lf 128104447385737) (lf 128104447385737)) (node (lf 127007083520135) (lf 8264961095818015064110) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906709733) (lf 1044920335097200652) (lf 15906709733) (lf 15906709733))) (node (node (lf 43433863536651) (lf 3408225) (lf 130854232637496) (lf 43433863536651)) (node (lf 12148170899) (lf 138548935098396) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434569) (lf 12080234548) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930605) (lf 1269840) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 963870385950048390) (lf 11275624488) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 1008893184392675358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881991) (lf 112163071557696) (lf 122610110881991) (lf 122610110881991)) (node (lf 1990771) (lf 8707538817509052563464) (lf 1990771) (lf 1990771))) (node (node (lf 1351843) (lf 117653516173379) (lf 1351843) (lf 1351843)) (node (lf 16980123837) (lf 9371954888128416448552) (lf 16980123837) (lf 16980123837)) (node (lf 8389369941) (lf 1135023662652096590) (lf 8389369941) (lf 8389369941)) (node (lf 115457101795695841518534718) (lf 8707601871202370748430) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 1062931982679932950) (lf 11208417415)) (node (lf 1417261) (lf 7379517370382741323804) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 963865983540903982) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927751) (lf 828747553519894548) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171593) (lf 3195253) (lf 127557845188696) (lf 1171593)) (node (lf 93091568025198314593222676) (lf 7895981169550786134046) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102158438002440724053245970) (lf 139650057355316) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507057627309) (lf 1130512370469748792) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1261056277933637640) (lf 954858784151855150) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 11511056563710617616424) (lf 9371954882630858309662) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9076798001593970114710) (lf 8855401031261475225664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 130851011411976) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125905424130181) (lf 14362001475) (lf 125905424130181) (lf 125905424130181)) (node (lf 4228243487) (lf 8855247897879028072492) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 9371909876321398472788) (lf 1826911) (lf 1826911)) (node (lf 8389402689) (lf 972855590743834638) (lf 8389402689) (lf 8389402689))))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 129752305074196) (lf 1204357)) (node (lf 127004935774343) (lf 7526983236581629083676) (lf 127004935774343) (lf 127004935774343)) (node (lf 581699) (lf 8855392013067104190508) (lf 581699) (lf 581699)) (node (lf 6510338129) (lf 9372081019704308629600) (lf 6510338129) (lf 6510338129))) (node (node (lf 13624270987) (lf 3457357) (lf 8560118002699601379364) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 8265060165114212745244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132727140365) (lf 139649654702126) (lf 51132727140365) (lf 51132727140365)) (node (lf 108807456308923179341512744) (lf 972859991139221526) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 117110136283283) (lf 109962102112323) (lf 1098979471933440056) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 7527091324072197799966) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530389) (lf 963870381587415094) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203907735783) (lf 1130538759688732742) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14832607389) (lf 12214362166) (lf 14832607389) (lf 14832607389)) (node (lf 1548459) (lf 8264961092519480180776) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 117661166649416) (lf 761939) (lf 761939)) (node (lf 140204310323415) (lf 9003056017858387312648) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 9002983966861419020308) (lf 9463472261)) (node (lf 31338833158153) (lf 9371702679952213475356) (lf 31338833158153) (lf 31338833158153)) (node (lf 125358554316932) (lf 6715425586424339398702) (lf 125358554316932) (lf 125358554316932)) (node (lf 1990887) (lf 698139315498287116) (lf 1990887) (lf 1990887))) (node (node (lf 11610988677) (lf 3408215) (lf 135251071254566) (lf 11610988677)) (node (lf 855780147877691534) (lf 8265105201110486532124) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523106831) (lf 8265042163909842763828) (lf 44535523106831) (lf 44535523106831)) (node (lf 1925227) (lf 891803996086911014) (lf 1925227) (lf 1925227))) (node (node (lf 5838921751) (lf 783713201077731358) (lf 8781623065464292442182) (lf 5838921751)) (node (lf 105015777091735) (lf 9371810767442782191646) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426915254295) (lf 9371954895824997842998) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584211025) (lf 7305577260705321746440) (lf 7584211025) (lf 7584211025))) (node (node (lf 1581215) (lf 13423108168) (lf 1581215) (lf 1581215)) (node (lf 4362575917) (lf 1008898681950814248) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 117661435084876) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 7969822179145682452492) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617368583) (lf 3195187) (lf 7305739397988488773654) (lf 2617368583)) (node (lf 1044928033423917192) (lf 9297942725255005323292) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1035945575462789254) (lf 7822284274044454305838) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16443613413) (lf 747682759824424974) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961593097067773902854) (lf 3514795) (lf 118760544075846) (lf 9961593097067773902854)) (node (lf 16308920467) (lf 7084306415907579953182) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192781) (lf 9298113875234985246772) (lf 62128917192781) (lf 62128917192781)) (node (lf 68726792233005) (lf 16846094424) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3825393685) (lf 918828892922937388) (lf 3825393685) (lf 3825393685)) (node (lf 9076653868811560468630) (lf 8265096195010743402526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 963875879145553984) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662515) (lf 8560027915313891016712) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351717) (lf 639043) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 6641611587432091074604) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 14362001486) (lf 8389369885) (lf 8389369885)) (node (lf 1148555360443678910) (lf 91268994875406) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1122313) (lf 3350935) (lf 8781623039076013375510) (lf 1122313)) (node (lf 11068316684945203691532) (lf 7379562406379015110684) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668906183) (lf 1135002771931119662) (lf 128107668906183) (lf 128107668906183)) (node (lf 6912794663) (lf 1130512368053829652) (lf 6912794663) (lf 6912794663))) (node (node (lf 1543675923) (lf 3252619) (lf 135254426697816) (lf 1543675923)) (node (lf 99517816152213) (lf 9297933719155262193694) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 7896071254737473241142) (lf 16309215443) (lf 16309215443)) (node (lf 139104127393965) (lf 1044936279022436408) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 253979) (lf 1135002771931029550) (lf 253979) (lf 253979)) (node (lf 106115288703145) (lf 138549069316126) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287348809) (lf 8855446067257749012544) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135041812513980596) (lf 8560117987306438590472) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6641602578041397330052) (lf 15033172035) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575599) (lf 8264961094718503436332) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 9372026969911710318676) (lf 6510338079) (lf 6510338079)) (node (lf 3293443) (lf 8781623034677966864398) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3375389) (lf 8560117993903508357140) (lf 1335431)) (node (lf 6715398561535624495238) (lf 8264852999531353325596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15369609417) (lf 8265105209906579554348) (lf 15369609417) (lf 15369609417)) (node (lf 15101321433) (lf 139654889193596) (lf 15101321433) (lf 15101321433))) (node (node (lf 24740957888523) (lf 3440975) (lf 8560181053094384680996) (lf 24740957888523)) (node (lf 61026049777679) (lf 963856087936253980) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 8264961099116549947444) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404873) (lf 1130537656955863062) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117110136283269) (lf 864776894858919964) (lf 9076770962947600744504) (lf 117110136283269)) (node (lf 65424767508519) (lf 8264961087021922041886) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007239381) (lf 1135007169977630774) (lf 134705007239381) (lf 134705007239381)) (node (lf 140203773452463) (lf 138005219033168) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10551816850382935736334) (lf 963875879145463872) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564843) (lf 8265006128515753967656) (lf 1564843) (lf 1564843)) (node (lf 1007711) (lf 9371954905720602493000) (lf 1007711) (lf 1007711)) (node (lf 1144050111280365782) (lf 78074720927756) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 6789149499130388987926) (lf 10000375941)) (node (lf 101716168335525) (lf 8264916049926136627228) (lf 101716168335525) (lf 101716168335525)) (node (lf 47834057990151) (lf 8264952088618760306734) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990819) (lf 747682759690207244) (lf 1990819) (lf 1990819))) (node (node (lf 13758734477) (lf 3277145) (lf 1062940778772955174) (lf 13758734477)) (node (lf 1071961176664227982) (lf 9371909845535072895004) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644900102929465414) (lf 7822338320538517733428) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 1130533259983028262) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782145171) (lf 86866653634590) (lf 1044953867785797712) (lf 118209782145171)) (node (lf 135802102669463) (lf 109961766567966) (lf 135802102669463) (lf 135802102669463)) (node (lf 103366625961301253300994070) (lf 139650191573046) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584161873) (lf 8707529810309797806088) (lf 7584161873) (lf 7584161873))) (node (node (lf 1843357) (lf 954875282128011340) (lf 1843357) (lf 1843357)) (node (lf 4094074909) (lf 116559507521576) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 9371954907919625748556) (lf 1663131) (lf 1663131)) (node (lf 139104664527037) (lf 82472901722126) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4765048839) (lf 3473717) (lf 8707691947592964833302) (lf 4765048839)) (node (lf 3154485291) (lf 810733700068573212) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 9371810776238875213870) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 1130512367651176462) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671480967) (lf 3178857) (lf 134153707094086) (lf 10671480967)) (node (lf 64324987412517) (lf 7895963155152276619294) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396716473473078771788) (lf 117659824472116) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 139104127639757) (lf 16846258284) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5973155863) (lf 11544059948) (lf 5973155863) (lf 5973155863)) (node (lf 3825655861) (lf 9371900839435329765406) (lf 3825655861) (lf 3825655861)) (node (lf 122609976533143) (lf 1144019866924728384) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 8560036922513145774088) (lf 2007157) (lf 2007157))) (node (node (lf 88255274378863047984037892) (lf 1080980469741125716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 8855220876281263800364) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1144037459110920270) (lf 15101304989) (lf 15101304989)) (node (lf 8523849841) (lf 118756785979406) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 11342520455) (lf 3506497) (lf 6789149506826970382372) (lf 11342520455)) (node (lf 90673421238057828838834188) (lf 8265006121918684200988) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270217) (lf 9371900848231422787630) (lf 14564270217) (lf 14564270217)) (node (lf 15638257831) (lf 1130537656821645332) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 3187075) (lf 134156257230956) (lf 12013723795)) (node (lf 103916265447573) (lf 8264925058224903012382) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 9298023804341949300790) (lf 1744981) (lf 1744981)) (node (lf 9298240007368015970476) (lf 1098979474550980664) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1269899) (lf 864790095440904244) (lf 1269899) (lf 1269899)) (node (lf 105565532897448) (lf 94569274638376) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510288981) (lf 131954281152576) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 891787498379329544) (lf 2023543) (lf 2023543))) (node (node (lf 8412526040113556504708) (lf 16912769148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 7896071249239915102252) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 123159664394326) (lf 8523604047) (lf 8523604047)) (node (lf 3514795) (lf 7969669061156398088212) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 729663413244969092) (lf 3490077) (lf 891794095449096212) (lf 729663413244969092)) (node (lf 8486322024707295297670) (lf 6420223628153316507676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369576581) (lf 8855446056262632734764) (lf 15369576581) (lf 15369576581)) (node (lf 942181) (lf 10402988040) (lf 942181) (lf 942181))) (node (node (lf 9887797112474035109892) (lf 3244369) (lf 8707908128071660404772) (lf 9887797112474035109892)) (node (lf 91277957943849737030778894) (lf 1134992876326469660) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886871693) (lf 7822284277342989189172) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789388457) (lf 11007123492) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 954862087049461892) (lf 954848888547205148) (lf 972886377069412422) (lf 954862087049461892)) (node (lf 93694038668630720082395158) (lf 7527136360068471586846) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771093) (lf 9298113876334496874550) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144046262788374702) (lf 1108016360619688046) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 86441664369572064459407374) (lf 12885450816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466523) (lf 7896107275837910876200) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 963882476215320652) (lf 1810643) (lf 1810643)) (node (lf 1144050110474928310) (lf 90169349013516) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1220741) (lf 3309863) (lf 9002758787979561713686) (lf 1220741)) (node (lf 128105521160359) (lf 6641611578635998052380) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217821732469624815622) (lf 7379517380278345973806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 828747552983023628) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046286980775231620) (lf 3473755) (lf 12348686392) (lf 7527046286980775231620)) (node (lf 3557187603) (lf 9371954881531346681884) (lf 3557187603) (lf 3557187603)) (node (lf 44535523156041) (lf 9298077846437966217268) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224444023324234301610) (lf 12349300792) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118209782145159) (lf 1134993975838007326) (lf 1071984262045827152) (lf 118209782145159)) (node (lf 105015642742935) (lf 8265060166213724373022) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038389123694614) (lf 918839882334961728) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507124990184) (lf 7305586267904576503816) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1335331) (lf 13690830915) (lf 1335331) (lf 1335331)) (node (lf 8389107741) (lf 9298122875837170237480) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 963886874261880910) (lf 6510321741) (lf 6510321741)) (node (lf 1139548160517701820) (lf 6789140487533087719438) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 8560181045397803286550) (lf 13355786375)) (node (lf 11745452171) (lf 98966515908636) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 9371846805035894243374) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 1130485979774369812) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938911367) (lf 3309929) (lf 15838576720) (lf 96217938911367)) (node (lf 64324987297813) (lf 7084324430306089467934) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 9298167918430513791028) (lf 5839167571) (lf 5839167571)) (node (lf 132507057823949) (lf 16846323828) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5973155849) (lf 810743601377476654) (lf 5973155849) (lf 5973155849)) (node (lf 35737953542185) (lf 9298122870339612098590) (lf 35737953542185) (lf 35737953542185)) (node (lf 8191327264458147414166) (lf 116561118134336) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664576213) (lf 9127460872) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95119098552453) (lf 1135023662652096579) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523358271) (lf 810742496161595436) (lf 8523358271) (lf 8523358271)) (node (lf 16980353229) (lf 17046683726) (lf 16980353229) (lf 16980353229)) (node (lf 8523751489) (lf 7969822180245194080270) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 13490266249) (lf 3211591) (lf 108862657576996) (lf 13490266249)) (node (lf 130303739125901) (lf 9371810766343270563868) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 9371909855430677545006) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 16845553686) (lf 16577781959) (lf 16577781959))) (node (node (lf 1946329107) (lf 3416479) (lf 7969885253729721565240) (lf 1946329107)) (node (lf 134702591025301) (lf 7084360459103108497438) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262711230546) (lf 8265042165009354391606) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69826572574799) (lf 138001997496390) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10478164998020038606868) (lf 12080144436) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499755) (lf 8264925063722461151272) (lf 499755) (lf 499755)) (node (lf 123709622509781) (lf 139650862661696) (lf 123709622509781) (lf 123709622509781)) (node (lf 13798732086116386390102) (lf 9002902895471056437256) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 88859811084653856798556166) (lf 1144052852273938499) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114325151) (lf 9298023798844391161900) (lf 17114325151) (lf 17114325151)) (node (lf 17114603743) (lf 138552827412566) (lf 17114603743) (lf 17114603743)) (node (lf 3211529) (lf 6789140490831622602772) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 101165002326036) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 6715326497336932417564) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575609) (lf 1008900880974069804) (lf 12953575609) (lf 12953575609)) (node (lf 1144037465621446814) (lf 9372026976508780085344) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 11476770955) (lf 3375437) (lf 130852890460196) (lf 11476770955)) (node (lf 1062952877763674276) (lf 9298059818845317169180) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128656552321162) (lf 131953073193006) (lf 128656552321162) (lf 128656552321162)) (node (lf 62129453998121) (lf 137998776270870) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46732801187861) (lf 3473791) (lf 1044936275599687736) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 98966650126366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262711230484) (lf 8265060179407863906358) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 69826438094895) (lf 1071965573368102982) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14832345237) (lf 864791188510081078) (lf 14832345237) (lf 14832345237)) (node (lf 94905178124558540946620442) (lf 98967321215016) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311374647496) (lf 13422411848) (lf 119311374647496) (lf 119311374647496)) (node (lf 140204310421719) (lf 8560262102494514708488) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 1062930883168305172) (lf 1409392645)) (node (lf 31338833174537) (lf 8264898035527627112476) (lf 31338833174537) (lf 31338833174537)) (node (lf 116561924391044) (lf 9298239971626505338924) (lf 116561924391044) (lf 116561924391044)) (node (lf 1990885) (lf 1044920334828765192) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049483) (lf 3424597) (lf 118758396592166) (lf 95118293049483)) (node (lf 131404458746023) (lf 116558702215196) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523139655) (lf 9298023803242437673012) (lf 44535523139655) (lf 44535523139655)) (node (lf 1049465172316979368) (lf 11141341222) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2080563207) (lf 1134992876326379548) (lf 1107994367903793222) (lf 2080563207)) (node (lf 101717107957911) (lf 8855301933377975222302) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 9371909859828724056118) (lf 1761367) (lf 1761367)) (node (lf 62129856946257) (lf 5534689829625983565832) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1302685) (lf 954873077803057219) (lf 1302685) (lf 1302685)) (node (lf 9224227824150015983770) (lf 8855355982071061905448) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 7896161338824648720460) (lf 1827019) (lf 1827019)) (node (lf 2089211) (lf 118756651761676) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617319431) (lf 3457327) (lf 127553416003606) (lf 2617319431)) (node (lf 128105521160329) (lf 8264925057125391384604) (lf 128105521160329) (lf 128105521160329)) (node (lf 126458200129735) (lf 100067235512366) (lf 126458200129735) (lf 126458200129735)) (node (lf 16443580645) (lf 1130531059214909452) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603750407) (lf 3440993) (lf 134152767569976) (lf 25840603750407)) (node (lf 16308936883) (lf 139648446742556) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192783) (lf 7896161325630509187124) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722466349) (lf 2056272) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 963870386419851398) (lf 810742501865848876) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651925142) (lf 1080950779504345118) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881943) (lf 9298077853035035983936) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913395) (lf 6125057697579801018376) (lf 7986913395) (lf 7986913395))) (node (node (lf 1368227) (lf 131948912164899) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 131952670539816) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 1144030862041055310) (lf 6241820701) (lf 6241820701)) (node (lf 140204310388959) (lf 8781388847497343172622) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 1071939182068891670) (lf 13355901063)) (node (lf 24741897609229) (lf 7896026204447548293148) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270279) (lf 1008901980485697582) (lf 14564270279) (lf 14564270279)) (node (lf 7449927719) (lf 828743703551475732) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155209) (lf 3277173) (lf 129756868477016) (lf 1155209)) (node (lf 101716973740197) (lf 8264916051025648255006) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 9372080995515052818484) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590605) (lf 101165472284728) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1261056277933621256) (lf 963865983540813870) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 106115288719541) (lf 131951999451166) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777753) (lf 117660629778496) (lf 1777753) (lf 1777753)) (node (lf 139104664330421) (lf 7305739390291907379208) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99517413499013) (lf 1135024762163740739) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341871) (lf 98967589650476) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 123159530176596) (lf 6510338135) (lf 6510338135)) (node (lf 7584096321) (lf 1044913185855504398) (lf 7584096321) (lf 7584096321))))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 7305739396888977145876) (lf 1335429)) (node (lf 100617059360903) (lf 711654508266242076) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 116559775957036) (lf 614467) (lf 614467)) (node (lf 6510321745) (lf 138554572243056) (lf 6510321745) (lf 6510321745))) (node (node (lf 13624500363) (lf 3539277) (lf 8781478931584518651940) (lf 13624500363)) (node (lf 1062952877763625100) (lf 112160655638556) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162573) (lf 7527091336166825705524) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282128667113555558440) (lf 1044920335768289302) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516339626117) (lf 711654507528044572) (lf 1107986671322398776) (lf 99516339626117)) (node (lf 1499191) (lf 819741998834958366) (lf 1499191) (lf 1499191)) (node (lf 16443416787) (lf 1008906378532208694) (lf 16443416787) (lf 16443416787)) (node (lf 132507192058031) (lf 138003205521488) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8117414155484147122316) (lf 1135007169977540662) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548443) (lf 8855256902879259574312) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 8855446071655795523656) (lf 761931) (lf 761931)) (node (lf 140204310323383) (lf 8781713103371979554824) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 9003074038853966594068) (lf 10000343173)) (node (lf 57728185999397) (lf 6420241642551826022428) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 7084360467899201519662) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 1130484879725854732) (lf 1892515) (lf 1892515))) (node (node (lf 13758472325) (lf 3424599) (lf 7969822193439333613606) (lf 13758472325)) (node (lf 1071961176664260774) (lf 8855401011470265925660) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028331806735) (lf 109963242962996) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976939) (lf 1130512369261789222) (lf 7449976939) (lf 7449976939))) (node (node (lf 47832447049751) (lf 864780749256523806) (lf 8707908146763358076998) (lf 47832447049751)) (node (lf 135802505339063) (lf 900806792127774750) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426781003799) (lf 131953610063926) (lf 65426781003799) (lf 65426781003799)) (node (lf 7584194665) (lf 666607517010395144) (lf 7584194665) (lf 7584194665))) (node (node (lf 1843359) (lf 13422362691) (lf 1843359) (lf 1843359)) (node (lf 4362575901) (lf 1080956277062484008) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 8855446073854818779212) (lf 2056403) (lf 2056403)) (node (lf 8389566573) (lf 1062926485121794060) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4764852231) (lf 3375413) (lf 828744800177422358) (lf 4764852231)) (node (lf 1044936279962468488) (lf 9371729701549977747484) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 126458200121478) (lf 8265006131814288850990) (lf 126458200121478) (lf 126458200121478)) (node (lf 1941733) (lf 10403037198) (lf 1941733) (lf 1941733))) (node (node (lf 9961593105863866925062) (lf 3539297) (lf 127556637229126) (lf 9961593105863866925062)) (node (lf 8929043885775664726162) (lf 7379454321087469649950) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 101553901350691461298487368) (lf 9371900851529957670964) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 139104396091627) (lf 15570526312) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5972877333) (lf 963864884029186092) (lf 5972877333) (lf 5972877333)) (node (lf 1515577) (lf 8855392005370522796062) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 1008911876090347584) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880275) (lf 8707601867903835865096) (lf 16577880275) (lf 16577880275))) (node (node (lf 29140078370853) (lf 138546787237955) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091053) (lf 6715398563727063498796) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 1135024762163740750) (lf 15101305045) (lf 15101305045)) (node (lf 1148555360443547838) (lf 101164599672846) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2751537157) (lf 3375425) (lf 9002983967960930648086) (lf 2751537157)) (node (lf 11068532865973856059428) (lf 864776895597117468) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119310502125705) (lf 8265096203806836424750) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040927463) (lf 137998642053140) (lf 16040927463) (lf 16040927463))) (node (node (lf 10134659219) (lf 3277175) (lf 129757942218856) (lf 10134659219)) (node (lf 134702322573477) (lf 7379481342685233922078) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 8265006136212335362102) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368016167116) (lf 1130531062167699512) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1286299) (lf 1144009973803499566) (lf 1286299) (lf 1286299)) (node (lf 864792845495992488) (lf 139648580960286) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510288983) (lf 123158187999296) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513849524) (lf 8707691939896383438856) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 8412526040113757855906) (lf 16107044899) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575583) (lf 100067101294636) (lf 12953575583) (lf 12953575583)) (node (lf 6376054863) (lf 138552693194836) (lf 6376054863) (lf 6376054863)) (node (lf 3326211) (lf 82473304375316) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 8707691946493453205524) (lf 1204363)) (node (lf 8486322024707362447522) (lf 8855148809891132719132) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13758963845) (lf 8855401020266358947884) (lf 13758963845) (lf 13758963845)) (node (lf 15101305049) (lf 1269883) (lf 15101305049) (lf 15101305049))) (node (node (lf 42333143932939) (lf 3457359) (lf 9002902910864219226148) (lf 42333143932939)) (node (lf 11142112669538808283150) (lf 1008892084881047580) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12249124504285601153036) (lf 100067638165556) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132506789404841) (lf 1107970730551590934) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 810733704834072708) (lf 900809546141335580) (lf 8707908139066776682552) (lf 810733704834072708)) (node (lf 65424767508503) (lf 8855256897381701435422) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510599237781) (lf 1144014369366589494) (lf 121510599237781) (lf 121510599237781)) (node (lf 1144046262788374758) (lf 1071975466825269336) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10551960965571011592206) (lf 1008911880586788928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564827) (lf 8855301938875533361192) (lf 1564827) (lf 1564827)) (node (lf 680011) (lf 131954818023496) (lf 680011) (lf 680011)) (node (lf 1144050111280365750) (lf 82472767504396) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 11074117765) (lf 3211559) (lf 747680006884605974) (lf 11074117765)) (node (lf 92919941079177) (lf 8855211860285916020764) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821735768226848834) (lf 8855247898978539700270) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1089999768121016482) (lf 1130494775330652172) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 95118293049477) (lf 3359067) (lf 1107976775717748774) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 8855446047466539712540) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100948774286038799349235726) (lf 7896125296833490157620) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 1071947981182058534) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615985488007) (lf 954849988058832926) (lf 1071975465952673872) (lf 100615985488007)) (node (lf 100617327796375) (lf 9298059819944828796958) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 9372080996614564446262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192107241) (lf 8781316786604770230280) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15101075613) (lf 963882476215304259) (lf 15101075613) (lf 15101075613)) (node (lf 8389107765) (lf 9298113868637915480104) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 131955086458956) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054703836) (lf 6789077437138304417806) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9597689991) (lf 3506485) (lf 9076626829067826954262) (lf 9597689991)) (node (lf 11745468587) (lf 7896017197248293535772) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 900815588220796974) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876133) (lf 1130531059349127182) (lf 1876133) (lf 1876133))) (node (node (lf 11745222791) (lf 3211625) (lf 135253218738246) (lf 11745222791)) (node (lf 31339638464533) (lf 8264898036627138740254) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473473078771784) (lf 9371909858729212428340) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104127639725) (lf 15973179502) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3825377289) (lf 11543273516) (lf 3825377289) (lf 3825377289)) (node (lf 35737953558569) (lf 8265105202209998159902) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804653068439) (lf 7896161332227578953792) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727329415221) (lf 8707610875103090622472) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88255274414891845003001860) (lf 1080980466318344259) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592311) (lf 95669054717996) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 16107044942) (lf 14832804045) (lf 14832804045)) (node (lf 8523849825) (lf 127552879132686) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 13490004103) (lf 3522881) (lf 8560036937906308562980) (lf 13490004103)) (node (lf 11068532865973856010252) (lf 8855301932278463594524) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15638012041) (lf 8265105211006091182126) (lf 15638012041) (lf 15638012041)) (node (lf 16577847527) (lf 1130538756333289492) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161207443) (lf 3219847) (lf 135255768875116) (lf 14161207443)) (node (lf 134702859493557) (lf 8855220868584682405918) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327403610195) (lf 9371810780636921724982) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298226494919463764140) (lf 1130538758749208632) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1286173) (lf 954862087988478004) (lf 1286173) (lf 1286173)) (node (lf 105565532881064) (lf 6715398561528040243240) (lf 105565532881064) (lf 105565532881064)) (node (lf 5973385289) (lf 9298239982621621616704) (lf 5973385289) (lf 5973385289)) (node (lf 69826975260759) (lf 7969885227341442498568) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1368103) (lf 16912449603) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 8265006130714777223212) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 131955757547606) (lf 6375989279) (lf 6375989279)) (node (lf 3547567) (lf 8707538824106122330132) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1089541) (lf 3522845) (lf 8560181044298291658772) (lf 1089541)) (node (lf 1384489) (lf 6641584557038233780252) (lf 1384489) (lf 1384489)) (node (lf 15369674957) (lf 123156845821996) (lf 15369674957) (lf 15369674957)) (node (lf 942183) (lf 16845438984) (lf 942183) (lf 942183))) (node (node (lf 9887797121270128132100) (lf 3293521) (lf 9003056033251550101540) (lf 9887797121270128132100)) (node (lf 96218744414351) (lf 1144000075715428380) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906611405) (lf 7896071253637961613364) (lf 15906611405) (lf 15906611405)) (node (lf 128108474212521) (lf 16845668388) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7822230220957683957892) (lf 963856087936163868) (lf 1044943972181082182) (lf 7822230220957683957892)) (node (lf 93696104730989123407855638) (lf 864777995108745246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443482325) (lf 8265105215404137693238) (lf 16443482325) (lf 16443482325)) (node (lf 1144046262788341934) (lf 76974940848136) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10671546511) (lf 1135012667535679552) (lf 10671546511) (lf 10671546511)) (node (lf 2056371) (lf 8855337967672552390696) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 1008918473160114252) (lf 1810635) (lf 1810635)) (node (lf 9372058511608756486326) (lf 6789140486433576091660) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1351813) (lf 3326247) (lf 101165136543766) (lf 1351813)) (node (lf 128104447402121) (lf 6715398554930970476572) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217821735768159698950) (lf 819750794927980590) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258149) (lf 1130504670935449612) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3539291) (lf 118759604551736) (lf 1171471)) (node (lf 7717953587) (lf 131951865233436) (lf 7717953587) (lf 7717953587)) (node (lf 53331750412365) (lf 954862082686828596) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941613) (lf 16845832248) (lf 1941613) (lf 1941613))) (node (node (lf 819742003734659206) (lf 1144003926154002462) (lf 1099005860212703312) (lf 819742003734659206)) (node (lf 135802505322663) (lf 8855355976573503766558) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 7896125303430559924288) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175186156) (lf 675614716265152520) (lf 16175186156) (lf 16175186156))) (node (node (lf 303139) (lf 1135019264605519939) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 8855446054063609479208) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 1008922871206674510) (lf 8389402717) (lf 8389402717)) (node (lf 9335178535360133824700) (lf 7305649321597894688782) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134610055) (lf 3473719) (lf 8707754997987748134934) (lf 10134610055)) (node (lf 15772016811) (lf 9297969746852769595420) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 7896125293534955274286) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274567) (lf 1130494775867523092) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206178758790) (lf 3342697) (lf 15972810832) (lf 783713206178758790)) (node (lf 93089501971846011145191444) (lf 7527046288075924013086) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5704933395) (lf 9371954894725486215220) (lf 5704933395) (lf 5704933395)) (node (lf 132507057823917) (lf 16510050422) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1261038683465875464) (lf 819750800632234030) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362543157) (lf 9371909846634584522782) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571222) (lf 9298113881832055013440) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664576181) (lf 118756383326216) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 125905692598437) (lf 1144030862041055299) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309039) (lf 7822230229749414133804) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 8855401042256591503444) (lf 14832738461) (lf 14832738461)) (node (lf 8523620417) (lf 891790796914212878) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 900812293645844612) (lf 3227975) (lf 11006509092) (lf 900812293645844612)) (node (lf 103915460010125) (lf 900805692616146972) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 8855446057362144362542) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 828747553654112278) (lf 16577781927) (lf 16577781927))) (node (node (lf 1946329093) (lf 3506557) (lf 8560181064089500958776) (lf 1946329093)) (node (lf 103915996881045) (lf 7527082316872943042590) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544200349672429731860) (lf 109963377180726) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69826572574767) (lf 1130522267014070342) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10478164998020038606860) (lf 1135006070465912884) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516147) (lf 8855220874082240544808) (lf 516147) (lf 516147)) (node (lf 119311441764553) (lf 9372081002112122585152) (lf 119311441764553) (lf 119311441764553)) (node (lf 13798732086116386390070) (lf 972852292208951304) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 88859811120682653817520134) (lf 6198817663272125448220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581121) (lf 9371810775139363586092) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 139652339056726) (lf 15101321375) (lf 15101321375)) (node (lf 3227913) (lf 7305649324896429572116) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 1106053) (lf 3162383) (lf 9932767252) (lf 1106053)) (node (lf 100616656707719) (lf 7084261378811794538524) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953559225) (lf 1080958476085739564) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 138553498501216) (lf 1843297) (lf 1843297))) (node (node (lf 13624254603) (lf 3391821) (lf 134151425392676) (lf 13624254603)) (node (lf 1062944631225090188) (lf 9371846795140289593372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 9298239972726016966702) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 972859988789911574) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 99516339626131) (lf 3506559) (lf 1062950674377605176) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 7084369466302363254814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564368595) (lf 112162400469046) (lf 14564368595) (lf 14564368595)) (node (lf 140203907735787) (lf 1098987171132375110) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12684861581) (lf 963870381587324982) (lf 12684861581) (lf 12684861581)) (node (lf 1564861) (lf 7379517376979811090472) (lf 1564861) (lf 1564861)) (node (lf 123159866687688) (lf 1144024264971239496) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310421687) (lf 8707836055084459556872) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 1071938082557263892) (lf 2483134469)) (node (lf 57728185999399) (lf 8855193845887406506012) (lf 57728185999399) (lf 57728185999399)) (node (lf 125358017413252) (lf 138550008840236) (lf 125358017413252) (lf 125358017413252)) (node (lf 1876131) (lf 1130531058946473992) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835723) (lf 3539285) (lf 127554489745446) (lf 112711552835723)) (node (lf 131403384938639) (lf 9298113862040845713436) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523139599) (lf 9371810779537410097204) (lf 44535523139599) (lf 44535523139599)) (node (lf 1080992019110232232) (lf 16845684774) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3691241495) (lf 1144000075715338268) (lf 8560262136579375169606) (lf 3691241495)) (node (lf 135802102669491) (lf 105563719991326) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254343) (lf 8855446061760190873654) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584211049) (lf 81372987424776) (lf 7584211049) (lf 7584211049))) (node (node (lf 12953313437) (lf 963880277192015939) (lf 12953313437) (lf 12953313437)) (node (lf 1548349) (lf 112161460944936) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 8265096220299510841420) (lf 2056415) (lf 2056415)) (node (lf 2056435) (lf 127552744914956) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764803079) (lf 3506479) (lf 130851950936086) (lf 4764803079)) (node (lf 828755251310133384) (lf 8855220867485170778140) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 117661167575174) (lf 9371765740242601426990) (lf 117661167575174) (lf 117661167575174)) (node (lf 1908965) (lf 1107970729880502284) (lf 1908965) (lf 1908965))) (node (node (lf 43433863536647) (lf 3473761) (lf 135252279214136) (lf 43433863536647)) (node (lf 12282388627) (lf 9372080982320913285148) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 8265096207105371308084) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792429645) (lf 14496784472) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7896026205551422750854) (lf 864785697394393132) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 10603839518) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 9371864829330008408128) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896691) (lf 90169080578056) (lf 16577896691) (lf 16577896691))) (node (node (lf 1400995) (lf 131948912164931) (lf 1400995) (lf 1400995)) (node (lf 12685058205) (lf 138549740404776) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 1008923970718318670) (lf 8389369933) (lf 8389369933)) (node (lf 140204310388927) (lf 9002749776382260445198) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13356032135) (lf 3473723) (lf 1107967979624726550) (lf 13356032135)) (node (lf 33538124849165) (lf 8264961085922410414108) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012103) (lf 1080959575597367342) (lf 15638012103) (lf 15638012103)) (node (lf 7986798663) (lf 1130504671472320532) (lf 7986798663) (lf 7986798663))) (node (node (lf 9530605704) (lf 3342709) (lf 130856380121176) (lf 9530605704)) (node (lf 101716973740181) (lf 8855211861385427648542) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309199059) (lf 7527136373262611120182) (lf 16309199059) (lf 16309199059)) (node (lf 139104127590573) (lf 138001057972280) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269787) (lf 11678277678) (lf 1269787) (lf 1269787)) (node (lf 101717107974313) (lf 9298239963929923944478) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287348821) (lf 9298122889031309770816) (lf 53332287348821) (lf 53332287348821)) (node (lf 134705544077493) (lf 828737103596027912) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 125906229502117) (lf 1144031961552699459) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341855) (lf 9371756731943835041836) (lf 8523341855) (lf 8523341855)) (node (lf 6510338127) (lf 9298167936022699835476) (lf 6510338127) (lf 6510338127)) (node (lf 3195139) (lf 1062927584633421838) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 828743700665794580) (lf 1138823)) (node (lf 127005875364007) (lf 7822131141761518780444) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 9298113870836938735660) (lf 680003) (lf 680003)) (node (lf 6510288977) (lf 139654083887216) (lf 6510288977) (lf 6510288977))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 9076626836764408348708) (lf 7453250302387237781643)) (node (lf 1433647) (lf 9298077833243826683932) (lf 1433647) (lf 1433647)) (node (lf 12249124504285802504266) (lf 819754093462863924) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13282160193960348811304) (lf 1071941933532561430) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 117108525670533) (lf 810737553593761820) (lf 8560262128882793775160) (lf 117108525670533)) (node (lf 31339772796967) (lf 7822239229252087496734) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916693) (lf 1080963973643878454) (lf 14295916693) (lf 14295916693)) (node (lf 140203907735727) (lf 127553751547984) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1302559) (lf 1144014371850010678) (lf 1302559) (lf 1302559)) (node (lf 2056381) (lf 100066832859176) (lf 2056381) (lf 2056381)) (node (lf 1007709) (lf 123158724870216) (lf 1007709) (lf 1007709)) (node (lf 140204310192311) (lf 9003074032256896827400) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 90170020102166) (lf 11074084997)) (node (lf 57727112224777) (lf 774704903049543708) (lf 57727112224777) (lf 57727112224777)) (node (lf 47834058006599) (lf 7527082325669036064814) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 698140415009931276) (lf 1990891) (lf 1990891))) (node (node (lf 11611119757) (lf 3473751) (lf 8560118003799113007142) (lf 11611119757)) (node (lf 1071952929991475342) (lf 117658213859356) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 43435743043599) (lf 9298059832039456702516) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040960235) (lf 91269867634726) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615985488019) (lf 900809546275553310) (lf 8781695123058330501190) (lf 100615985488019)) (node (lf 101717107859607) (lf 7822320294045380313118) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 9298239977124063477814) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722695761) (lf 7969660047360073564168) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15101075615) (lf 1135017065582231619) (lf 15101075615) (lf 15101075615)) (node (lf 8389140541) (lf 11274928168) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 123158993305676) (lf 1728667) (lf 1728667)) (node (lf 8389566525) (lf 6051198666989325418510) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 2617434119) (lf 3391797) (lf 7969822184643240591382) (lf 2617434119)) (node (lf 1044936279962452104) (lf 7084360458003596869660) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1646665) (lf 8855301942174068244526) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 16845488142) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671480971) (lf 3195235) (lf 129755660517446) (lf 10671480971)) (node (lf 1482805) (lf 7527028273677414498334) (lf 1482805) (lf 1482805)) (node (lf 12396644407632502292552) (lf 8265105214304626065460) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132507057873101) (lf 16846225512) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3825393673) (lf 1080958476085649452) (lf 3825393673) (lf 3825393673)) (node (lf 35737953558581) (lf 116558836432926) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 1080969471202017344) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880243) (lf 91268592222216) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139809902597) (lf 139646433083459) (lf 29139809902597) (lf 29139809902597)) (node (lf 16980091037) (lf 783720898397323308) (lf 16980091037) (lf 16980091037)) (node (lf 15101305037) (lf 1144031961552699470) (lf 15101305037) (lf 15101305037)) (node (lf 1148555359906676926) (lf 108861181181966) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4899282953) (lf 3408193) (lf 9076770944255903072278) (lf 4899282953)) (node (lf 11068532857727317475340) (lf 7822284264148849655836) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595147913) (lf 8855392014166615818286) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 1130533258775068692) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013707411) (lf 3342711) (lf 130857453863016) (lf 12013707411)) (node (lf 134702322573461) (lf 783713201815928862) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309182611) (lf 8855301946572114755638) (lf 16309182611) (lf 16309182611)) (node (lf 9298240007368016167084) (lf 1130533261190987832) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1302683) (lf 1144009971319988270) (lf 1302683) (lf 1302683)) (node (lf 105565532897460) (lf 9372080983420424912926) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973401673) (lf 9298167925027583557696) (lf 5973401673) (lf 5973401673)) (node (lf 1103514964915290292) (lf 9002839845076273135624) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 8412490009117514285188) (lf 16107462768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114341567) (lf 9297978762848117375020) (lf 17114341567) (lf 17114341567)) (node (lf 8523604055) (lf 139652204838996) (lf 8523604055) (lf 8523604055)) (node (lf 3449251) (lf 6789077440436839301140) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335435) (lf 3440925) (lf 9002839851673342902292) (lf 1335435)) (node (lf 8486285992611741450374) (lf 86871887822876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15369674953) (lf 117659287601196) (lf 15369674953) (lf 15369674953)) (node (lf 123709958095064) (lf 738675560167014408) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 42333143932933) (lf 3539279) (lf 9076689887159191650340) (lf 42333143932933)) (node (lf 11142328850567594852390) (lf 1080949679992717340) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15906480331) (lf 9371765743541136310324) (lf 15906480331) (lf 15906480331)) (node (lf 128108608430249) (lf 1130538756467507222) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 954848892909928580) (lf 900805692213452828) (lf 8781695115361749106744) (lf 954848892909928580)) (node (lf 30239992635415) (lf 100066161770526) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443449557) (lf 8265096208204882935862) (lf 16443449557) (lf 16443449557)) (node (lf 9372026984762366017710) (lf 1108013062084804712) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10551960982613777399830) (lf 12885426211) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056383) (lf 105564391079976) (lf 2056383) (lf 2056383)) (node (lf 104576584825608356753915930) (lf 138551887888456) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280234678) (lf 6789077436038792790028) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1155205) (lf 3227943) (lf 7969741119849947774998) (lf 1155205)) (node (lf 128104447402149) (lf 94568469331996) (lf 128104447402149) (lf 128104447402149)) (node (lf 98530627489893313900199942) (lf 98967723868206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 10403020812) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093893) (lf 3391835) (lf 8707908129171172032550) (lf 112710479093893)) (node (lf 1466419) (lf 123155772080156) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 8265060178308352278580) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 1130534359494672422) (lf 16040943787) (lf 16040943787))) (node (node (lf 118208171532423) (lf 10940039198) (lf 1108004263508508752) (lf 118208171532423)) (node (lf 135801968418983) (lf 918821190637289502) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511405016791359471638) (lf 8265042170506912530496) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507124990184) (lf 82472499068936) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1843393) (lf 1080976068271767619) (lf 1843393) (lf 1843393)) (node (lf 4094009373) (lf 8855401018067335692328) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 138552156323916) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703804) (lf 6125057700878335901710) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 891795194960723990) (lf 10134560903)) (node (lf 11611234443) (lf 8264952078723155656732) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745223) (lf 7896107279136445759534) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 1130534357884059662) (lf 1892455) (lf 1892455))) (node (node (lf 11745353871) (lf 3228009) (lf 14496235600) (lf 11745353871)) (node (lf 64325255864357) (lf 92369580261406) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716473473078755400) (lf 8855446060660679245876) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 130307900154029) (lf 16846274670) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5972860937) (lf 1135001672419401772) (lf 5972860937) (lf 5972860937)) (node (lf 4362543159) (lf 8855401012569777553438) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 8265096213702441074752) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329169461) (lf 101164197019656) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88255274414894044026257412) (lf 14228414548) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592303) (lf 7084360466799689891884) (lf 4362592303) (lf 4362592303)) (node (lf 16980353237) (lf 1144046255204073550) (lf 16980353237) (lf 16980353237)) (node (lf 8523849793) (lf 130851414065166) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 11342520453) (lf 3547567) (lf 8707610890496253411364) (lf 11342520453)) (node (lf 95119232770189) (lf 105563585773596) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906121) (lf 8855401021365870575662) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 1130494776001740822) (lf 16040911047) (lf 16040911047))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 135255903092846) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 95668115193886) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158293) (lf 900819986267308086) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298240007367613317292) (lf 108862053679174) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10478020865789331144716) (lf 963869282075697204) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516157) (lf 7379481348182792060968) (lf 516157) (lf 516157)) (node (lf 6510288969) (lf 9372026958916594040896) (lf 6510288969) (lf 6510288969)) (node (lf 69826975162423) (lf 8560181037701221892104) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 30239724216359) (lf 17046986878) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819226783) (lf 8855301941074556616748) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 9298239994716249522262) (lf 8523603999) (lf 8523603999)) (node (lf 3383707) (lf 6125057704176870785044) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 872488965) (lf 3359007) (lf 8707754996888236507156) (lf 872488965)) (node (lf 31338833174565) (lf 7084306414808068325404) (lf 31338833174565) (lf 31338833174565)) (node (lf 14295867525) (lf 9298167914032467279916) (lf 14295867525) (lf 14295867525)) (node (lf 106994141370981130044981282) (lf 828747552714588168) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10537246859) (lf 3342675) (lf 101166210285606) (lf 10537246859)) (node (lf 131403384971431) (lf 7896161312436369653788) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832738445) (lf 8265006135112823734324) (lf 14832738445) (lf 14832738445)) (node (lf 132506789159081) (lf 828752501791981604) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 954862087519248516) (lf 1080949679992627228) (lf 1062958370958999622) (lf 954862087519248516)) (node (lf 93696104703966975552176150) (lf 7822284265248361283614) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832803989) (lf 8855401025763917086774) (lf 14832803989) (lf 14832803989)) (node (lf 1144045712696983726) (lf 6789032397843495747592) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12819095703) (lf 1144019869408149568) (lf 12819095703) (lf 12819095703)) (node (lf 1400987) (lf 109962437656616) (lf 1400987) (lf 1400987)) (node (lf 2056413) (lf 1080976068271784012) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 101164465455116) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1105927) (lf 3391789) (lf 108861718052886) (lf 1105927)) (node (lf 101716168319113) (lf 7084333436405832597532) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023060679) (lf 7822239238048180518958) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 891797947766325260) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603750411) (lf 3318163) (lf 127555697705016) (lf 25840603750411)) (node (lf 92487031301390908245950482) (lf 9298239962830412316700) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434573) (lf 1008905279020580916) (lf 62127843434573) (lf 62127843434573)) (node (lf 68726792478797) (lf 13288824902) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 963857191810515078) (lf 1144001175226966046) (lf 1099008059235991632) (lf 963857191810515078)) (node (lf 135801968320663) (lf 112160789856286) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415315) (lf 8265060184905422045248) (lf 135804250415315) (lf 135804250415315)) (node (lf 16175186152) (lf 7969669054559328321544) (lf 16175186152) (lf 16175186152))) (node (node (lf 319523) (lf 1144026463994478659) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 123156577386536) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 1080980466318344270) (lf 6510321693) (lf 6510321693)) (node (lf 2089087) (lf 7969732108252646506510) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208351879) (lf 3506487) (lf 972859988790345750) (lf 11208351879)) (node (lf 15771984011) (lf 9371756723147742019612) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852041) (lf 8265060175009817395246) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274535) (lf 10403086356) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722761) (lf 3285391) (lf 16375513168) (lf 9597722761)) (node (lf 93091568025198314593337380) (lf 774706002561171486) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7718232147) (lf 131953475846196) (lf 7718232147) (lf 7718232147)) (node (lf 139104396091597) (lf 16846340214) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1261056275651919880) (lf 864786796906020910) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 3825639465) (lf 8855446048566051340318) (lf 3825639465) (lf 3825639465)) (node (lf 9076770979996205891734) (lf 9371900858127027437632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134706483601589) (lf 127552476479496) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99517145063557) (lf 14362001443) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309023) (lf 7896017206044386557996) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 117661971955796) (lf 16980353181) (lf 16980353181)) (node (lf 8389533793) (lf 7969885230639977381902) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1138699) (lf 3260743) (lf 118758262374436) (lf 1138699)) (node (lf 130304812884133) (lf 7822320292945868685340) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 123156980039726) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 1130504671606538262) (lf 15503777959) (lf 15503777959))) (node (node (lf 3557007381) (lf 3539325) (lf 8707755016679445807160) (lf 3557007381)) (node (lf 134702322458773) (lf 810734799580200990) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 9298059833138968330294) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856700463) (lf 1044943975603830854) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 85837127663780156267462668) (lf 1144013272338382900) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516139) (lf 95668786282536) (lf 516139) (lf 516139)) (node (lf 123709622509769) (lf 112163608428616) (lf 123709622509769) (lf 123709622509769)) (node (lf 13798732086116386258998) (lf 1044909887320621064) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 88859811120685952352403462) (lf 6346391615862070296604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592313) (lf 109962706092076) (lf 4362592313) (lf 4362592313)) (node (lf 17114587351) (lf 9372081014206750490710) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 8560027921910960783380) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p41954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ca962c5250f2d4996338846b24c94b0e316801aa583102c18c9275253e4a1e9438880a57f190c01b8467257b128421352bb893e4ae624c85b4a54f191c953454d8a9a16d295bc04725214ad63a583a4a5670cdc19e83a491df21ac47748cf91ea233c30f4219838a0862958c67108ce4abe32386a4a53314643239298a55b005405d52338cd248ca955c6af0de14aa61988218a54f119c35052a58d5e1c62951c7350cda1c623c1c81510411dfe12e83a48c3b1e0c30e877ea54306fc334831903f94a6601d9298a53f06fc33581fca3cf19cc8f3529d8b2e22dc94dc8fb1186184294cc47108514a5e100871aa52b220494381faa52706040199206a523102c333852708754a3e29787450f01237646e883ca51b001c328851708514a2e00380112513146408b5287917e20ea942c62f0e2d1e7633a879d250718bc38f45458a8a15042da5281a426234a93fc19d0281158623492188abf157c2d18560a34b019c8d2527d89ca157293dc7470ca218d293cc6510a2e486a93bc31924bd237643588dd0d1149d6333852f087549ce0d09106a4e322fc3ff526f80ae01f21a4c67b00b6112a1a3c34707220d22936c6450d49497e0df925ea4d70a3c38d5269837e0c4c11381fd244a1a3a933c837101323ac40452658a92112a931c00b000e04f2930c007027d497e32f804f03f90c2e0308448860f0c2c1c48306a30f019c8c3525d8a8e11123bdc61f0ef6233c47a88e8828b167c2cc83f50f9905060a280110281496e0e1803503d51dc61b08ca28edb03b408a46f78ee218943b646f38dee188c379484191c2210292cc65d0d19495e1298298a4ab19540f95253867e0ccc12452518a1e16d2196c32d064e0e9210dc3f307ee086a884c3f10681441e076813e8e4744148848723220d493e27785b4a49b21ac46e41d3837a009c13481d2a49703b408d524982220c12923c6af0de949162d383a48f371d1c3b747978f2e18ac3cd5243a1b6437439190d8a483071491fc67d043548f61f59196a47717342e7842a90b723c442d523989ce1d42471c8e310f548de46a88e391ea238a91ac1c704ae006a910c047244148ce18981fca46319ac21cc40b087123962058053087520be41788df11c948be16083a4a45b00ec08b522b838a19e431a52298e3a1fe2913c0f50a8213c2912c71d11a5227645f889ca447484c44c5221881610e490fc07110f223cc3fc4e2188c2114c710521d84aa0aaa452c8f11149486e2399219806210a290bc6350f4e1d342da52158cda1a8a21ac40b0869484e4798878a42306f40e9520b8f4e482a907c719241b09541d2520b8e9216d2904c7650f71481e0768116a40b11f42dd84908f9f180c1fd87cea4071e942ff878f0f9948063e58331056547fe0b583df024e065a8fec16b07c603240cc51fb8ec21d6c31a47bb8f4a0fbc2fd87cd0cea0f0c2e887bb23f31abc08f51f78bf647d63d283ef0f9d47ce29a8d718fde208a6b7c7d31c1135ae8f98d711ad61f4c6b751f3a3e638143eb8e02a3e71f6c3f08e0aa3e3176c3dd411f8f461ee43dd87470c9618d208cc1190016047a8f7c1c3005e194c17c823f03e11fa601d84248fcf00143f487e6a3db1ad4242455780ca155a407c8f1101d155e2ab867b089947ae1fc87d0a3d3191c21151e7838a0cbc11d8218a3cb18f40e951e387ea1f2a28dc51b0b054786286851d0b69477e32286a2a3bb0b241d251db8baa128a8ecc2c10685475e01d811aa3ab152422651d3802a04fa8e8c3c9079a07ca456c16d1159473e07681428fa31e943e851cd838600f400d51cb89ca16d28e4c64d093a10aa8e3c2550505471632a803d084d470e33b844c905723d441551c18e8e1e628dfc671089146f607783a4a37703b401c82ff0235023e0b9808e9167237c45948ad8b6a0e3c0c6481f915a207a87bc6590cb643da8dcc6770cfe0ab28dbc5eb0bea30128dac015028d46ce1f58408a333466440f51b1896a46be3f88824a35b17fc8d5c7a50f9d46a63578714a34f1e9410d86790cfa1f428d2c67f0891468e33e8218a343071410d519f81e604f28cec74f0c69466e076813ca333240c4604109821e042400d519784aa0ac28cac34d0811464e33f844ca323071433f821a900b23ac402488f9206223a8c7c7470ed146362e8918b879246263d187baa30f19fc10c5185918222a648188a8912b205446147f18fe2225241fc8fb107d22b648188f68fdf1fbc4565183877e45ba8c0c85111e2205a3e5c7a50f9545fe12a82aca2fb19bc35046a98c421e52353c6a70c421aa28bdc62b0c5e1c528bcc6210c461c5247ec7f311f945de35e916ea2eb19d43ca517386960e6415a5171838e07241d2516f84aa0a228b6c0bd056945ae24085b4a2d30e2c15651678f460f3437587bca2cb21bc40ac8fb1029458e0ec83c50505213e47d884ea2c3136c29a515f85ca456a8aec2c122b709541e283a4a2b305a42e5817a8fef1fdc454853490eb1944214471d91e620ca38dc71b0c521c723fac7f510e921263fa8848908b238442248439206210a8abc0ed00354556272852291f323ec47c515390da4546481881ea29f241c413c8cb104d24064818900a29b0f14142514b8bce17ac5a347f38fe6206a8a4c1690b7e0eb40bd514782d617ac1ec8196a28b450c6da84bd1ba9450e26284cb1b41) (q (ReplayFast.packedGroup 6 0x68a900c5fb0c2d45ce240808ea13b0fc48b9509787320d2a848d2e9000a20ea464c03111913ffe026932d10fa20240658fbf81023e6a464c05711923efc03e824520f13efe02b807d00ae111c464907d212203947df823920f13efe7ff8fbf20f54256043849923d9424602b84471b07360c83e4fff843a41ec8388fff1f223fe418691ce9fff4cac2058fb920e23e6c0df92311f2202040128883061a1fb407481429ffb197421c444b8cee112a7e1cfc108a63ef26c1d07b08a6420247ad22309a9232683e88c91b0623d27c8d231250e4a7a6c1c057088e41ec7df9299069a3fe493c9087060e3f0a47ad07d00ae111c47a8f911b063efe2558fb89f23111c83d48f5a0fa235e83d845120fd232602b807d00ae232484e8057088e23d4464907b01ca08741a688d709563ebc93c83071f8e0b6465648c991ea015c223834d0492360c7c89107119206b47fe84ab1f7e3f242938d8a9ffb42446c7856d1b153e467c884ab1f7e05647d74d839b02481488381ad1b0615b483f4f91a12205647fe48f5843a015c223834d049248047ff84c3098223d422984ab1f8123d647a834d1ffa49e4183909505b23e4419f8141035a06ac64f835719253e4684990950c76425c32d87451f221612900c8f5213b441c0d685869fff0d3402b844711ea48042298fff24f20c1c7e1909ca403015c22388f5069a3ff493c8307212a3f0e16c8cc29f231a24279920091af4204399865d0d1e234c46b9213113610e4268804d090e3e442468fc3246f19342135209804a1f9a902d07f02b23fe2900d2370eb1027e04f801aa3ef45ec3c951e5895612a47e25099819a499c0fd48f591ea42442299098a34f4204481c22720e123ee33c821691eb1174228909291e319fc22548ed8ce2112a475c65f24d123861fa920091bf19d494248d18cc64a52465c1c5234d2326031931c917f014c96048bd881649d245dc05325c922e60de91e4916f1e8c90447bb8f7647da43bc4bd240905ee0b4817a832705ac0c9419982d606623d8c79f0f61075e0de81d683ab06f40ea417d82d205f20bfc16902fd05de0b4817682f305a40bc419b82d6066a0cbc16b032d06560b5819483ff06fc0ff443b881610ea0fdc1bf03f507e60df81f88f871e843e14437881610da21ec40b087920a643b8828903b21dc40e486b91962322408c8cb10211fb643587ec900321ac4004005917e0012440c8bf1101222e470888a90a323c4428486591f621923f5c8fb0fd5221e47d888690cf240c43348579206215a45ac8df11d9226e475889a857f23d415f480391ea200a30fc8d10c3d165e45e8596913f22e42cb48699176165a433c8b50b2d219645b859689c7227c271438590d20e12425c86707091fae4328384857f212c15f40058fd600123f6c7ed00094cb63358053095610e295bc67708894a7e029929ea4ab116495b421b838a086a91cc1c324a918fe3d3923883a718fc0e9523180a648c28f8c7a323e147f62fa91fca3a3070c8e840f782e203da3a8c7a70ea109860e382608f931e943e447cd8f4a1f3210bc1c5042d08560e28214831b05b40c641f3838607ca0f8c1c303e107b60e181ec83df070c0f74213838a084a35dc7a90d751ee63d187b88f6f1e8c3db47b58f461ed2166c1c9059907ae0e181ea834705bc0d147bd8f461ef28d1c0632345479e03191e6a4070fd490147cf8f4a1f3a8c8c0672321459e2ed9166a65701340298fb6a6530e641c98342a64f0dc41de8372a64b0a9c38d532389ca15628c3c239230d489619991c0851b033c00d41fd8cbe06fc91281fc850f0a1c1c5828ca5e311a422452bd8cee112292cc46d0a8e0d22479c6af0dd921e632692bc906706fc32e840b24b2234c479883310f24bc40fe515d87e2457240dc81b070a232c434531d81da4c72990c05904724aa241ec86b10794b3611392cca63f06948cd531d867e050a98dc48109454c6619183a4a62f00c4239926ea44b489434651a3838a0cfc8d15281a5021a2a0c3c18701754c561988372a6270714198867d04294aa60e292a8a4bb19ec92e48a391f6228a8b2d16508054c36205930ca62319f419891c0a61f482c2da80f509e14a169428792a4a3147c92852e9837e07f2966c1bf0cbe4b3294ac1bf25d20a4c94a523f80c6071419f923ea30f07148c3530d8a5210ea985c065088d4c268d28346a30f0cbc8c3530780c2113294dd29b11454c1631d9258a55319f495453038d6216d28eac67f23a94c062088582a5ff09ec1d252fd835a05023ffc8bf0ffe01c28c9c067232549363d68e0c8aa32004926868a8a9b15442a6526580ca4992285c50b0b694bee2ea8522a5f3016c224480791e6201a97bc01501b9239e41e875910d6239a97ac19d027d218e481886307094a9e33892a6a5e70f1418452f1825610ea977c0710cd6102c40087ff10d622fc441883b087604ac94f52ed8e8e1e4a96dc4b125b64ba2975c6430d5e1cd437852e98cc612c421c52e78c5e1c62972c311253d4b8e338846f08914b860e2918691df1e04477883ca58f014c96352df877e0a0a96ec03100f94b6e066880910f94b663118718a5af19bc35152d587320aaa969c38b05554b46339823d259f11d495752cd862207f295ec03725794b2e2a5833302814b26199837285cf0bcc17383a4a58f4a449439233837e) (ReplayFast.packedGroup 6 0x505e23e848ea82b216c41154138ba24fdaa08c6790429503e38783f9055a503602f82b0a81719d408f54098442429aa03c20d01aa0aaaa02c81d114d500e2fa80c9033550060ec8302a7ff1f546c753fd88fa12da9fdc05f00354fe6422885ca7ef1b848c453f58dc64fce0598288a7e346bc25b53ef8cea1e4a482c67b088914b606485f50f421c1425b8891112e1fc44328829120a066c29687c2a7db03fc0bd53eb86120e6414253e987260a129f3cd950aea37a29f2c3eb05614f8e28485b4a7c30b4c13953df8762170404c810502fd4f7606b82b0a7b719cc10a48499092225a9ecd3cf02b94f5e4458818a7ab19ec97c53d38ca607b29e8c4850b694f3e40a880ca79b460417153cb807207aa9e4cae7013228529e3c20105554f1632481eca7871924933c02f03dd11be2379266a7831c6431186a0a2af01748ab53bf8cd607ea9ded39107494d0e02f9342a5ef067402e92f7028d04761e5811ca68f197c022934725d20ae41ee82991097211442553bb87f6180c3e653b98bf61f329dbc06125794ed617b8118a76711c435253b180720bdc9a753af8ffe20ea9d6c655007a07c299fc05f267d4eae317876ea5cf18ac97353a9806a07ba9c5c65527154e9e41d844f0ffd4e0e01c9382a74b192490a53a38e960b329a8c655007a4d429d0c063065e08629cfc0390ca60bfc0f8539d915614c29cdc0370849235e23288d6a733154c22653978caa00f421551ed810e47b29cac03501cd4e4e227935b80e249c49ad45518cba116c011863d0aa14e4635b8260a71f18bc311876ea71b007c0208070a71700f421445518aa201c22a1c5430a7a16d29c4c293268d4e1e17b8114a70b14643f452818cb21ca42549280a50b00ec9425353846e4d4a9c1c2410c924e0617b81f0a6ff01948df53798cca007c9bc53778cc6007c9bb537d88fe1aea9bdc2c106894de6149922980e248a40fd5377895248829bac6730d494dce33f8216a6e319b439e5281a50210e29b7c54924e94db6452889ea6d7194c0f853698b3215729b3c62108914d96017807ca6c70f148b7536180b201f29afc243005e01649a9535d8c9207ba9adc8db0d1d4d6607284a2a6af091403e53558a52114421d53538ce619249a8c219042e07c48ae81eea69f19540f8534d87260a229a5c65503dd4b8e02d92e2a69300bc0f553478cbe08a40fd53458dc61cea9a1c2a7268319e48d0428d81da0a34883533f854e23ea28ac3f30689142e28a850aa61b01449864d83831e06e2024cfb91b0611d402452cf84f61acc7ff4d83809211cc6c14fbf87d210227d7c8651185360e84092cf0092013483e84ab1b060164227865d087221f4404907f1f5e19e403d80e5042e0a3c7df80cc9f5f41f4255804d0092113c32e843910fa226c7d7933d8e52421299dc2c106014ce633e8216a66f0b2431f533584ba18d2998c32f02814cbe9118438a65b148421552098c521bb28fbc6b71fff02141304d839b063ee27e1c67523ed360e6c190709f5f183c26a4d83809211d40248d8308e641fa6c1c049089e4b3c83e90811ffe40bc0188529089e4cb490988d310fe22cc33584ab1b06420c326860f1f8615e42438fae9fff4cb443d81bf009a12ac205805701ca3ffc7cd818f0102441c09f8ff901d24822967c04908d241ea966c56d1be9497e0c790938c0e06e27e4d17924293f1e33686430e6a1a8a7e2c6430d453f0e9189223099d3f062fe86169f7b173c30b4fbb87ea0e927dbc5d10f693ebe279842a9b0718e43978686919319342154837809e4b321a4c867102501267dc883700b24cbc41b805925ba41f44648349106e40bc024805911e2087411c907b095641e40a98d829f23042c07b4d83a10241fc32e84392426234c93c908711bb18ec34648379f72237483e84ab11920d2441b8d83205e360429790890c8e4c7246ec8dd106d360e10e824511ba12ac8178d8320e6052c0a98ff9253241fa6c1cf9120f12376933907a906f20dc7dc48d78a3210a241bc349119241f493a80e5106e40bc83d9071081601240df9093265a3ffc43d88832426049c091883d11a607fc05f90811f361f9c00e80251ff24a14843863b0e661a1a41bc4ab20f5134e5cd812915990d2683e883706923edc02c88f1265e3f0a11ec23d00f90d2646488371f62235c83e804f0692499c7de866b0c8e3fdc24388dd263a161c35392cf1f92181c390866d0a5e479421e922309a5237646488371f6241f446b834925323ebc122814b1f750d267e18fc100b60d24225865f006249e47e48fc500fa3f1c18c8729043a18ec46e925e906f20dc02c8d83265f08f496e4d83906e01644788d82906f235c464932f106e4cc42c381b706ea0dcc16092790c8e4a6498e830926670e1c1a5533191ae4cbc464902f253241e40a58ff89fef00c445dc647084d20de99788d7119240bc41b824520e64a640a58ff6906f4cbc122907920fa49d410e907b09562324817804920f622ec41d8881106e2024335843d01ca01247cd80810252032a997d2751b05424e32f866b2125235e83e927511ad4cae33686a4a63b19bc3524f9186223e42972cc3b025a315a960cc63025a30f294ac5a30c2d4a1e33792eca34f0b1c07b4691a34e41e2347c6910c321a3a942c52110e949d602d8446a4d3362c0968cfca4cf016c47652058c06))) (q (ReplayFast.packedGroup 6 0x190c336882ca68f19d493d490b82e205b4010890b270e38aa951c55d24e94a1e313801aa43f11a49db51d58d5e4a8a8e6c4770d49424606e80e69e3316a41ca873523563c649438f1a9c6319cc3514e15871a0e5420489498b4216a44a0c617125f05b40b781b8922b08ec351490b8046007c7184833808e487c92a479b846e1a8a2a8c62f0de910f6023855083fb00ec3b6409d808e10ea021c6af2455000e00180431d7602740ad8e1a813b0274766800300863aec70a81670386071474d8ea5049218f4116865f12821a3446994b508d23afa0b3c03102e205cc00d409384463a6a021c003013a3b340b8816f008604f4186832f1d4a024c3cd8167121207f4022843c812705c40b98e150036070c74d863d044607f4022804b1c36038c726404382e205cc02180930036071475240939cf2013c04e8ecd0cbe000c0218e151c6e0e7c0b8838d02e6473400d82831d36009c31e82230126054470d846910663afa049c04f037e05b40b7890b122a252449780930246049c8484e1588ba3b0a021ce790086000a3cdc4630879059e11182291d3600bc70d40438062054470d4003813a3b340b38003008610f60188e1a808708bc11882291d363aec75280391cbe05bca56843c800702747668167000600c470d84611d85000e0b38031013a3b340b38909000600747638e1b00861e6c03849098c7a00f474d479b8ff620ac70a8edd1212007401e803b1d36397c0ea82cf05b61e6c76c49099056007401e8e9b1212075270ad27111b6251632d868c900b07941414043808e01140218ebf1d4a475473c40038c9a000a0b3c1671d8d099e10e8231045e3aec9c08e9a837705c40b6811682cf02747668e151c6e000c0b8816702e63b0c00d81c3038a189c74d8ea5004e18f432f82230376201434588d511a6236c415871d24e248440ea826704ca2424a0f921b08ca386c75f9377271a4d1a484c5190a2e397c16d8ed8900b070c74d8627071a0e6c22784290a32145c72f83091db20b6c4bc41bb813a3b343998ec2813b05c40b9809d003652dc763838d073e070c141809d0006190c71b8ec303863a6c01392c3071a05b41cd929908e2397c21485171db20c2432082db121e251404993b3121205b448781c51d4a070c74d81bb043a20140ea8e1b1062038c72680fb00960012a5bcec30aca16a42d086170c1e27a2a5ac1c51d4a014c33581c31d3605c40b7871d24264c34948843b1cf23b74292814706660c3475d821f253d4b0e0b881732585252e14992da83a718a437a409d803a000c321838d0b520e541cd803d006200ec74d8e1b1cbe0274a5a847103a63b0c4028ea512961a848d586a504763aec180840905aa52a428b86f70dbe47a2a54c38d0b421ee4651937599c21f5c671494b8c8620b639a86a0900b01144028ebf0cd6115491084ab24523932402d265087b052473c41d39cbe386c1cf839502e605bc32b866d0ce619c476a8ea5055a3afc02281491cf2074c2929263061a4a7c41d8881087a12c4a5441d382e205bc09f409d843a08ac1108ebb1d4a479c3398e79276605347634003929600f40188e9b1c3652d4001821d045e08847668ea50c8e11c49ba400392963b4471b94b5007a3a6c13480311c3600740e9882d1062201493894b71d9a3b0c2468461013a000c03854b7807a00ec2388e371da23a6c1348e5f071a0e7c14485b30b420e6c2518ec323d2123428b8ed906120b6c5ec54b58062386c01d8e5f02ae3b1aa59c44f0d1d52c62278461276e3bfaa57c06b01cd52b61979262a95719cc10b54a981ba39324a5c38d073e0a242d985a11da238dca5384a31d3609a44a5848d1d85529e0b88173239948a60b9816f01ba0a3c914494b82e205cc4a5801aa94b01ec12554a38252065245bc5d7079222daa50c67f00ce4d42a4fc09902f9527636786db0c69526e25e85bb013205f49eb948aa9331ea4a4bc6b50b6952560e381c50555524e2df93eca92304c409b801aa91f0824125548d84b60ac2a45c5bb2875522636c86cd0c69521e3ae87630c69521631586210edd22be3f888aea90719449428429016f02dc0c642758b5616942ae426f84ea0dec137548184020abaa3fc6b1090951f61e787b8a8f7136c2b484fea87f177ca1f54798402091a84dc3ab288541de7a6909b045241daa3bc65303e551d62ca84fc856717fc3e642af85660e4c15754738d7a4622a38c4db10cd51be3879464a8db1dcc3e6546b840251a699482aca8cf19240f9546587f246aaa31c5d12311518633e8214a8bf13b407b545d87864622a2dc59b0ab9453e2fb83e70ef2453aa2cc05f0425515e2ff91f49093032414c8849096d4eae32593ab0de15156101820d06e1514e19780632335453e09687c3229e066aa28d44d0531513e32781eca89b209c423544b83ee0a520bfd44111fa05faa24c1cd04da0e0c16f544784020ab2a22c6530c9e1ef2a21c25304e1510636585c70f6150fe1e79188a87b0df4170543b88fa124a955c64b255550e60908534a86f07d43b98346a86b083488454338f0e1e34a18c6dd285f1b4431a542d8ba20f342fd83f523121f348d586d52815504e1e69412a85302aca14542b83b20c02a14c0a10035509e0ec8246a84b0b0418254238b4a128aa10c25501b9507e3268428a83b04841a3541b8b56128aa0cc5d10f71) (q (ReplayFast.packedGroup 6 0x38dc41d877b0ffd2b3648a806502a239e248ac6591da24afc0014909800e00dc001466581c2000a32cced10cca196422788788cb3196476648bf838600d400d48b98956488232cc665006e199476884a10cb22e8445f86650cc205b40b980bb04c6242445c883124e201c4022804101c2392a484ced102e605b405d82811d3522fe332877b1da119663328ed10cb21abc3308ed102da05cc75f80470cba1dec03887fb24e220ac46d88bf094202ec484868b0e4230ea45fc6611da2098c14088b91d351dee0b68173117d19663bd86650cc23b440b681731d7e3b5432e89150cb222fe00e88be922b3afc0e2805f121605c40b9801d00351dee33286611da205b40b98ea5008a197c75f8ed511a239343bd8aed244222fe0118e9b09420a0405d477b808a001c00e92288ccb19840018665295e017c3bd94b9117e38cc7558eb526ee3aba45fd4af0ef61994a5c8ecd117e007c71b48bf8cbe198445f8ebf12172bb491048bf800600fc330865f00e21fe438e92e9061a484c1ca805d0b523c1474788bf08763c6c29291ab0f2d1dee3bd8ed10d5e000ca57805d00be19943308915170e242c77f8eb11d1a22fc62b8f1692171994a5789150006017401f80070cc2242c41d9271110201c400f80211c7e38bc71592890cba4c34720490b8cc21994a57877b122a2e1c76886af0006017402f8c5712163aac74092771e11242e00194af00ba017c01f86611216007c03887f9242639e445e8edc922b2b34787845b1ded242e7218e2f1c66391c22d88be8ef7000ca57805d000e1dec00f8e2f029e242c71d477b8cc2000c01f8665295e017c02e8721122a2e6c3bd8eb125de3a325cdc721000600fc330845b26b5245677f8e3f1dee007c230935a8ef711547874659a9723afc7268ecd1daa196425892208ccb000c035877a83f719940fd82931c991dee03080e68cc33b44133c6610ef652d410e8915005a000c0318266922b3b341178e9a8ef700ac70d42678cc2087473c8ecd045e3a6c327802d0006001c13381491cbd1aae76682311d75198610e8661005a000c0158e1b0d5652b448a46ab8d5619bc3bd821d0c8619840168003000e07c42d483950b5e3f1c96b931d125e46ac1b2879708824ecc2ad46ab8ef61aac76e477b80560874330802d1c36000c031806500ba3f1c0378ed5000600fc7528e371c9a0a4c04092db1d7d1aae355866d1daa1f043368671072a16a43e88e7c8d57198410e802d0006001c9ae864303e2070c1cd85af0ef61aac70a49159d4a089475d477b843a190c2d483951f8e1a948d58ed508d61f045768dda8d570be43a8942f0d4500b601a802c8cc300ac70d802b1c4a3a6c10e822b1d763f1c330839f072a4c4ca0692a88cc30e542d48fc723563b548f38e79037a19cc0e28643073616bc76e8b9b122a19843e08ebf1db21d44205852f0e8a19043bd86ab0c69245676e91e71cf219cc32185a90b5e245493687351daa1f0473e846b1d8e15742958e189cfb3b5476e8e790b5216bc75f856315da14bc6e74e259d4a3a6c1108e1a9c331f046fe4e179c32385c7124e199c323ac41108ea29c3308a41178e989c2f38641118e16805b193c14081ee805700ac02b8166805739f4016928900563ba475d4e9580ea059a73ece9500560e341cd8e7d08ee4e1c93c8305071a16a41ca840923563aec1af94a89cfb00ac73e8ee99d8e054c73c4e7d9cfa398c0a68ee89d2b3b340158e951d4a089c75d4e9580b2059a06fc0df0005024e14984b125822bba015c02b02ce015c73c402b8126001c01580029b0305c40b9928698770e342d086f30de2192c3dc494b82e205cc318801a82cf0394001409392960874049807d02ce071461d40938c9a087402a805900b630ec0498fc7263a316e2d481210b5e158c1ca839f05563b0c7268ebf1d4a3b5476e9373052614bc6314c3b88ea024e76680931d49252e10e839f0b520e5432791ef03e207bc17b82810006015402c82ab1876252c3578c5b0dc61c6c62b87cc98b716842d791c5272e11cc291494b8006015402c8e4d1d86016c001803f1c6e3b3475f8ea51daa0204229894a98af19d438c4c3b88ea3fdc37186a6974305c40b981c500ce006a5cdd1e70ce616a42d7806725521124226846b0ab92e661498665095a42625c3c0d500052dde2fb8198959b1154a58494984d23a6a4a0c05f01b924be49789490006017402f839507362b342278940959b2524497800300be018402e80bd159a1cfc321869302da16a42d0816f03724ecc30b4b2d8b520e548d54aed9d8612a475f4acd8b520e7c1ca82ad073616bc0b7873f0c864c748d5834b0ac62b3462d8ed5165a2bb461d8c5725ca1de474a4b2d82de1c145968d8119ee04b473c4acd96ee2b345cc8ba1170e2e6c382914ea9733b3422d8ebea96f2e645bb80c915994dce25684ab1e094d1e03393729293000c4a4805901cd2526073800300ae24bc1ca839b00ea250639f8643263a0d2c1b9492f8006001c4a0894901ce24bc03a8375251252dca0f49418b5216844a0800300be017400980070d5e0e341ca839b0c9a0dd4944892f296e10ac371837303de0d2c9a38308a96f19341c6839b0b02145c21383090dc607ba944c17102da4a22a5acea504523b3262dcc5b1d4a07dc68054ad80be039a25bc4bd096d4e3622a9376a70f) (ReplayFast.packedGroup 6 0xbae17583a4aa23215c409550f833a023aa86c0570285542ea0894610f95542602c9338aa0f016410c468d889e1a329a0c0592681541607c8308a9c30fe4a7051618ad24582a81c13906895406093831ca9ff15d46f252258bb24892a7ec5f723fd53ee12c8284a47348e4703482f905e1d62465c60307f6232aa7cc399061153de3c787d0a9eb0d845df54f38792535aa78c3ad075628caa77d16502ed53b63ed8e0098771b8461d437b86f6100aa75c6cf26f953a63b986f90f85539e0ec8286a9cb1af43db54e38e2647aaa70c7130e225102a6fc6e3050d53761bd8294a9b71b84a1f4317862e164c0cc54398ee650e2a6cc1df0601527e048817c9197232ca4f9228a9af1b7c8f854d583925142a69c20f22fd534635e9362a99f1664a1154cd87220c02a65c7a904b20e9218bc16b22a2210c18b8862a81b02e4a06481f903e1ec206dc1710586456a06cc0db01b102de08680b6a137426ca64c8411031531e5df83551a51531686087ad2189530e0a181a2a983018c10b54bf8ad23792a5ec769060952ee083810d003552e63b48306a96f17d48ff54b586ae34a2924c3c7249152c61eb83d915e552a63578284a947024484d48cba47e232c02f88d0a5b3188496c549fa686232c03181a2a93707dc1aa909ea9170e641c5839f2669036606c801aa90734740948b12a8fb0b143a8547586060c1401c81ee9023204443946c38d863002a31c5c70b962a2aa28c2c3003551061e2915b22e20b1431a542fa3fa0f8ca284317852a0c5c0c9540d8bba0632a00c70f0e7d4fee3a98308a40b1e3490253ed800e00c42268478a78f0f1c0b682c1277d4f0e23f848104c14c069808478a77f0fe43d2878d0f0e4cd68b8933507494ece1ec83d516254d7601a935ca6f30f5c9bc53a38d3e1ce2954c05f25514e6602f8218a713505418f538786e60764125537987aa310a9bbc2c507494dce0968192a6ab18943108798a6970e948b882590c694a061e29280a65b018c465530d83ce0a1a97ad15308054bbe01b842aa5cb00540a152db8e9a18d2960c05511a14afe02c8212a2bf09541e2803f22be0a0a944c08904c14a1e0f28286a5030a14920c2e5074948e63f08e00a453180c1fd87d0a44b04440c652218e2618d2908c2e5051548163c38634a3e70f640cc5169824e064a8a7c71126f9451e4368402a2130fcc1d250ad84b21aea84cc12d0be2065a7fbc3c503b230ec1844f1b83c2093a78cc25522993c5e175828a9e1f07dc856451585821452784c25505093c16384870d0c6938661f58e188b1b1634a3a4eff876e526a419c45910653bde22992809c83194472049458c762512774c4bd29153b762f894a29dab191c9d94ecd87664fb2763c3c528013b0e0289354887b08bc21e4ebf80ba4bd2481c0452711138e20784e2857f08b448141c183820afa75dc3b71cf12e661dd8b989d6b014c9df4eb18cee4e62757c057220d3aae1dc944091af00ec46b48bd80a222f23ffc64f0ffd1fee17787fa8cb3194432c4ea3807a4d2a74cc3c328c53a562ef947c9d1f090c9e14e8d88ea3fda478c06711e13a0601e92389cfb0fe4389820522fd39e62e4949e9cbf17248b2949e9c9b471443c8282821f043c0c64e4b8b8604041dd817a9c8f08048844e438bf60fd43e64e4188461774a414e3fa1ae05448204e3b824e451a71bc70f0f9d38ce8f981969c5f0e4c1c382849c5717c409481969c3345a42044e1587e24f1a62dc47d0b82165a61dc399071207641424b9b855a0ac404193fa9733172c0be4b8787260e1c576c6e305112b3602f9240922b1bac8f8490b87f21c3c3e549098bea1f343e483d30df24fc40cc48d187f64812416c38307aa20b4201483b87aa094c2018385105b0c3c14a47ff806a0a040f94321892e12742da431f86420df418f47fd8bea46c40ca47fb81de4e8a32cc03b2659134e094812b162d07ee003844881bf017406e403f83f6386c01f805501bd00fe32c8ec709a6059c02c805b089e3b4443c8ec3007e113c3308ed108a211747288e3f1d563bfc040938717323c12269c6590cc2059c2d485af02de016c03a805700e6156c2698e788cb31fec32c805b02cd19663fd81670cb21ff4330839500b20e7c02a82ab02de3afc7618e4d08a601cca5b46598cb23b323fece950ff51dee02988d08cb311c432c877b0ff601cc35347fb83f6386a3bdc77b1da119660fd8ed10e6a1fec339866f0cb2000c70d805500ae316c73c47fb9da21dec768864303f6386c03986a48ef721e4001465990f23b4230cc203055507ee76886590c8607ec76a866d0c3220b20fdced10ef607ec75f87ff0cc2198c485477b803e1dec71b46198cb211c47618ed103f63afc3ff80470cb2190c330838d0b423b1c30c80031c6e004c00f937700e220cc76a87fd1dba1abc39a866d1136047c30786ed090e133c255871901aa393230ccec31da224240fd8ebf0ffe011c32c864300d619840b681730ef6128405d826305023a6c03888330ff61fe476e882b242619bc90886190c824d54910843b1db239e457685250e8e3b549128f190d461abc91582468fff115476141fb83f6113c48a80611c9a24245d08ea5008a19643308ed1270e3b5495f8e3701022e6476141fb922a0184726890917423a9402286590cc23b445668ec708d64e1c76a937903f6)))) (q (q (ReplayFast.packedGroup 6 0x576416e541587ce049ca0a567786f25512a0ad41529f90a468a8885710c6064c148831aaceb204c76656738a5e40bab38c3a506460aaaa41d5a9290559be2ef811eac970f7cb25566d8ca61daab35c64f03e559a6b3183a4a77b005416393bcabab57545c58b83069e2e4aac4c3fb02da1e941e79588acc70ce4b31566783e2004431282cca5b74b6c2da53d3a7a6513c3da558782de1e948b89586acc703ccb315665998e15a466756638e9e0b32b30c16902d6284aa06c3cb281958060939600821f17641e580b5021d597e031919eacbb06349cf8282ab2b0f84aca4aa181fe2a82b2dc60124f959665de81cd1835595e9e9944f0f6d55d61f085f7024e55d40cb565585725862b07d60f19b1594e1d482e0aadb208407c956caca313ac2da564f840a57ea90bc67b242d5936081947aac97208c42d9500ac930f7c1f38d2aac8f094c1d887eaaa030ae41a99500ac8b01ac0b152838c564a0ab21c59323fd55b642782e09b5b0d4c17042d3907e1fac169826c852b208441287eb108a0adcab682948d871b0c6d88c1f0d8a380a361cdad0d821b0a6d6cdad183559063a59220ac7f0d3c97a563d879a0e92b1dc1dd050d58e623f8c56ac6f19443b7563585061abc32786ecac330eccb0c95e0ac67022c24256318daa1b9c902540b87f61e940b7917128164622b17c7831d9958b61a9831ca8171b54a0552b98baa4ae2aedc3b301fe576c766562baba21edab0acd6d2c2a34a2b14c2c90685589e100962587e245fab11c4ef0ea158863d382cb0749587e2f785f31b8d56562f795949543040c550561d879a2452b0dc1c3038a0922b0cc1052ba5585e36f87b4ac2b0d3c66c561382520582b08c69f0e8157ee12495fb0499583e1ae8d6cac1b1d1c3ca560b8d7a5172b04c3c30f7153de1fa94f6ac0f0fa41b48408aac319c431a54c987e6558273cd443299239e2168c2d104d558161f385f707d608041b49605104e241c204838907160d0ca7482acac0b0da41f385f716ee065c05e81212bfb57f470a5603a3fa3012b00c3df10ae454418d819303ea57fe05e82aaabfb0e647235583ab06205a9c8c2a1272157ee0179476abf30aac0fa831aabef0f6420155ed8c9e57b2afac20d055557ce16383a4abe319240f855ef845e42faaf6c02f03e157ae3c18b76abd31af43a055e781fe4f62af2c649050d0b7e42782deabc719cc9cc55e187661714082817aa1330f7c84c55df8c421daaaeed46128221f42aedc81710a20b72aecc8511045575e1288862abab5754649835b19d957561a88355193d574e8c082e09ea7172c1dd8f531731574614482852b9f00d49b555cd806a00cc18055cb9c121de46f955c9a9fa571e3c18ebaa4431c4491055c58d3e093aae1c13511a157063ed8e08ab7f3d6c3998f5eab7b001c08b55bb80760c02adcd2072b3156de1828039060556d62fb83e7032d56ce1e487650bae1ef25bbc3e716ed53fea7f8d8e902320440b154b5a96a35b2ad8c62b0d4556bea638ced06b22e4a6d6c6cb1b5956b621f8478ab570f5420155a98256049c5aa55a78c5e18a43cc55a5a8ca1f2c2ff95a38cfa1e62ad0c063055d567e0e381c505595676106943500ba0abaacdc5ff0fa13e7e860907904d23e7aa0ad41506355666180957f03dd565e10282aeab2b1de43e1477f8f521dfa377c6290ddd564e09a812f003556461de91b2a6ef1e9c9bb558f806600d4183558d85620aacac5c679043148e691c8d6ca39717548e5539181124e42abdd57b1c0d56268b885df287e502c35787ceab0f176c8f886d3281502de2ee83c7016d55eeabd8e088d531d1c3548768a9b313b42da410d878e0434a6c55859046560e4078160ab031d4c07c947aaaff0c043298304aafb01940a1557b8fae35b2884c2c1221155e6129955caa6717c42b49532aaef1be439f55759046203c0ae5573920e1f0aab8c249049e01648d053c3a7860e92ab7c5db0dbe1ef2138d4c904e155b60fa8342aad71a7c126556980ba04f2ab3c6732341559630081a2aac755446b655038582540a3fbc81302561fdaab0c6010272068aaafc3dd07ca34aaaaec6ff285d556ea64826aaa4b08b48534f53903a54927a8c3ef08111cde32586450e6d3d167a88f45045a3d4aa75c70729d5206e129881aaab32064420826eaaaf094c420826aaaa353b4704551b8cda546a719c5f11c654f3e9e78164aa8b1714aa85409aa8a4204a048f5eaa8b5514114822f20e15556349873aaaa717141d69551820205eaaa7c05500b20aaaaa6c39905da0a12aa5c2790605502e9dd940b0f9d53d6a7a8d6caa930f1417f828103194fa69f48408aa8f1e8c1e29281050a168417c87bca5ff1e8c1e285df1d2a50fc17d82e925fe0632a91c3c505ca548aaa2cf4704463d3aaa1c10128f555062159397006e0a0aa9fc857063554f61ac8d28aa770f143b186e70f6d54e63708738aa6f54ac411515987764562a9ac673049d54ce26d8e32aa6317fca324e1b8d5e4a02355c6ab1c3554be1b58408aa5b0b041a0552b901e058a960c05725813f3e2548fceaa531dcc1595527a2a253f2a92c8ff0f61548e13c83a4aa43387475e82311d9d547e02b813caa3b3af475382251c39546e33787d0aa330e6414155138202544aa8bc6a3242a19bc3e5551589e216d2a89d40528f54f661dd93d922b1) (q (ReplayFast.packedGroup 6 0x235c72985a70b5a158c017838f073a19549c5842724f213cc28c830503e650343aa8ef51d2e052c73a4755871e0e74182839706821d547548e7f1dc6399c18c852f192203fc5324755ae821d5473b8ead1cba3ae418a852f05b232423aac3130eaa3a4c72d8e830c760b643a288e7253d1d5641b8839116a1d54297814b1cd51d5618987a30296348c64887810eaa39ca729c5a70b5a158c1ce83970682394c77e8ee31d5a3a0c78583110a56348246bccf70096113c2d385ad254633dc02d802f074216c41ce85ad03860394071808f003603dc32a88d69d6b0d5c6b94cf78096113c67b8eb51e1b15249854eb59d96012c3ce845d1d8933de3ce8cf70095394e22b84531e1933de76088dd88a63b123cec2431d9d012e1218ecf11ba08fc11a821d00951dee0718e5283f319dc38f404b8e3a0e5c1ce8ea71d7a197c3bd83431dbe0c4c919929f03f2012c7608e4f0f4a11a490f8d011dae1c1467b477b8e3a484c3bd8ec10cf65d0a3bdc7a51d6a4a7c472828f061a14943ce8ed70ef6038c72748dd847e08d4121821d0386234c7678ea71d7a5d1c76f865f11ba3b6c3d4868f24f619d4ba4ced70e523b12ba3c65f11ba3b6c347974324f23b2c76292c72e8b1ca476086771dad5d0e3d487a70386195431a57418cba197c756573f8e421c6ab9ec65122a95cee446881d1d755ce633686790495199e29386670f010a461ec83a90572100c148886caae717dc1f291fd0e0a209cab957378202560caa257358dc61cf2abcc0c92af153863d294e0ae67049c8ff83532b09573e17c95ceae630f148ad94cb0e315cbe23f84a2ae5b0c3438e929e91cb19ac472572b851e3ad2885d07d22160b6c807508f839a423ab2cd65919ad5c9e0e6835f20f1444688897271ed959f6b3e8cd6ae5308ac841572782a2414aadec0112b794fa61df93e8ae4b02cc143572187de5c82b91c1b1022d5c861de8408ae3f05e4b8ec8950c215b961de96e508115c6e1e187b6a53716e42f2929b28f55c662e9818ca2ab17342bd9154a4230f141cc9210ae2f45643c18196ae2b3b343c18e2aae270f0ca6b571187f21f2ab87c67108894df6369937cae1b03249f8555d81925572b11c3b302f553b63ee94ec97f70eb45fd537387be4dcab0fc5e92c3d453e12e914ea8c716f4a3154938766524aacfc2cb2c453ac60328eb0908f0e7c01f86bd071a0a22011c02320f920ee423883a9737567c5cd452d87ce14b2a24c3b128910a3602e828cae1710647c8801aac4305c4b105703ae0602eab84c56d182d5c1e181928506015c167e990e7a1ce4292b81c015022d5c061db817cadff0e1c1a24bfb876e2fea007c00f000e02eab7ecf5b0442428ab6dc6472db55bee2f485eb0bca2d72b7cc65108555bde28b8304adeb0f6471556f38cfe18d2b78c037084d5bbe2bb8d98a117128484556eda3461562b75c25f0d755ba62d5859d0a455b9e1e487bcadcb0e441c38302adc7011447556e181e2045ab6bc1c32dad5b7e2098634845350247a58ecf1c3a08a47534bfb87762fea912c3c724493e462748f90ad5b0b14b56510982de4422b6ec6e12b655b6e01b8428adb30eb40be56d7838e0a12b6ac6bd007d1fa68e284230fd2194418356d39eb6089485156d18c8e10a2b67c5bd0b723572b66c1df00760c1ab65c7791ac95b260808160ad8f0fa41f59190951316fc2dd85b91511311e1f18c46aa9b0f14aa64e5f876e397ab62cdfd0ace37bab61c3c9290e1ef2b60d07f214a08847ae56bf822e5662a8ac2c32a2915463128550ad7b1b6436f842aaa2b0e741629514ad770f1ca6a83050606070ca5d443d887a41f2977c1c325dd5ae68e28306ad6f02b400d56b585820fd41a04f9185863e42b59c64f24cd074e31081d2ad63050407b56af8062109a547c5bd0b7e16ec54756ad8ebe18fa9f1c56d0aee362a289c51327c558a61838305078a07ba9a5c3c526954fae6a18bf91d7629da977c1c5048d44ce88d913308b63df2920c3c527d542be3268422a1171934977507587220e1c184507387ea1e1cb144a39875a0eac1d78a389f7746640cb4f4b85e249027a2c7a505823eea118cf4b046241cc111822f1e8908c67a58231044e3d12839cf49045241ca7a5cf4b20ea087c1158f44a0eb42bc1108f6a9e97422c83a82251e955aae3288768ad530e641c58308a14f5aa484f90a704623d3ab54d6a91ebe089c7ab56a98452089485f5697ad2e3592b53c5730aee3622b52c649263954b602e805f2a5935162de85bb1a895a8e8a891fead430f1c0b69451a2e251441d250e78526439ab4fc62b0c421da2b4ec573169d5a6e7d2826920fd5a662b98d5aad2f159c6ad5695ad1a3d740aa9008ad270c143a394bdaafe52f2b48d0431eba0524804568f8ada15cc6ef4e3f9c7e3d6ab46d0bd1eae055c80245318bca14c2b45c56d1ac94b9600792e4ab0f1e0c84c429187c605ac148555987f6561a847c0990d8a556475d508da11a1f0484754378bee45444808843032e1f0c14b8121286d2d8e1ed83d916c539e604c86c51cf15a260d88a56ad0f07dc818568587c638aab34c16f2cd2068a955ce95255650fab41c64b0de15a061298296acff07347fc567d86be2ef2b05c5a12c161982b3dd3cb200959e62eb91fb0f71505615c80ff2cf250541109574acf30ae41d980ff29fa) (ReplayFast.packedGroup 6 0x1d561148655013a158490d93972e86134433e87a90f4e48ac2d385ad0ab222f40258ea30d064d146e486ad9d823b7c2938eca89a34e5c32a809d24361584114868300963a8c26888bd268a2f147608ea71dae3b2c11384a91d7a36fc8f788391db613e473044d18caa027490d8ecb0caa02742b097430cea08a4025809309a21ab473088390d15134632a809d0ac25d0c33a822900964eb416780930f4e1e8c3b484d08d5b19543d387a309f21da476d468b9d823af47538b9d1dbd134676d863b1d823a9c76f80530e8a4a4447187588453027411484751d9d08a68e2804b1d460e841c793f50d4e3b3a04ec4d10eaa134476081c30caa027475397430cee22f402593ad1c3a070c32a809d0d0608a42d3859f0f5216c41d192170f3a0be426886ad0cae024c0228ba500e249c446d868a8f3b387426897430f3a19fc76048e582ea06e23cec4d10f3a1d563aa8ec08f3b134476097430caa024c3d485b10746169c2cf81c3242e19dc45e8ebd1d4e01144758ede89a31ea43d3865509a248acba1867d0ce61cfc3d28ecf1dae3b7c45e8bbc89a3387402384d10e421ab4ba1804b275a024c3d28ed31d4e00b471c801f0f3a3b3c45e822900e21fe438e972b0e351e76336872b1dad134635697430126012c3ce8e1d1da63b3c753802d0cda38e476b938d09525474918938310fa398444d815709a23b2c243847123891e763ce8e1d0d0610b4ba186810d5a012c9d680930f4a011c1148bad11ca01c400f8e39005a3b4a472c7f92e5a23925d6c6ad00963acc75b802d271a38d23cec6830d5a5d0c02593ad012619d470e804704522eb4759802d0f3a4d6a5d6c04b275a1a0c11480472e8619d421686ad01262e9476f88eb1d7a4ebc72d4ba58d061954049804b00421e7401690f51cde23ac41c8eee8f3b1954049804b003e1e7441c8ba48d5b1ab45d68e1c977b12a43e08dd6975b012c75186bd07420e3c64848cf919e3a8a5cec227258d1ab635e8b9d0d592e967228e351c925b8c71e4b9d80963a8c1d0838f05125d0c3a08693119f02cc8e246ad8d5a01ac35e9743119e1d545d28bad08f22e725d6c5a70b5a19b433785591dae3b2c7608edf0952149c6e44ba58e4a3b3c3368ed6919f1ab403586bd0b4e167c341872f173a185c4674b9d8caa024c02585b10b3e16b48e2938b173a128ca9095cf10724bea467c72f0d061ab4035804b275a195475181c308f202744678229177a2eb425e80b31749233e35e804b119e3a8a4e2c8390a451ab602586ad138a3a8c35e83a1071e0a240708e26845301ac1d083a3072e08a4a9049c59c5a11c4af448cf87420e3c14446ad9c5a11c435e873b00963a8c1d0838f0512119403597430cae4eb404983a3072e3b0476b8ecf0816011c25486ad0e4a18e477b8439138a5484114887b2b9e19f472988ce9c5b1af40258ea30b62167c8e280b30945389e3d483a1072e1e9438a871b0cf20aaa711c6790e3d388602684ab1ff933de2c08bbe992303941444aed89b64db4a3d4903a30a184246ec0ed1d7d20e601c9380906f11f47d74093889e4714049804b089e1a9c41b935d071e0e849fa483780963a8c1d0838f15d9024e41c8093106e32447134839906e024c7108e2308b63bea049c839106e113c0258ea32e8647141d0805500b2015c1c793f51d82237473d85a7072e0e8415587a50e36068c1ce85ad1d9e393c7538ed70cde0d2c2b180929073113c41c4837889e240c70e804b106d240e72e87558eaa3b3a41cc04b26c920de02d93648eab070c3248836809720e402587550466070c4818653013a3b8c0a78e8302b6055477e8e6b0a2e46ea481c83900961d5411983a10b62070c01e86552e860274104820b1dc6053c741815b02aa3bf47358519240e03b48cd929323ae543cb5d409d8f521e9cb79404b8096027470e468f8a325bda04ec755046e3b3c3aa821d0f521e9c22d865524560274ba4868e917b1ca476b409d92061d54ba1867d0416082410287a90f4e1954915821d08b619744699213013a149446d9271117a116c32e804711a6484c21c809d0a4a12a4255814f1cae4bdc74848bd808e01c401088bd028603b473648bd9d0a22f478949038eaa08cc75e48e78cfa1e4a3aacea70096387467b8e2d08b6239c38e88d30eaa087448193051db538b6473871d11a633dc32f8755043a1e9c3d18e2d0d175d0c345863b1db51a2e76284612e8a1a2a473ccf711ce39762308ec4928b20740bc49038f4e1e8c71648e799ee1d5410e87a90b621e9c1d185a70b3e1e8c0e1865511ce396c90b8edf128a240a72dc8e70f4e1e8c7609305120738b476d48e7ae86197c02292e9061a234c90989031dae19dc33a8ec11dbe3ff493b8e7b11ce393c2558ec49207240c72788db24e20114038801f01c238e2729cedf0e8a3b6a472c7f924264b144724e2d85f259b2648cc911e0133de3aa82411d9d324622a8f1091cf484c472852524fd1d56025824d1d7a5d0c337875491af33f41ab8d388eab0e741cb8343071e102476f87551d4d20e60258e1c906f1ea43d395608f3b007c0108e2c8f03145c3b4475586261e8c3d28cf11a6208d63eb8d32809708d411f804b089e33dc3aa93d50f020e741cb83410b4e1e942d6855b0f2d1e06227938b0a323af4730814b1cf51d5667b879d0096113c11f8235043a))) (q (ReplayFast.packedGroup 6 0x40ca76cc3c10c4e07140e386330392070c1d284091c4a250c1b5876b1db25dee3d689f2a05b27cc8168978878300fc1e09170aef3035c15543c1838a003400981c30782087420386912eee11d403e5777877a0f044bc8407038a070c1af974fa0f23d5c110909ea05b1d5c4eb43c1aeee250c1e083bd124206dc4f4897900f606ac4d589372e9e13044e45001a02a40b416b9000aeef07140e18943080e091ab6ac1c703920efcb6b96d50749246607f8918aee318c431687cd2ee21f22bbac7792c5924f61ec83db12795dce2b48ed6aee30fe438c576f8b9a2e92487c1010206243abb6c35d1d2150561af9414a84717447de86df284525ce1a9835712e55dae0b687a3079e45c2bb4c62d038a18cc0e48341068e0fd43c957678bf651ba6e9c5eb0bee17d46e95765870e0d02bb1c9992ec31f8c4f9562d857258b2bafc6cd2ebe46ac2cc85a523120e2c35d575f870e0e4c8c4859d0d755d7690291e2aeb71e2cb8f5655869e5952bacc4bf27f95d5e38787d0aeab08048ec549582e205cc00d8665292925264a4803e9fe35d5479e904d02aa3fc2baad7551e5a053c8075755829605247b357538562010c1555751ab064562a1ac2c128695d3e2f585bf0aee3bbaba6c79f0b862192ba5c821102a554aba4d6f310254df612e937cae8f19148c75745a3f21f32ba0c4ed02621572b96c78b0f0a18d2b95c6f9260951ce12a9472ae5309548cb9473855645bca398282ae3f17fc3e4570d87b25616ac28196adfb10bc82c56f787921ee2b79d15123f95b8e2fd85d10f9a47e48d556bbae1a47f227fc5c5020a13faa99c1292a65467619792bea15709e413f83a49ffb19bc8ce43158bf61c6a188c315062242aa189d049062640c2266c453099a488c7fe51f98cea47e48c456b780c2111ab52c6af0cee18d2b36c4db0bca14ca991c5f926453eee2f58fbb0c2157d63cc8f450f25573e01b908b085619443de55cd8d62566e0438484aac30904b524eb7877a3ada47ac45311ea38827f5d5611fd612ac8955561895212b47ef52f180b64bc271ec02f1c792f2e5e58bdb01922b62711c7a90f4a388a769c03108493a860258ee3045a3a8271cc04b1d3a38e41348ed28f031e9c3d186510f0154b6b23886eaa4b0a9c38f5521a34a092aa8ec04b07420e3c141887923dd3a9e0258ea71d3a088470e4c6398c6547463b86fb18f5547638286ff1bf1318e6e78c630dfa3722a87c10102f153e61f882550582457406d8173108e573400d952d2be953361f7959a82ff0eec04c817e8f8b1f143c954a187320e2c180534f807a3a8c9b1934e84df073413740a981465ada04fc0a9013d1d565c2835d172d1ab63aa86aca8e7193c021526180164982a1dcdb90fba350a444c8a5111150be06b83f7232d4f761fb93dca85717ec3e453f7916e160a9eac3f523554ebe30191f4a3af0fbc8eb538187d645fa9b2c0af05054d6e370873ca68b0edcaa25319a1825ca47b052a387ce38aa348c6912546087ca92530587de1f2a97bc26921b547be1d091eea58f1bd439e52c5adfa41f2951d09f044642fa948c4db02021634433527f8236063293bd2f52de939761de8e5c9c9315cc724523383e6093a918c5e91ddd487e0949184a43b47043e65217817a024407351ef80960a1273cc3b71cf1475e1e18408a3771b1477f4ff382aa3fca8ccc5bf1ddd46161d69736a1d70b04acc483789b620da7dfc3fd03713ebeaa28101279d3c4e2b68edf2de939be1fc8e6e9e2351cc77f4f0b8fe2231c3084f0187163d4277ed3bb24a6234277dc70f0402386277ac1032e653bbe308889529253b7e8cc86109db70f8cb8a4ed782565cda765c359039a3b1615c95da9d830d94b904ebd81fe058225bc47d019212da75cd1fd08fa032425e93f09d6f53342044eb38dbe50fa756c3cd0dc21eda754c3cd27ed3a5e1eb84029d27073483c44ffabc2501427f4e91adea04a4ac24e8584a60324a174e7f897e50ea73dc0b1244939de2eb8e758dc25172737c70f056139ae3708f089ccf1774058818c9cc30f3c0c64e5d86ca3efa72dc3bd05820d941824e57817a0652729c2390431393e3658efe9c930404b8f4e45903a316a71ec24303e138d62fc85589c5b1744900479d8f3a432a6ebc5f90ab53246867907b04d23e825dec3eb24392eb62e88ba58bf2185a5cec5ff0b692e061df91b294470dacb904a1d8c0206e24e2c3c503b253e48b148fd85820f14a1548eb817a3b72471c817114a13f245ec8fd22b120e62fd8fbc8f3b43ac297904286530ca498c477b8d5e1acc15847598c4218a43784755820603fc51146ad9702040450e468ba11619640c6456181663a8a268c03d00962e84a50422997921f545e3409d9b321f546cb40938e5a4932025cec500963a8c01e809307420e3c04e822909a211cc8e2807d00aa4fd471388bd1b29134611497430eaa158433e822709a11586ba1804b0126169c2d685610d162ee45cf843f0ab11a2e2b082290eaa5d0c34586830b4e16b445e82270cfe156439f8df4844f3a9c1138ebc8d171d541149743012619dc33c868b1d95158629285610d591346268804b0126169c2cf8b9f08222e9c30b8baf097a2efa3aac4d1013a1954025859f0b5a47bc4e24561813a11a493a44d18caa13443d487a724563b5c32a809d0ac21d5425484ad0ef5) (q (ReplayFast.packedGroup 6 0x2046bb1881113295e460e281c32e9d3c260ee8f08addb4b84b76578f8bb61ef2bc6d41128c21f22bc5c73f0d5e1d02bc4c1e529a95e1e126802f04915e1619d833507494d4e0339352a6c300c423993609173115445c57838b8e11f42cb57818bae5dfe32286430f695df62fd85cd0d4a5de62c08616aedf08e403e536b85f24daabb5c27d04ee4aca0a1c00b000e050abb4c32f064603dabb0c1712852211ababcbc9178e1f5c5cb5729978e2e5c3f08bc4abe70fc412a82ab041a1e8c1e69729285205c4af95729879a1e8c1f88255108e4774b944f69a02205247b4575587e20e641649752a5ef4bdc7d1566d8ace59b2855c04b2155543e2e2950e82ff17240bf535380964d4a7fec1c91ff94c8e2bd9322ae831804ba055cd87f25d5a710c4531c41522e1c9948aa6bf012c9af449b8936573271ec6491c7947be1c791ee9d3b012c74e574385e6060c08c543787ca50da169c3b105a520ee439883aace30fc4b38482d86f220b29dec171277959060e49640acbb0f2cb2e55a587f25692296c16b0a5954561cd9514a5ff05b497f55238096548a9a8d74326a13d2e0258f4aaa030f7ca80540b879a502aa45c3a129155d162ff91eb26fa5cb2b91c5ff2e5a1f32b8ccbc50fb22f22b6ac5ff2c7f0f0c1f7961aac7b0b243a8561bae8a47d2b0bc3c71ccd4fce1e686eb27e53e961e68fa4a9bf02cca6f54b9838e07243d283ef0749516e3d1963ca6cb0fe41d2532787964d92979d6d50781489e1ec963f213140b61a782b92ca53e9637096d6862307140e383109cd70f3473549f3a2ca05f24f7c2fb06dd25b61ed83d712d926ce49089b312a52626283922693070fc41a5496793ee1f6c4f7476b824e41321f6c3ad0b9205ea188c3f91f4900664c489670622260c313800d003218cc0e1811729710c464b3898907fa0c441f6920313e50c46313800d003218cc3b5811522aa40b41884983930627ca4f0d45b0c2d259e4c483fd13e6480c1b7898913e6480c00680190392070c4f089c9022e4bcc1848967264d2786313863313921da247ac4ab11e9262649081ad0026006409f89e1069a0d5cbb4898893c30eb44f0893724ef0f6493b43118622405a979c1c903864bcaab9c4db09fd39861b3975493e727dc3eb89f2930717342bd92008c631dcca99419f92ce06cc4f483c112ce18c44c186270c661dac0cf836f2ed60fd44ad89988c630f044cc8967036618c440849ab8bd647fa4c7ce3b131118c60e281c3033e260c17a896705f6177c0c680e5049606941b38e67036618c4313943f0de21a7c00c8013027a24dc4f48989137226ac09384c72081259e4c1819f069a0f044c7899912a624841d5896706ce1d944c489d707aa274e8b2955292cf2664490834d12f2274c1d581ad12e627a44b3949307ae45924e9c92113320eac49b81b907b239824c7c3c1033e26644a9892113e61f8c4f481ad131e24da487c16f121d26ce1d68e5f080621bc40a955313a6535c4d952ef824e5cda4c1c98312fe067c1a681c90386254c1d581ad034a25cc4f4892112ce0f5c201886f102a4524a4980f912f20c241e49760a1cf176cb0b4983930624da863c3d71cbd3e9638782ac930725fc0cf83c112a6260c0d9892107560f641a68e61880621b44379151102a5bd4aa989e113ae27262bd976e931f0eac1ec834d0fae27dc2fd8e5f080626e4436886f1f7a454440a96f52aa627842bd89d6930727a40dc8e952ec125fe1e0899892eb0a4c8514973838a071c1fb977892e3038c125495b8fba27da48cc3c72e31243e3d283fb22e12046bb089e88f2b1f944f74311921e24644ba419f833e4bbc03d89aa833f0f044a992ef01c60394035961b038a071c0e48311024226643ca81ad033e0aac4ad83430756259c4f4898907ae15dc1ab881092b718b4313844f0d4207140e1896712b627a42bb907f1f4a3f4c13490e70e6a43924adc54b0b0d1e5609092ef0026038c0e281c70032072409f813d1c2a1e541a187730f1e256a3cac3f5126e1e544fb48119022100a3cac3d3070e0eac00680190392070cada915110da100c3eb87dd06ba27cc4f489790ba21ee40d983010eca045a188c795062125762ef8e60862307141a3831113111e5697780e3038a071c0e487730f2a38541a097690f1e0fcc4adc9f7126e259cab989c88f2b18b4319879511a2266449b898906ae049c81e43ed92e625c41ae898287830f041f4895d12b60fac1f68013003225fc1b5813d038a250c49b8967062707dc09390308623263c188831320790c4618c8311213d263e8638311209125fe1e083ef12fe06dc76c497f92b6070c1e0838703920c041818765001a0064b91495d87820fa44c4495b87820fb449b895b07820fbc4bf83ef07d2263c1a981270032004c1f6813d2efd256e1e0977d07d20fac4ae895b07da004c00c813d024e0fa41f5895d06a65dfe202903caefb0f041f4977d13120f4c4bc87a102d60ae4b238952aefb0f0441083e929fa2622bbdc71f0e795dde28392ba9db327a476c89f2878306dc1e087a52eee3b644f4577787821e8c4f94ed98faa27da1e0c00d038e004c0e4801707820f0cbb583a5007e000c35e91f101750f064a98ed90782071c00981c902ce0e921e0c3bd1db20f0407286270c66070c3b5977b1f533ea413490869db35ddc76c503383ee) (ReplayFast.packedGroup 6 0x173430b85fb13ce04a42f1879f13b60f6448948ab8f3e05ac207840d12ca22ac4e8891d0b86392c40988670bea270a455c9d90be205ac207840d0ad25d3445549658f3e174c0da86170bc617ec4ee89e71342170c09483d913b52536a52899d0f3e05ac207840d0bee5444094894d13a2170c43388131c9625da4a6d4a52a22049c09489870bee071c4ce816b0b9a185c4e1946b12ca25344bbc1b3123925362d485a70f3e103c20685cb10ce204c766841112ee26d48ae8ebb129954464ce879f0bee0f9c4ed85cb124626740da87d7133552960e385f90c2e174c2db89c9133a52942fa89caa94b05ac4ec879f081e103443388131c96248a4edc16b081e10342cb89bd9052065a4cec1c702d6103ca5289e50bf2185c4e485cf0ba6276c4de8925020206dc4ce83ed102620748a889cd0bea316c8ff87a1131a480c4fd54bb8bee1f0aa52d4a513f617ec0e381b70c2e26740d985cd2dea2494ba589daa94b17c40b587a107ce38ac410882325e61fbca43856913b606cc49285c9082226f2a4ec8230fde521a455c8ab290d5246ba68820932317d42fb89ce922706dc4d048b1881e102c0968533116220a484c41c78afe159420794911146278c2f89487116220a4b7a949d132252944fc81c72976244c2e294f9820213f2a5dc5f1290e22c441483cf133e52e61e98e2aa94b17c4a4388b110524a8a4c8d49d0afe16044f185650be2521c45888292dea04a44c881c72b6a2772a4ec57f0b0252444f185650be2521c45888292dea5274a5289db1322172c0da891aa94b05ac207840d2e9a17144ce81b5124952762f89487116220a40b592f3070238aaa48c57f292217d42f889c2a92322ac2b2948713c552261fa899ea90f103c20581290a6551ae206816b28d617d4207879f10ca171c2db974d0192102c30b85fb23fa20943f884b90e0a26fc20889dca8d720848fe4505877a48ba280c5010b161412a12d57b284a50ce3f187dd1c255096abd94251af150c63af81c4a85b03640d154258faa35ea9d4c2c1284a0c241b393a8917f09541c482c7050a22fc8b754299d9a5444b1652f3881a103c43252db8da6071295ac35306ae328a950c5d10f7949ee53a8a790fa629ea910ccd91bca1d5c703520587e20da4a3551fb8dc6460a8fcd5610f993e961f783c30bb63e928e6c14324dd45c629585272095455e1fc917ea0ab02cca674ca981ae0aba53fd04b20aa149c8274a5194a203fc0818a7e94a329440808ca8905f0b6c41781d48b571d4431f859b0b56128c9cb400d801a57ca85bc00d2ec13e96006961a9e0b0034b1f4ed9801a5b52712c00d2e4527de006974493d30034bae49d7801a5a924dcc00d2e5926ce00691f8933f0034b714999801a53e204fc00d013d02a600680a8931f00348ab497f801a5c2a4bcc00d2d8525ce00696de92db003496d4967801a59e24adc00d2975254e006966e928f0034b184937801a564a496c00d2441036600680d8925300349024921801a50ca488c00d2861243e0068f048f770034a4847b3801a52223cac00d293918d6006948682130034084462d801a50a2313c00d28590a36006828c8783003493d4311801a47ea0e3c00d0f75047e006811e838b003431a401b801a006a0e1d0ab03dd013e02792a0833f4ad43dc402b87121ecc3a84019807a4daa006c31107fa003400c819f043a18b431381c5038e070c351869106ea0dcc4b3879507923d142e8918900563892188c999001a00643d1819f043a18b431381c503864bcc20286a30d21004e3828e84801b00647d283c1133200344b680191f4a0f040cf80130f7e0f6c4ad895303660394490942313720d8472f40138032004c1e48fa50782067c10e81c312a625e400bc35b039a0dd483c4013801a00647d283c1033e535c0098953137227dc1d5890f1c5a24dc4f483611cbe100c490886d02da45448b8898e802724b41eb83d90622243c494400d80323e941e0819f12da25cc10e81c503861a441b981c706ea0f243a0802b1e8a256c00687a30026005ca2881b3122222dc1e9834d0e4226ca488c0191f4a0f044b681c5033e070c4b98691043a0dd445b8373038e0f243a0802b1e8a256c1a6856500d6251c0d98911076e3ebc4eb4973833e08743168627239925b600c8fa5033e25fc4b683612f2125b600680190f463e941e0819f043a0dd41e481c7002607140e18e25002e51441e983731e8a22dc1a6897f0e42256c0d989b290230384155401990220f041df819f2dae1af433094b900323b624afc40322a647fa4a1c5d30c2d18ce0a681571e6d07262fc844c803306dc00c419f8c6606dc4a1819f077e5b5c35e803f297242dc0e281c70392070c76c80e528b6101412346339286067c40883cd1f4a257c0e181c705065b5c35e81c501ca18cc125495f92ce2662319c03f2f2a17ec8b886332ee1204640880198032266249ec69f294924b6496893d12e625b2496c99f07ce0f94496897312bd5e6e07f9004a5bf480c1b950b7838e070c96f83c0a0ef41dcbcd90b704423e22bcdc22f04463d52bccc1cd05c55e5e1e4876e803306cc00c52278752489a319c62d0c4e18cc71687990afe1a82bcac7951331256e4cc895b13d15e4e1ad8e5e8f2b1e544f4509b8132426c75d51718f4a0fd48b857798b9a5de2bb1c4e50af615724cac3f728b5))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8c3ee89f513f220b41fd83f9137624e44b489db097a272a4edc91f1395268648d81c70b7e05a4207840d0f4217a42cb4903ae76123a298c91b038e16fc207840b120614c24b2c91b02d2071c2df92f311221f3c37c93bb0ee6222430789651341155e226855700c2234229dc1c70bca103c205853a925747f4064892a9263071c48d95e1020a205c452893093ab0d94ac84349923605a4207840d069127462eb87b90f6a0e2437286d3125227a431f892c939f0fd43c387d08a07140c453881d2bc12736275947c93871c1cbaf49c18f1e57324dac0d711a1140e48d840f020a140a48dc91b038d26c6b3493ba934f03e44ae492ba35e12e2491c6010f76068a48dc91b124514ee09690991ae214ea48dc92b1236264a4d0c56d1385258e4dc8e252e3e0fe433b87189237246c4fa892b123626842bb89ad0bd21e84207840d082226ec2dd87dd0c1e50fc4cd86bd034e123c49c8963110926862b689f513f2269c4f149938ae6276248dc7d51256246c49c81a70fc6266a48dc7e30bd61e7c2de816b25e620840d889a10ada47fc48d8992935f278c2b389d892df1f644f8492b924606c44954931881e16e427e492b9256071c3ee899a82230444ad98879244924ae0e38923125624c44fa89f90bbe0f3c76c85ff133626bc4ec85b92b1224e42f587e513e220b44dd943f0d9a1b644dc87c913961be44b749af934e248a4d4c92d12d2272c262891e934f176476c8957134b50fc74a86cd0622268e385975a932317fc27283fb0f7648a40d1965b0ac615f49db41118bbe13943b281110afa148a498c93113c524ae0e387e31255261e1fd878f2a05071e0e389ea930b12e48d7819892fb179c4b7c4bd127d2596205840d0bce12ca4b1c16b10cd258606980cf0035255e4cd87e513e124fe205840d1e1612ca416d4d713e10c76416831c926324c449181a5127124d62eb8f049267180c7d24931a90e248c495c1b11335249e0d5893a924b07dc18f45c1881e10342e04889881e102c9ce45c18b82124444484fc923f0f8c4c3491ba40626120e3c1b7038e266a48bc47f03890d268ac85cb06912436a8d86a0915f22bc25c45f38bf25d8a0e3c9e70be6071c4d681ad1272245c2fc890c922f278c4d79486922700dc43a490d9f7a26ea2f9c1b30be522ae22284470c42001c21345f3921a52942f981c7135227542ba891e8be706b40d985f30bf651bc49588ab1392245c48985752a21244e4b189c1122624d248bc1c7134a24c44d18961122e5d24aa948ab838e24340d689251156246c4d28569134d22ae4f385f31c5a1efca3588ab2c3524962f989e70bf6250a48dc5750ade274248cc445120a58c2489c4bb130d24362f985fb13ce173430b45f393f224342f989e712ca24e2486c9190b9a279c7e045f3835a071c207840d126617cc4d8893f13f6273c0b583d9132206cc3cf84bb130e5e0c434892712de20744458ebb1d9a2e6424794d112b117ce0e3891b0be612ec3eb89cc8be7244c2f98885102624cc206848f09221af404881b3124a05a40b5890c922717dc48949258f42103c2068865104224943eb893a924b2ddc3eb8925139a3aec76680c912ae25f49b1896a8be71e84499840f081a57cc2f949338b92171c0d989248be71e84207840d127624cc2e385f30366219c0b4890c935f15bc4f14981884a108c003936692371f5c4d74919835a24643d083db130226d449a85f702d6103c20681b31236172443389db102605341f649b58366071c72085f7136a15d448b4e418aea24c24dac3ad02d217043d0840f081a219c409954493032464a888e410fae27d248cc9dd127e246449389b5038e15d44d8491993ba071c4d8857502d627742e081c71362103c2068e4113f61e7c4e789910976219c44288a1092213ec27e80910eae03e448c89809c83071c1e78e411d2924ae1eb83d91255279e4f3856513c6521ca4e539da5e64e72a35d46b121958c6385942aac372794a43893a93cf279c0d9892293cf15ec2b289e6aa23279c491491faa22247aaf9c16b0bee219aabdc423215e19443da536da6da13f2a88c9b513a952960d994a4a90f17c4a438d712de95296a4e84870fc226ec3ed89f9124627d4a88957b2be625ec1e494a512d157ce1ec95938b925582abdc3d9130e272aab0c3ad06ba459476649878192261aa88c1c7099212fc4d154d1812253444c054a587f2267a0e3c1c7293b06b449c546b936a24d2a1ec1390f1e596a8d8c5d10c2d279e4ec89b5881e238e2e2810111c6554a4bbd43d0805253645084fa923b5014aa249138be624ca0e3c977123a25340e38e2d122525de4a681c71c5a25da4c3c40b081a17d48d8819892ef0f6448e894d0ba2071c4bb8e2b174a279a4bbc91d0366249c4a68821102a554c4ee88b7082226044df80ff07d924760e3894d0ba2185c2fc85f707ce06cc4c389770b8a24747158569293925de4bb89bb133b10444ec4987838e06cc0db894d0ba2185c2fc89770bee0f9c3d0816b081e10342cb8829130e2674715841113a126763d0816b081e10342fb85971052219c40983e70ba2185c2fc8e2b1326554c48e49879c5626d24bbc1c7129a25962e886170bf217dc1f387a10366248c2e489db0252278a4a6c99d038e52944a688ab0b9a185c2fd89650b8e10444df4965a94a25340e3899d1156) (q (ReplayFast.packedGroup 6 0x1b5e37486d70389521ea43801aa92f13ac2b142eb80960baa93fc59b09da49faa16c3f72859521e91a9172a7a313ac3a849f1802a13b49e8411b8012046c4ae40a5814a27c2a35c6e122dd51862b98deea80b15cc6e053f1858e516a9d7c42d0abd4e760fb831aa7335044a3094cca7032dac9b3c7df16c94bce5b692b38faa2daa94ec87b087548f6a498cd2a3bb126c2da51af865226a448782ac9f8324a44854f0b8022001c08d4ef98ee614ea720cdf50fb237f26f1d68f1be53316487873c9307083c4c149fb86ba03fca7749f9a2a227d61d4835d228d1dae1b3879686f70dbc3b5431d87ae049c18e8193104a45443b9884510da0dec3e442d1907e0ea41eb825305a2591a4f8c0b50035279e163801a93cb1f6c6fe49e381ea55f24eec773063d276e37386d5038927661f8944693971c2c48849c7a5661d3cad148bf917e37fa4dfc7d71bf926ee2f589ba8c3f001430f49bb8bce2d024dbc0bd03450dee37c837a863b0f641ab8127032620944119151108a216c436831c935f0d7466949ad8fb62aca4d4c7a723b926863ed8b5c93371f6c6f147ed92524eea0e3c1c70fd9187e0e3861e800b071c00247e7838e1f9a4c9c3571a4126363f087d71bf1262e3f08df492fb080470a80e3049925ee2fa896492df31e48fe8dca92d71af401f8643077e2e0412a923d27021b4411d8673273207143d3832892d303fc0808cc492cb0f7c4acc12712ab0404b8b40b98dc602e4a67494f8b963b321bdc37b0531253620885872dd124fe9bb95f492771f546fe49398b7e2ac2499c783292524c62fa8dc692571f7c6fa4927824e3eea48dc7732a01240e0938d20917f1f546fd48b1922222fa444c5df1ce921a6337873e8b2f17d42cb482d8d96426a304c7950e8116762b98eee8b2f1bfc06491fd235e5d622b8c35f039a42322abc5e9097a11f48fe80c90e0a4fc229dd64b23fd14c633a87a318ae5cc416095a68a0719ec2ab440f93722642206c5ff070e0e348d594991c49102e2ff84e50bae1e8c3da91890ec20e1c1c68e25292e46aa1a4c6510845071e48d81c70b7e1034207834913f217a40b487a110ce22844d0881d0a62102c2ce971313763aec4aa8e751d5a175c3a989d9132613ea1a4c53b0df214c420583c30692246c0e385bf07de140c4f8882d0e161c1c4dd85c11c4a272c4d7897c8a0714c41f7853b08160d240e38571127217ac4d4862b0c5e170471289d9135e278c28188b12c12262c49481448ae314c429d86f90816246c0e385bf0c0624cc49a89bb10d2132c49f89ca8a770d2429885970ae216741f793af260a38944f487731272278c29d898a8ae3102c29881c712365c4c2b891f50b3239d4a2e86bd1376272c77f89548ae3246c0e385bf02d2103c20689f90f4217a44d08867103a2284298840b2e2626ec2cb891b038e16fc2078ebb12aa39d475695390bae1d4c4ec850309f615c434989ac8b2f102c29881c71236165c2ce91f5260a16642ff95a728ba251c35e86d30c1226ec4e591bb12a918260e3891b136e271c77f894e8b3b27e44b781c68b2f18a4317840b0a62071cb8987b32ebe5c6ca2e87530b3a175c35d825910d2165c2f4860890d3264c0e346099236071c2df8169081e10342cb87a110ce25344ec45979236071c2df840f137e27744ac84fb280a3aea205c869038e276c4e585e70a62246c2df816908161c1c8fa93050bfe1dcc4fa879f13c615b4444440b869214c443483ef1c4a071c4ed89cb0bce246c2df8169081e1034304860f08161e7c2cb89e31052259444489390ee647f448589688817276c4e5853110d2240c37c870f12d6249c0e385e7081610344954903869214c443483ef1c4a27940e386090c1e272c2f387cf13d224ec458898c8c131824434c9f5038e1f544fc4609838e272c2f383490a62246c2df8169081e102c20683ef1c4a27d43cf88690b2e278c3f8882912ca12cc49c86f9213227a44c545c18786259a1a4c1c70b82183c31186210a62246c2df840d06920f0c4b389d90a065c6c35e86e70dca255448189ba8a07246c0e385bf0ea618d4281897a8693071c2e0860f0c12159431186210a62246c2df8169081e102c20689f513961e7c3ea834910d227e407c87f109661be48fa93050b4616642ff89af0782148a2e0c91b038e16fc0b4840f081a266c2e089cb0bce27d43cf929c8b83170431186210a620f0c48f89670c6a24c249fc5e7127d24c649889d88b83188c310853113b60f0c4b389d90b825c6c31a8931926225ea2e0c62313b6188429883c312ce27644cd891b0dce1b944aa89bb013204042e049db838e27d43ef89f09337266c4e5499d8c8a1d024cdc1c7098a12f426089f113761b6c4d689578d321d0248fc6d92e3514c64cd89db038e255c48d85bf02d2103c205840d0fc61f744fa89f91396179c298860f133a1be4385870f0e0e12cc4b48891123e219449c89e71c4a1b644c989eb8bae0c443da49e7a7761c2c0e3860f0816155c77c499d838e14c44ed89570fba27e43f189f523561f3c3e5975f0bfe24e43b989e3135e14ec4c589292f021cfa298c1c713b61f744fc89cb0bce246c2df899d127e1be48d587cb0bfe1dcc29889e2933b071c4ab89cb0fc627d448d840f097a13044dd89ad29ae439c1e4875312f613fc4ce49db838e255c39083871336) (ReplayFast.packedGroup 6 0xbb43f29203277631a46d08a991a2237543c587850b7605a41d6835722ee1ecc20596a5023237041b795530202194c14587f31cca20ec60442edab12025c2f382ed0fca4eec5468db50f161e142df91770f66102cb528da90b3a32e2176d589012e1f949dd87850f1616ec2f3828b05da32145248bd50f6602642058e4918e10bb63e786f927761e143c592030b76179c1eb82ed22ee1eccb52840b2a060dbc32993fd11221fc440a88c70c2215cc6648ecd1549194e3b980bd11a204842a597b70ae642f2176cabd1a5a308c166c3571cbd0a2e9dd87850f161f3c1fd816f079a1374166940b13b61edc15985d70d6e4e3ca6582ed05150b3626e83fb13865fdc75686531c49025e0d28d511a86025c1668a771af2393c5fc47778c22230c40a93ea859b025c3039425012e3514b6f84dd2fee072c16685652d3250f453b8cf1081e4ad47628ca2859b025c6a296df0bce18444618815059a29dc6a28ecd19450b3626e840f059913761fd80ab01420384491440f878a5274bfb828903ca079c12b8259081d0b3604b8d5b1a8a29dc1e2949d07f6392404897f70512079c063c2591c49025e0d280971a85030e04c8e48812f314416685bb0c024a9453b8d511af6179c382809719e2532405e93fd11221fc440a88c727d63b3430886e1194656ccb4c409787ca1e8453b8169012e5a642eb88b71d52328c5fc93eb07660ae440d40978b760f9438287a108fa179c0b489970a4a181c3088eef1182230c6518901111e219c40a88b70f864ff425984d91ab61dcc3bb80c3018e10b42ac950f09ba162404b87e78fce113c94e52a5adae0b3616692a51aa15a961e487630f6d4a961fd89c31c4a1b649dd878b13d65a642dd85e70c22230c40a8a7727d63b34b528ca29937040464d42cda4064eec3e788cb0f164a942058d512d321f3c37c85bb0bce184446088c3118a223c40a880f27fa02f446881210262480c1fd860102de29dc9f58cf1079a0b34b4c8d5b020205840af834d06b201aca138b96aff30f2431a87b6afef527414357f58dfa353ab75c4832dd55fce4ad895cafe307cc01c803512b9599e4ad957e83c7078ca2cc031049523563f388d48593095416453a3acce56329a3c71f27454afe2ff92032f19483e2b9892684274d1ca2c92bf0426001c031920eafdf548c17c87b6af835f0483e57ed806210aabf5d4a90e31568e0e289db2b4539368e28e4d05095d6612a820f2eb20ca2be7c7a3287e177cbe757e98e0e5f22bf3c70703895f9610a94110ce61ce2bf1c6ff1c1d5f863719610859b1f3416691aaafbf375464287051c1d5f761df86e11d5a0a24143839326d61022bedcb650fb22db2beccc8b0faa3222bebc91123dd5b8e6ed8ac52dc637babeac57718b15f4e7ad90410292401abe8cce32bb62b12be7c19f13b54ff62f393fcaf9b1a6c0e25231958633849188e12af9736543ef8d96a50347bc1df92810811386e1df871b0f4a0fbc20482b306e2096470d57c987de3892be3c7d51b6d5f166ed87d51bb15f0e2b98da89f973ee47ea82231f955f06851822321b15efe2bb809ca9530964a5457bda8c21f542b98dec85671c6c62b82b2a4ff32243ef8c848abf157c2ac926309ca49fabddd1890f6e175ca4257b99bda1f7c6f457b7954a346466497b318e15ed65e287df178d5ece1ee94288593083416494a7074922c602e919e85930b2410788b0af633d2c14157afae8e045c9204b9d8f4a2e72bd6c5bb0b7236a2bd5c5bf1c912dd656489ab16e95ea60a7905eabcb190caf257a7887e19bc2af57a5a14e4d1c23c57a3873203dc91a5771a54a5dc2bd0d39f050d53de2ff94f6af3f11e43239214af3b13ac1905795811651fabc8d34304995e060ec94a122c55dc6ad18718aec71e240e2575d89d65d722add23f0ab55d862208068aebf0a24b9886ecaebb1e24b1e55f5849a57d412350a5a0fe429411190e2ada75b4c85d57598f4e1b5c8f7574580625be2b4ad37f0ab15a36b4a968d02b6056479352098c42482279bcf5d02a63cda3bdc3eb04aa0efc8c197310ef61bb28dec17123795cee39f978b0e3d5cc6144864f05055cb64d486d6ae47588436b570ba3fe30f28bbc9c313720714385971e876b0ed41d98a78891f11f42dd887722ee123a6d6c2b901fe36b2652cca70faa3292b74c5771f75242623e80c912115b7eb6f8e118fca1f8c7064d7d9afa1f943ee87e31c215b8e2f38e48adbf35cc3ef8d789afb35f43ea87d91ae935f66bb87df1af95b5e6bd87d91ae545de0489176adab00c423c56c38bfe51ba8f5c5ff0daa1b9ca7089b923d55a9675689c3134618d2a75c25929d559e633d866f08f159be4dc971eacb70f541eb8c3cac97176c4bc5647925a27da4e0c5ff138158fe2de85bf14f158ce2df85b914dd58c66718def2bc22b12b0dd38b050d57d632486a0932b09544ca55f3806248daa6cc17129b1521e27586d6814f521c053801aab9b11e4323842aab47096414453658f4a09549b2520f80d20854310842a859b1e143d2920f059a532c4dc520f8c42189431182cd241d55f6a708b9aaa731ad4b195503aa064ad46785503a56a540aa88c13b0266006a59bc5eb166d540e1ae8c94a9df0d5c69854d1a67e1ba2a52cca31af21d5c6ad549d87f61b4436e8e24a6d3166c9b44f1787323c5a374c2c10695))) (q (ReplayFast.packedGroup 6 0x2b14484c90919c55eae8cc96e9897a376a484cecd1212204a77ac3b71f5d22262b98ef48427084c3ec8db5012e5ba40d58213167e5eac30797dd1112300c0d58b3f00263682444cda9012e17a44448ead0dc22a3439e8741020219b4c068d0729fa049c4108823102a203cb99950f02c232e4048835929ce2e9ac06c7bf012e39749c7871eafbb5f7404b57ab8426025cb7481ab167e17a4bee8da90ae61844bd588c0afbb06ac59f88b7197206c4546949310265eae8a891fd1b415ba63ea82131b6d52a626396e88427084c3ec809703562d942ab8dd4a88715cc8cc52b38f0653f2918c3591249084e10981b1012d400e9188fbb1cba049c6984213812e06ac1098f118bd24acc50b8b47097a3c44b4e8b4f2332030cbd58b0515d20244370828729ce0794bee4f11878639dc2eb8f1115d13bbe35e8efe84270f942f487d50f7e025c2ab8dd915320f0ca2194051b82040477784c71b0a084c604825301323aec1db88131032454442094fd1a223974b038cc3175e0734135421387863ab4370873d0e824a0c34f866d0c8a1dbc5d7871f1cba52a4688821305f20bfc1ac81f720053bbe8cc8eef1cba330aa21c3c3116e39dc2eb8cc318124624a4983b301321af440c884128852a462df85b7151e3b64548580b9b72480c683580983562cfa53ec1b114f9601e6ed8b4723fe480c68858058ae63032c01c5e70bd22d2261acc352926291abffd7ff2fd1600657f949314194c3636e930cafff0efc36e8f5106e25ff634d8740aff715dc5994975a1ba25d47e846b98d721212a60c67929812f3651e8ebb17995fde56f8ebb141907a631689db05120a1c12c923503d207122adc55b0ab15fae349873eaf6f18d4a3e4bcf94823aec5e746b98d720e92bc1ca97148e1c145604af995de1bec57c4e1b8566386cbf581d9271d5dd62b98c71154a303473c8de8aed7596c6a8570d8f3e5e0a0e1c64f03855bce025976aa7fb12f49fe4dad876636b2175c2fd05d53c5e1e28f168a0b0fa4282523987c25bca3e2c6750f8935f6b6f92389ad735f46b5565f866a597a1dac3a9076951ae1e6946aa6a72e849a9536184724d828cec239233939861f88e6085230d3c148483b875620ea94dc56d25355bce0959774a92b0e54a4a4999878a2662789c5f11e25254e1e78952a9471f946da543d87ae0f6c1ec8af8a44b0f5c1ec8af4863b0384bf942cd87aa34b204bc0971b420c7404b82cd28762cfc63085ff240603249128d069c77270cb794097863a025c25e965b012e12f4166831d0c16183c3ee9145168e31a46ed92031a220d5c0938e3b2e1a208407c8815107e50f454c94db287e257460486bd294550f61d6973701fe3aeca1e8dc0ade70f244d286350b361edc36c87b3137251f2166d6f3059a0c74bd6c7e31b6d5bce0d282cd063a025c306943b0f9e4eec8a28c61151a1c1c385878513720f5c3d996a52ac232e2166c2cd012e12f418e965b8fc63762166c097097a0c74166949d8fba376aa1ecc092dba330a166c1a5012e12f418e828b24062a646888c092cb60b3295ac0ff2e2d35060e38882934b0f2431a87b8881b12f46a8431d812e354425e8d42822304446a084bd1a9d044626284cb1a75025e088831d0fc6322418e87dd0222322c901831d0fca044404b8af718c2321462283d90b76049c6348fbb0ae631c42eb840b134a3aa435e8a491dfe2f5218ecc510223025c088840d063a4a763039424863b10343f18b6b240617fc3f18d3129de3764064831c881b1f943ee840d16da0f5c3ee943b253a22dc671835d0752100c484886ca53b16ec3ee85eb28c218444608909a2a247f46ed487786ba0ea4201440d90ee4a7427285d7081622dc48489c30db210348bb862b12cd24262f592030bfe36d46968cdf0a761dcc4848dd4a53b21dc90185ff07ae5eb47778573280a3464064922586ae0c72777c5eb1f76184409388c12de63442762cd2d241e37a243bcb65167e16ec8a588772d3a175c4d2840b1d52285c35e909b15d121de9018b1706ae184443b8b4f134a22dc6a2ca171dde2c1243bc3d71186233440a87f52aa6285ca6d8ae90756100a088c1111a8a025c3038b27284a350c1f192031d8a33c40938fbb2d3235442f58607284a480c67891ff1046216c41088870bfe24243b9950119464894048887682234a740888d7b2876155c6a848958ae63eea088cd430bfe4a741f187a3012e16ec44a816d0bbe3a54a1f864b02224a946b989c322ee26944f8920b090a021c08d52a58b2e3542088d20302225a647dd812719e1225690185eb112a5a646788a77116e47fc4998ca2912b16ec90183e30bd63eec30881271182454444a529d812e2c9a762c097212539960579224934f04840998161013e269a724c25704b2121257dd53b1371231e5038ecd15f5225658391fd19d122462f385eb163913763f28c84818716ec06142ed9d763b345eb4097812e0bb43f18c8905da181ca12809707ae1f943f182ed24064eec3e794ef1a6238346db8707137213746138e5f1037069456144dd9b6e16ec26e81a5293a0a1c56181cb03ce3b1467042ed812e0bb43ee8c8b05da50ec04b82ed034a1f742ce85bb07ae2b1461480992ac25b8c45b8ce28b3b1f943ee859d0ca7179c6ed459d8b762b147078ea90bae51846f78611112a554a176c0972b12) (q (ReplayFast.packedGroup 6 0xfac12a8ead1cd61b84bba95d104821d02247c3e72d8617ac2dd8dd908fa12f480185652f7e5ef42478c271d763bfc40986bd22a2223c3a0873d23fe56d434c86f9121e34c409084b30f124eba247c4e5097a0efc5c092451a62123ca7e524584aa0efc1f58bd501c22ef4106833106460cbc85b92450ab9457e06d95470d7a1b9c01f915f26ee18b406a9752afbb34cc57d8c9495b33b3475d8ad8aeeb1b84aa356819cba4d9a672ce5d19c952a600680e128d54d9e7668ebb17cd3b1609383df2569386e3d5809707d616ecb408e1b0bfe1f7c9b3946524061f343888d2d1372451409383df29523b1420b97caad03025cb618e1b8f56025c3ea8ac525e6386c61486cb1dfe5f1270dc5eb0faa1eac1df97c5097a386c72e8d3323fe123e4108887091d386e25e83bf19c6524c40c888b091d319e2f586112332230467191511cba47fc6994c5589962d125eac255238e211cb98804b235d2f361ee81f72d012de6a6c801a9093094c1f1847d0dfe21225bac7d9157924263ea82138fb2383204bc21318c2084c04b8909179a2dd476c85df0bfe24d49018e1b17aa5dd45bc81ab15ed2de62dd85eb16f218425eacbcd042612f42658c66979b2dd4484980d012d2dd604b8909042649fc0d88b75191231a45248e4f17a92de646088c322a220548ff8bcc96eb480c0d585ff23ea5fa42dd83ef0f9a1e2c3c283bf2ffe4c3448881e71ea203943a0836b26261a64bea8c55258a2dd42f38b7898ab131c25e8c5496eb184496288c122a22dd2b8ecebb098e5c72484c21318c216ec109890929cb32143ec8c8a9213084c04b81ab03625f641e18c8b14922bdc4848bd501323aec1db88131032205c8a8884110a253f462283e92c0e39742048b7f186e0d34940c1cd01fe2a2616e8a7d85c60e0c3a994e504e524261f385e91cee31c42b98909097a31a2484cfbb2332049c61b8e5d188912de2dd85bf1519084e04b81b1096e084c2dd97dd151112de109809703622a3a109c213012e12dc4848a7d301a602c1ee91433012025a8a1c5ff126a049cbe18c979f76450c6da4a7d842636e4484c097096e242476c85df14fa325c0d58a16992f29f44848097096e325c9408e791c36601a940c1ab16c929f604b89090bfe47d437c84b71db2177c9018935192e0f8c53e9281241e60762658a96a41f29a49078aa4a503025c48485ff23ea1be453e85eb192e12dc94084cb2406386c687cc231d76204c8a891ff1a1d4a0676c85df0bfe24d4c0e8afb07c6480c7628e792eea249e4938bec95f717fc1f787cd0f161e1476c85a115f6276c12c9280b03b3b642ef92030bfe24d470d83e30bd63b1473c977523322f9270dc5ff07de1f343c587851db216848fa9203126a0f0c4ed8e1b2e35242604b8213121206ac5b64909992e12dc10980972ef60f8c48488b71cba518469981271f76132c7074c97896e025c64b980d8bfe47d4bf486d9133a247a64bc0970356084c5b680970426325cbbdc1b11589325e2f58097096e084cbbd8c971cba3456699980d1851325e2f5981d1a2a2f9cc068c969a2b17ac766881322a247f48ff8d14b03b338c1e196071d9a206442083b3179230a40e68253013209aabbdc3e3012e12dc1098e771d5a1b84a30977b303a049cb748fbab03b39746994ccd999a606e0809584aef752149c7977ab0331f7c6da44b7896e084c04b8db90bfe0fbc0d892030f9a06ac3b99817951a36846838b3f23fa0f740939429104632e442d83bd08120d341b5831f03ee2e9abd7cebb013209c29f0c3b90d961e7c75d8099102620647a9886310824f8225bc097096e5ebcc0ac1ab27015fee61387df18455ebe04b8213096e142c2ff83ef0f9a1dcc9018eb92f5e0ef42f58d3123fe049c411840910b60d341b5831f03ee5ed2bd7c3bd0bd61f7c69691ff024e208c204885b069a0dac18f81f717893ae62f58eb919c214ec6984eb98bd61f7c696853b19bd142e70787df1c2512de04b84b70a1606c40d58eb916d54afe25e971c9d731b2c5a38eff142d142e25b80972f5e17fc8fa97e91d720ef40d58f5106d64afc56b8ae90f4a181c36e81e7261a0a148f680e5073e1d04322869924825fecb60850b0b113ae675c97ff300d603e25e9198b00f06ac57457af83564bca75cc1ab24064bca53ec5eb1d7112de04b821314fa603cc0381b1077a17acc0885ff07de47d43e68f512f5e1be43b9834d06d620844128823102a1fc442d8ebb14d2049c18f81f7096e2882c08c5eb1a662b14c06d5c723fd601ec07980d0bd617fc1f781b123ea1f3437c87732f5e208441288150fe23aec534853b096e294abd7c5eb031e601a53ec0970426603cc08981514fa06c430385e1302e1e942ff83ef23ea5fa43e686dd03ce4c3405591ed0e825364bd758178bd62b1469991ff104220547098e4b1bdd29f60d88a7cb02b0ef42f58bed185247fc09385ff07de1f347a888230ee60d341b5885b063e07dc5b94a7d87c617acc0a8ac50bfe47d4bf486f9082e29a48ff8127104a52a43f884b714f960562f5818f302a17fc8fa97e90dba079c3b3930d2482024407c817910264544c03d1fd300d605669985eb23fe208444396e91bb6604e23e96bb0df21cf435e9416b023603cc0685eb0bfe0fbc3e697ff0ee62fb429d8be4afff17fcbff91f4b01f480c72e980d8362) (ReplayFast.packedGroup 6 0x694a6485bb0c0e2dcc6be93bb0f9e2a243c2892d1c36308c16696a50d7a375477f8abc859b2dcc9dd87731ae60b346968abd2852337a2cec1ab01810f86060809707ee035cab28137034a06aca6496c307c2167494e86532d862b14b6185bb1d7620544618611013216ec6ed96ef2dc63bfc35e873d134e1c244f5459d8fba29dcb61929d0bd216ec75d8815118618442bb85e90fba098c6a887f1126a3bfc2eb958d0d7a0e2c8c443e187ee035cab28137026206940d596c307c229e475c96c30c0e1674a124a79ad86181c5fe93af28490f861fb80d72aca04dc0988121034a06aca6496c31cae1f543ee82550c5a4ebcac682ab14f233cc8b181f507c23294a498353057254fc40954438bce17a46a9540580f6039a9d7c62d28d54ea61b591b2a45f1c34acb4eb99852395e3ee8bf8921330a43ec8c228a172424285495398521f54613477187e248ba102c1211cad042645b85c1041e08141b840c1812e181c0608eb9021217fc1fc96c32a621f346be87110e26254a084c0c116e6042475c80c114fa025c2f593a90fba16ec3039425079e50fc366877128c23ba4b7753a9812e17ac2dd8607284a0f3ca1f86cd2752103430853a98aee5a6469c8ee992ce269e38697ea821303045b98eb9018229f44609151012e17ac8ff93a907b2066405e87dd118a203c461888702da181ca128d330f460f3c7778e95287e0fc435e86d91bb63ba4baa8091074a257412d80f9021251844d38ce306ba52bc0b253a99aa212f43039425287e1af446188870b76505c6a85367879602bc8b7920f0dd94a0610882aea41f0f2c12a80af2e61315625e8c54a3d70d5c58b514d87e205b41e58255015e45bcb9889a91222243ca6949a7879e177c1f8816d0582423c3bf89a712f21ecc27587892f6d269e16083f10e1a1e4415786e9068603541a689a6a297034406a801aa12f080484b8e1493cf177ca1f87591349043e1f8816d04aa0034a2d810f01a203544f342c980960b22847c7a302da0f3c1f882c1074a096c3bf85df041e08344bc86352fe6256c36c93a89ddf02bca35410982121d843ad80d5041a243c1574eb98182424a53cca790faa29ea70dc7e51aa22fe48dd8a7698233aec6114a8987f217fca3287111c4a1f343c287130f4609541e68a8913b63c24b154b738c0e5b5ca7687e51c1d2a261e683f904aa036c54485a1007e211c35e80ab229a1ef45cd81e70eba24b2544c3f904aa47ac9b1914d0156079cabe4a7d96da1f7459349359aa22fe453b8d391dfe222634f95e88eab16ec3aa88b70fe22b144448ebb17fa554c60847f18fba2fe453b8d510fe2356a3aac5bb0eaa2b149b38889902a230c3b8d6e90c211d563ee8a771946603c6a844e38eaa0d7c3b840c183620302109cad7039a2ba2091c5eb1111030604b80c102464e041098b6d0bfe24d4b4e84e28fe312f406144e396ca285c8a58b47228a46ec8cc8ae915f62c12109c7bf2fb5048eb618f1116d9030670d85bb012e03040918b75158a17fc9018a99097a2dd45628ac314d224d41ef920e82475b0c5618ac5078646cc80185eb07d616ec51b812314d253f48a888c1042622dc55285731532123e25e861084270f9c534812729fa208c42d88250fe2209c3d0834d0bd605ac52d83b10a760ae43e08385063609440fa8a99055602f49fe4123a00628dc1e196051cba595c5148a5b039a2a6425e907c8183386c04b80c10246084c24784e292a30edc9774895918245448ff8d2c89c717ac04b83eb0b76254444a8d1509c617fc49a91f50f9a1c444dc91452d4a1af453e8611300a3bfca024a7d9182230c8a8881523fe3aec5f649518786480c72e96071c1e338c614908f1791123e2478096924f049c1ef981a891f084c2f585bb091e2254bee84e323fe2bec45b91511c1e518446084cb0c2122562f59493102645448ff8d331a5a17fc49a84cb28863462271c5bb19c6337c64a85ff126a132c09383df112a3322247c25507d60f0c204834d2406397400680d501c21994141945b03960adcbe8421387d60f0c204834d0b761f642478d2d2c0a39741098bc519be491461183b301fe206440b8099039a21044288a88891f53f40938821104620544078ecd19be22dc6f485732d91084e72e800d19be02f4af59492824717ac1f582130a1617fca3292030f9a1c443b989b91d72048cbfd8ebb102645448ff8d3082470ef412a81e70c9a0a12060c5eb0b765b0c06081230786400c8d9834d024b0f0c68a8c292d023974b0383b70132206440b8ce31792210442880ff039a29f4be84123ad86384a060c5eb091e0f0c80180c1024622dc09284bd18123aec4099151039f47fc688412587ce17ac2dd81251d76030c40995271a310496c028926824717ac2dd9245102645448ff8bed024612f468841238bd645448ff80c31a32175c8c48eef1a21030680183c323660d342f585bb2c0a397492288131032205c40a91511082214446195b5024a048c9d786110ae6053406083b701324a0477f86bd2e3651743a985d717665e6466440c1a2a22ddc05e83c320063974b02965723661e8c1f387a102d614944a88b7317ca582c1d9967120fa302412881cf08fa03044318867038e0af427153af8b76491440b88511032210425e8c0901324a061db8cc325022eba922cecd1d762f92801c3c32366)))) (q (q (ReplayFast.packedGroup 6 0x26744944b5d8eaa2cde1e1946f0b325632206cb370819231e4638611097a29b458e8c991db63122463c8c11186454440a88c71c560f8c51f8ecd185910364488ca32d1610348cc8a76966f16ec53e848f166e12f454c8b4719863b3407f8edb1026205c8a8880f1dba247c05e834d1ea231a41c58e6e966f15b42f287790c221c3c46088c322a220548a18edd017a2a4673788e11e01123e2dd89bb1b96386c40a88c3091e5c246fd8e4f155d29f62dd83bf29463d441a687550ada1de425e8a99168e04a466180ff1db65d4463547798ada179430888c11186454440a8779228647f449dcc371d9a29223bcc56d0bca2a64c0091991c560f8c618475596b2386c3c1896e8c1b094c1364557914a05a49484125824a06940928557036235ea16fc6111f76230c1be82de8aaf025c09285bb036229f4b458d6502520f9c2068fba824b049404b855712762cdc2f2856d03561d52092c607024a06e2109c78327d5049604b85571276310410996fb12762b142dd83c316da345409283e92329084e04b856d2df624ec3038213116e39742c1952709a61e5c306906f25461de45488820842715b42dd8c470c2212f454c83c30b7649144098819102e454442b884110a24a8c5748b05076e026407f9239162e0fa4b03840904260d345ae4c479182230c8a888152546450a620cd651bfa0f0c2dd8c1716b22abc75d80991026206440b915110822144a7e8d212c0e2ee41f483b7078639742048cd3069a073407f8b5dabb60b8c1c1875304e61af4b8d493b94be24ea576cac30faa2b1249dc953117e5becacb92f30c0e509449d8aed1cba6042576c7d52546571c561493b8ada16ec49d8ac52f56338a49dc7d507ce2b0cb8a8ce0917f24ec45f49458eae5932453c19d01cd155e04b8557166e297c75485d71d5a1d4c370943f0356229c53d8d5f0202103494d48a78bca16ec3d08a771ab605a40808aed253651ec2448945114d2cde0d58d6494bf181c483c1ab2849155e63386e1287e025c303855703723aa42eb80970c0e160cb47890716da1b8475485d71d5a025cb7d85bb0252297c0a090692006311c8a888c10c2212343a08f990c8a02ac2154a5f82523aa42eb86e1287e0f34a5483e91cba10241a68b371552293452f83e30206561259bc129166e0ddc1f1973718e52cde09497151999241e370943f1e223ab43a98ea90bae1b84a1f92a31042209c483873d0df256545ae8e5d166d2d769518821114616ec5ae8aa52c9a296a5aed2a310420f9c2dd971514f233222abcd650dc250fc75485d72d1e5bec2dd90030aae2acc5ae8c7b07c631047dd9199024e335472e8d248aaf2d6463c85571b95319e04b8c6699cb04a41f184bd1f75311e8ff8c471c55319e6338ce51586565e3038d3583625092672d2f318ce22fc094856d0c0e5094b7d85bb19ca12f4be24ce59f7646641f383df19ca34d2633d2f312761f54be2856d0c0e50942dd84bd18ce5deaac6c9c31f821b648c45581ab4e5c42570c8b715c155f650a8935169955961fe9092aa8f24fc9c882612a7f4b9446840b58012001c05a97f2a9a712f4a695527877a050493082c106ca581cadc4a558ea6175cb04496992d229540818a9ea9434ebca5054f9897a6072544c3dd151153b675689c327761f3c33a8634a81f1e941fc80db04aa0f14737940f01a242dc316880528a12c3e49a8b0ea9a7132c6e454d19d5a39d44e186350b321c2c8fa54afa92658b41ee8a3ea94709541df83ef0f4a1c3c8ab8b2d0f96271c9b253af83b24ebaa50c7a5078a442412b83f5058205bca6594a106121d7c3b3934b12521c2c91454a18226042c49b896111a14ebe3d283c52212095c1fa82c102de532c0f381e5125224dc91494d111a14e761df8255055659c410690b6a53b524c53b5143942e3b345824ec78ea6582272bcc3101fe290270dd23d155d373e33a893e99e7096c3b84be787560ea45f34ca585820d9c0ec83012b023b1a103c0af06ce07648b194a104ae256c0398207284d323633c93a0988312f46e74c0387320e2c1824b37adba2a465348a791a312a261ac939c94f3228c2b685bb126b136ca7c491f8ada584a3f8cc4123fe2bc2329d6cb19e118365b684d3162e1de4837460b80ea039a18ec2af01aa0c72253c5e7166d03061ae83571919025e25380c1012e50ec2ff946f0b3b528c6a144a7835606c42ce80c1167e030454884a73032602c1ef8db9228636da2cec4a701821f646da44a78362030425380972d8636e2253c1ab0bd2167404b80c1094e183430787d5167e2a346db8d070786400c8ff81272366300c410834d076e2054b9b8137116e36a2253c0971cba17a43d0859d07d6030430687d5151a36dc59f8137197236840b483b301fe1e8c1e1900307ce58144098817098246cc6018ba722a224044288d7f069a582c0e68b7705c60b744d384ad094e1d4c15b87c310ce247c99a877309b21d422cec0972d8603040d58db9036212dc2f487d51b6e2cfc80183e71806167468391ff024e20847dd88152f8622dc09b459da0060f0c72e960519722e9cb2b83e1839a41f2166ca0b1d9a2bf209bca8d1d9a32e2060c2cd018212f42658dd48183025c2ce82cd0c1e182c06083f701ae5594098813707c24ebc0d296c30ea90f86b61929c859b030404b859d07c20fdc06b95650242) (q (ReplayFast.packedGroup 6 0x2f45178a3b116e28f653497371a3128ee5349199192928be1b2800d12751dee2dd860723ae1d543bd81290ada0d34a7c88e1116e0d942c18a2d8282410a470c4bd11c2205c407891f01fe33023bdc1290ada17ac3088fbb1182230c1f183df22a2205476e80bd1a5a0d940068c348eab16ec3bd84cb0ea9288649989aa8eab17ac55787551a4226ac1ef812710423eec40a968f116e48f23aacaaf23ae0d9466991992d1e175cb04945d0eaa1d843ad8947125a4c123bdd2cd155a16eca6985eb0c2246644608cd122a239748ff8d208eef049409a90930eee025c3bd83e0940b16ec30888c3102a466475d8be28ef75fec9c09145025215b42f285bb0c223eec46183df102a3aec5348e5d0ef628063ef8ac291c3132c25e85bb29f23b346604777812e0f841f787a5228a1dda3bdc815157a3b3466f4777a70204a42b685e50b763eec308837707c60f7c46088c324fe454440a8b811dba02f49ce877b293e29a21f0c92b1bf504d6092813503622dca09ac097024a142c1f096fb026a390447084cb1c1e5f6c265877691c316ec4708611118620545628ebb121123862dd97db02520f9c7dd4135824a5f6c04b81250a160f8409a80970a16132c72087771c1d1de607f95828eef4a8c41083e70b762af453c97151bd222dc66f43e18ada390209ad6fb1c825f6c2dd81290c223eec46083e307ce0f7c8a88edd017a34cc00694e4824b04d409283e1090a025c09283e103565a2c09a958927761dcc3e7870b0e0e38dc2dd87770f321a2c1e487790bca238425e861111862054176929d149d23866248a6d193228846744777ad1616ec3c389290f665a943bc85e51aa212f43bb47799a96179c50044858f9e1c2c38393bb0dc23ab4a7689eb0e8e26743b74135824a0f840d5809727761dcc3e7870b0e0e1be471b860302de1e942dd86072d165dac2f384bd0c22230446188c5111e215c40a880f27fa02f44688121034a4fac09a92e526aa1e6467884850e8e1d3ca57896d194617841e2877924a20c123bcc3c502420d34964816103b2541209ac7cf0e0e4eec4948135025e18b4986929d19451a2e3e787071c6e4eec1fd816f0f4a1d1c3a78ead074a0984944953e881b0efc7a843e187c21de41e3840d0bbe50fc74a88b70d15103604b812507c21de450281b1081a1c3c485856d0bca0f1c0b687a50b762c9cbb58129097a18447dd88c107be45446788edd0ee20b049e380bd04b62384ace9666881b025c1f0840d140b06c46b24779812e04941f081b11aca1de42f28a05081a242c3b98ca319e214ec5934a058362123c4ffc1410ada181c3f8c3cf138606c4a81836f209e160c2c389670e165faa206c1b108191de60d88d650ada17942dd87790e1e242c50d87732ed62c9c25e81290c2223048a888a91dba14e405e84b1055e0cfc832477987ea05b43d2840d29b6270c1e7943f0db2046e4f4870b277a259c3d989a923ee046c130440d8ada16ec628976b19ca2c9a1f0c1250c0e0f8420681b9012e050430383ef077a3d441a6836b0fe21de44e188b70b0628b42b685e50b76542c4ff84bd0c22230446188c522a2228c4078a2f140a04ac8214a05961e2812517d09923fa247c61f8101147927fe2b689ff161a2bbc568812b03ee40da4ffc56d0252410a3bcc7f1012e1de41de8f5106d60fbc0a0950b13fe2d1c57b8ad7162e12f40fb812b206927fe2b685bb025227fc25e8fbb07c60f7c62249ff825215b42f2836b069a0ef42dd8a9913fe34441ef91ff2b0a208441180f9102a23e442d8c691d7616ec6ec83bb17322ebc6048091091a07dc544884720721ec415b952327f527fe3088fbb11820f8c8a8970a8fe30ef47a8836b07de025c30389ff138622dcb4785830fe228b6a37870f1216166443489a48fe30d34a8587f116222d045788ad3097a07dc85847f1937616ec51684bd1dbe1fc2516ca931a16249c6dd49ff812e26ec6e58b5913fe1de6a51877893ff12f42dd87f11042221cc098c788fe347f43f8440d87c20494303840d0371123e0958129160d103604b840d23ae231c3aa856d0bca0d342dd89ff097a184446088c322a22054247914293ff27fc5a34a2182565eca4ffca99025228841ef91ff2e2a56144108101102a32f473b89fe9443323c76d8c3c918f475c1e189c328de1c3c485859906e2047c448c6950e7d123e2b685e523fe47f461591991479103604b840d14fa123c3bcc70f1216569c9aa92c6891f15b42f285bb0ef212f454c8b47198603fc76d97331879103653e848e87c3049404b860707c239740dc43e18b7610341f088912d1628044638a1b93861c3ca378fc10b321b64bbf8738940329c464e980f1a950f861e191d72c0e0d3459b8b5d0bca15b4618965707c212f45008bcf15de395c40b880f123d280650097f715fe2b4456f8a0d10320ecc04c81cd2aad280609483e31c5656144108815107e27fc5178a2114a6073412983b104da123413549ff81fe3aec5ed43e18ada17948eb834d0b76184446088c322a22054620847d07c227fc56c8a0093ff15b42dd85e50c22230c40a88c122a205ac0948e2b1dba0ddc1c0886709b627fc51d8ebb179527fe8cc8a2d1486286c0e685d705bf3b1c16f43e1a3fa2b6450189fd07c227fa620c8c3102a23048a88bcf2d0a6002618c9c31cea1b847568c2d828a) (ReplayFast.packedGroup 6 0x4448eb834d012e06ac06188c70fea15b43aa877919710b362df91d7069a129c4e183c31cba30c459b96072cae1fd42b682cd02521de46588c2f17b20f8cac28e85097a1be42eb89e90e6e5822166d1d7069a2b7457e82cd159e0ec407f8817039a21447fc82e314aa04623facb3918ba366c65a962f23f904de0d5813686ef0d7c3bc4137826e025c06181111b562a3c5468e5d0282341c6d08db7077a3d441b5834d1cba1d542b683bb167e2e9cb9b83df213236a47dd8821104a208c2608815108a203c42d8d7f02fa058c048806b01ce02f41bb8c6101a203544bf4377967e0f7c1f78a89302e07dc1c187732e560a6a09bc097018636ac1bb81368fe30d4c3bc4377951e2a3459f83df06ed04de04b80c3022204dc6d547798ef23b3209bcb3f1a0e2a345478cb91b6e04dc76d9819102631848a888eb096d1dee320882e8eab04ac0948b0a8b77270c4d284338c4210ca2abc9c30f9e4eec38584c78f0e24a43d996a4897b03fc0808cb288671c2c4f44431886210cc30f44b78e1e2a4219bc7832689044608880c3036250ea16fc2df1025044608880c3035650ea088c33702210dee1c58e14866f030c25b8337151a2cfc1bd88b71b7215b495188211b52228c49a437b9b720f9c1bbd71519710cdebe38db88223025c6d580c3866e069404b811101861f946fa87e50b762d948a28f12866f044406187e50b760cdc1bb856d0bca1f941fe86071afa2af445b8de92aa6205446191450c210dde2b685e5157a337c8a29198866f025c08880c30fca37d2061c09702220cdc1bb80c306f615b4a1f86d91d2a56244e186070aae22dc9fb86350e1627a40a084d31d163a1c3aa84c7097a5fac6c247558ada17942dd8f130c222d1c41b8b4e8aaf0dec2b685e5079e5624a6d89c30aae131c25e8d85168e330c60483d92dea04a41ae91512b0a21b408184891b823ba4634455786f615b42f2958929b616ec3038f130c222ba458288cd06ba1fd42448af71436050426987f086f750fc36c83cf2b12270c1fe85bb16b20f646e584bd0aae5a3c4b3870b13d2050469088b713260dea2abc5eb1f76184409388c1099734848a88a1b12dd030e1bb83370222025c4e195650f9e4eec71b870b018617942b6848509960f2431a87b70db21ecc494868a899716ec2658611097a2a646048cc318d20d7486344cb9186233440a87f5248a24ec51b84cb14b5030e3e7870b13862abc6e584850bce12f460b8eff01861af44f58dde86ef155c0d283768aaf0cdc08887dd0b76025c5628dfd0bca15b4b7485568b2b00ccb8145578c2246644618ce3102a22dcaa98dee86ef04441bb84bd2939132e1ae848886ef025c08887dd0b7637f47898b6c866f0cdc0d2809702221f8c26583768a6b454c24444cb897a596a244c3ab1d2d0dde2dd8dfb1e262daa19bc1110fc6025ca1995651bf615b42f287cf0df21f8c1fe85bb15865dac25e86112332230446188c519c2223c40a880f27fa5b64aa98ebb017a02446f68c2711a2528409080e729de5912176c7832de904961ae8ebc822304440d2810e8223044404b83370912049453b84cb0b760ddc2f2856d0c22230c40a88a305da3aec49a88b717e104962448111024a16ec04b8a751ac62fdc2f2856d0a69122619b8111021e049404b8489099629dc2dd8b732816175cb4b8d650bca184446188a3126a356a244c111024a35ca15ac2b52a1e12249b645359d7620544618754866f044409296de85bf22a48b042b59026155c40b413596ea2b12088c1ab021f0b7c0d88b27024a04d416f877b036250fc74a864b0d7a0f3c0b687a50b76025c2f5810f0de21acc3578111099635942b681290c223eec46088c307a60f8c8a888a9110e1f2c1d28edd0ee602f429a8595092602444ae87fb066e0ad462841119ac60444094856d0bd61e942dd86111f76230444a83d307c645448f183a5189e3b7419b916c821f04d416f877b036216ec04b810f099650fc36a8e950c960f3c0b6968b1aca04a47dd83d307c60f7c6288cf104aa27a438997ce821f049416f877b0362025c6b18e950ea616ec08880af12ba03e4094856d1f764a6c1f183df1ab2313c0878cee907f4984925477b85be04943bbc607036235f23aac1110c210b7e09a81250c0e1ddc16f81b886ef2fcc8dd8d4a85bf025c3aa82df06ee285c26585bb0ef617942b68611118620544518ad91d7624d4570477b95c646ec5a043778ef62d5a16fc0970eaa16ec2f58a2f0ada04a416f84cb0c223eec46188c506fe0ddc1ef8815107e213c40783c311c229a451b86c52c0e28a48eb8e5d069a296c136816105b65122470c5bb1d764914aa28a3a85bf025c3aa8a2f05be12f42f594f911c2397468748e191c228161a691d685bf04a42b685eb02d60f0c2dd86111f76230444a83770702281451a8a9908fa219c26d96071546475c72e8a270bae0d3452c81cd05bd28162dd86111186205450295451d7628ee45b8c0c945f025c3aa8a2f182e2abc8dd8dca945f17ac2dd8aad182a4b3475d88151186534c30847558b761d545ac85e50ada1dec26586111186228c51788b7142e24d45a74a2f8ada16ec2f28d448ef7315450a856d0bca16ec308919911862c0c45188b72af91d568eb834d0b7617ac3aa856d02521dec26586111f762304461837707c60f7c8a888151dba))) (q (q (ReplayFast.packedGroup 6 0x1dccb8849d1ad12327a4e3cb230362284a29ac0c10a6a2adc90183f50f4605b41e792ab287e3a54b8887590c964eac3ad93bf2916271c1564535997a06c45e78d3e867f0f541d5840305a621ba177c9f713a21b4c372875b125a27a2060ce01183a5544672833f05de53c429a80c119aa2adc62b83d51a51315e1fe94b51a150b4e0b482d2818353c45458d0502d20f541ab80c118ae100a685c40310de341e0b48d2905a6336262bc86f102a554c45b8da6867f339429a8daf18ae570406b88d107e655649dd838b067e0aaa66bc56f1b1d315eaa88ce50a6a0bbc6d794f118ae33561e4955898af2adc62b83d718fd315e66a86030bb605bc3d1840310de2054aa993bb0f9e379463e8c570f6a11fc8f042d381fe0ae416940c1951632dc0608d0501fe21dc15c8cd699cb0bbc7df4cd785a621ba66ac35d19b126ce1e489b32312010c8ec4cd187ea210c454829703ea5ad4a1c91d893ef453c4e889eb0ec21c4c4f4458f8946107c240801a85a32054b8081770b1e0b42170c2e10da61b94b2389b9139b1d744e642e18bb65b9c8a7964b0ec61c4c4fb42d3909e20540bd817705ba0b842c7826904ca0b4a666c0c90dfe4dcca269256926317c44984cbd948a55e454a4cb596f655e45d54cb39a5242646f94c7b991e426463d4cb198da55e46de4c8f98ea55e46e34c7d8da61b9449442ef983a55441778cb098f7310cabc8d0c85df32cc1d582ef196a05d46338c7d18f6336263ec3f90bfe31f464787d0996b06949d983fd296a100c4369151161932ce0d282ef27660eac29a8b3b1a0a0d5c201886d22a247fc2fa8d9c85df0bbc658c1a516c10bbe90182ee992f0e9414f834a98cf31fcabc8dd085df0f3c64b8e6707ea319ca1f8e9519b21b4c372875d05de0bec49489e900860d0a64bc5351b5d323e38987112c9618d437289cd2c8d31f61e785df0f0a1e2c4d9964726fa31ce372964a968715a4b9b459390da164cb514b0f961e2d0a586ce2b18e514d67008535161931ae1b78c55049d2c365b081a5161a2ada29ac3fd0a6a52d41ec8c1d1ba234a41d58b378bea257a29ad5510a6a0fd4700848719b22c3459b83c905822adc0b6877f13cd14d6aa883fd031e2394635853518f70fe46338ab70bfe54c42ef83cf140b26cc3e6453586ba0b3c59b8c1b18fa14d45024c739a3a52dc6e34a0582d634b4b218a0498d755449018c6787b237cc4fc8e2a98c30fc484b4c5da5aa0d2a62ac3cf0bbe5114bf84c47966e3802620c485028a2c0261fcd292caa379261ed7491a1928be5df8a2f1bc930b675485d7059e3ab49c786e1185930d61c88c2f87320b14ba94c2b879e3a54a428c159386242ca378599023d301650d8e0897b7004c54a4aff90264544b0146d9938627ac18886d915fe1eca4d1c9ff197d16ee29a91fc898f268c71d4145938616ec0a2878d098d281663e8c1b19ae28146934bd9932635325e7cc4d0b2e3532517c3ad145d2e6e1a78e5e92f30f3412a828522de0fe43d280db03ce2e6c389871129c216844bc4b75a7f224925aec4bf282d2d0e5228a3310922a525a0c3f523b24deca6087d0862f454418b4b379ba2165c63f4b1195ca264c5a14b07980a371c5838d0c961f2c3c73c899318c92c3e602859717a12c3660e894793263742332c255079a0fe400680e101aa1994b98916f135224b44a391e2961726e44e64b07ab0e3aea57fc929266d2bf643c85170f692bbe2f694708a7f46ac3e692e70cea315c3cc853f29312b8e1e4899e95c305048184adf8cde1ce256ec16927be2b6626d8e44909312fc2fa884895a30e0c14d4acf8b9a148a548c6dd0e8129e61eb8a78951f17ec1fa8e43235624843c3878d0e0e1d04af281c4951b1be49ea4a7d8e0e24a253cc355080529664948e4294ab1d743d94887910e1112529d0af23d21d02521d22f07e20804a408e150e120e641c5811f069528d63d99188945f57841ad916494535dfc3a04a278132556c75d4a0587ae0d3c15c952d091127feba48eba9327172436280991d764f5c73f453187f61f3c9dd816f2a7653841458530927724a43e8493585820c22493c5c92db123aeaa695d091c3095410182a52c4218b23dec3cd0dce19143de48cd879a1b9c784477186ea1dc41b948c584aa0fc49f848958012001c84848878cee23c415780d5088d20de00380dc905f1be4bad433986724efa3fac4bd0222030c04b86070aae1cdc4e185df2b12046c0a08dab0ada1d543fa93f7134a341c3858d4306ae413c39f869506e51fd60618111097a1cdc08d9589012e36ac3aa89fe823750fc36c94db0bbe270c1e7816d0f4a0fd42dd958d02351cde06187370aaf06c425ec0c3026e16740618a8d0222030c04b87f50f9e1c2c41784bd0aae0f2416645578b7e36ac2b68d0702561fc465c44bd905e025c3fa811127761f3c383870b0186181c2ab87871b561ecc2b689eb0b06046425e9008905f04dc3fdc0c30e6d1fd609b90928e6f5eb46a1468b8ada129e0948778859b4eec3458798826f025c0d580c3059a2a342df8dab0ada2cfc09481371a0e0f7c64b4137812e030c6d58111026e06ac59f856d151a16fc2538e5d1971129e0948a050ef10b360618a8d012e044409b91d7069a030c0d584a70c0e0b340a08737116e4fdcbe187f50eaa410a3facb391a06249c6d247378b7e) (ReplayFast.packedGroup 6 0x214ca6480d725124e44366873c90a7207408488b71bca05a43d08df30bde136c62d8dd0863b04240e880c1063a3824166c3c90f9e131c38582cc863b042406081451c110b7639e875d121d07466b681090182074416e831d1a5222dc434460d8c1a2ada18ed3b3116e2d8470484c7156e2c343c1836485bb0744a5a831d05ba2d849d983ab1a524bd4a7e42dd8212030463f8e95287e1d8c3ae87b3121e0b74704431d90a652d408480c11d2a1d8c3ae8e0922ee4ecc244886d22a22c345b041d18372074408480c11d2a1d8c3ae8c7f07e2423c487861f063907460608109028a0742448c35b1d251d8636f89c329ae27ac1c3870b15be1f2a364c5d70f6a1cf43b0875b121d187e068948c83a32d844e88e08818b0e24bb240bf84a60ec4bd78a2716ee1b240e880c5017e187a42ac3b72f5d214e4e88b60909b53640544849a99e0f043e6410982123072306d2b306c9046e3c195b48213214c060811b2e260f0c0d58109036221242eb87b90ea622443068a57160232dcae48cdc8c1b183455b8dad109a21548a887f329fa3aec59d460d957618348c08dac9123175ca2e86cd07861ee418891d70e1622441b8484983625c4c0d588491c1221a655b836510264544a7e8b60909306c408c81ab2cc25c4c8eb88c7069a603455b95a902820edc1b288490fe60ae463f8aa104a60f7472c838490a70424694411b983a046c66c4849998e333cb328ed6823735b408d81091a520d7419f8ab68c1b2aec75d8db2823730740848c5502363364a5a836f136d0fa63878c1505bb21a4485411b99b20304084836f034a046c16e8e95287e1d843ad86cd038a1a54b2742dd98563a543a98e091ada2d846f28d29020653f4aec902c82370304084836f02363a54a1f87610eb61b340e2869518d657ec9a0873e8237030462a8109296a0dbc74a94852ae21a7ca7f858921790426060811b0786581cb2b860d183a33641e183e908120d340d89713076221240e682dd0bae51743dc864b0d9a1d4c3ad85c10212243c15780e3258a269c42980ff05c621543f98ebb1b5d214e5458a9509762a0216ec849039a0ec41e183e908120d340d8971315422adc1b28819102e210442882dd05c60e0c3a9971b0d7a09cc04c8dae90930f0cb038bbe8c1b030408d83c303565c4cb039657036218345f08bd115ca300451985c915fe3b32306c1b12e2606ac3068c3314ae2c044d18cb68c1b0f0c1f48409069a06c4b8983b1109207344fb85d70db251743dc86bd0ea6286c07f82e310a6215442087f31d76183462f4a1b8356291455d8bdb142527de08c89f690930f0cb0381b12e2606ac5bd8ad51092204c8a891fd1755046e08d8c1c93ef2a84b3f411b99b2046c1ba94f513ee2efc7498ab727965e6a4fbc11b18aa53d41ba89f68db3270c21986d893ef33644dbce93177d046e08d8d6c8b1f0f9c50d411b8b1e030408d8201136e1e844fb80d7195248bc70a94c90e120e2cb0f8c1d29ae259c66c8ab71ba236bc6f98add1bc9286e8a8890116ee56d405e8121290253a463049b7936e046a4fbc1b90b1f046c0608a1b034a2d8c4db8cd90bbe2d842fb89f90b1d26de60280c08b1f06640cb80bd0242290a168c0a90b1d0a6636689668237583c4fb811b1ada06e41f980c129e20f6c63f8cd9183a2adc129848902d2558472f886d10de17146d7884305a2379436f8091299e476c6e88481083e1c1449b89b7053127de0d28b61023631fc60e89d18026374208dc0c11c12270c08d843303724eec3c389290f665ff2060c0c11c01271e3ac8fc491cb0d4c69442d398ca07dc5d5426f990634ac0fb8bc2818303040d582d2818330745b082d311ca09bc06081b11a522adca7e8821102a4d1445b8de48183030470448e584de0b4c0608e0919b206c4b2483b11a522adc1a994fd1a0e2082137c2d31cba09ba1b2d3451d76369a137c2d3018209bc6338cd91c1258141e1965706ca47c436988e512ce2efc6e881cd0df642143368947a1021ccc83e48e582322a844e8484997463aec512426f83620b4a060cc1d16c20b4c0d880c10bfe3e941b240c1818209bc16988b703620f24a4181411092176c8f896090da61b9455b85830eba2694472892d260a5694157904301c6378cb3c8cd691cb31ec19b8cb090930b4c0d883659b5e251c55b426f81820b4c1b291d684db004400396be8183307413780c104da33646b68b610bb658243a98ed903622adc6948cb31042213c6d6426d99b209bc2ed83b1109223941e1945d2c12581c35e87532cae271c56a80ff06be0734171885310aa21043f9826d268a094c5a582ef15e5271e2ed96090ea6517435e83c32c0e3b640ba80ff138e0bbc08c89d1acfe2efa4e3c0ff0762323c65a835f039a0b8c426885322a22104715837f04d92126169853583622ada169c0c11ad909be60e80c10a6a271c137884907de27444fb82d306a63412169c3b713ee367468285f507be47fc169882093ef17244c98b071a1a17fc1ef812728da50a2137c26f138d27465888b3a938f32dc4c98cbe84df030442483c32c0e36bc3628ebb0132264c40c8bab108209ba424cbd91a7d14d606089c713a214d44248a731516299c1f78b0f152a17d429d8773260a1f34388859928ba5a0cb0448498182271c29a89d1036234fc67692ab1a9a21242fa8c4d0a76)) (q (ReplayFast.packedGroup 6 0x322a4edc7e31911274605983c527761f3c33a9770936f0764a6f49a3ae6a4fd43a082590cda1c7a40dc9a3034a12f440d83fd13630f2447248738fc22af240dc81b1c2121ae1fe8d7c908710544b0481b90361f8c3e7870b0c060fec1fe873701661b8ca6f840f261a539c3a093af1bf657741b98bc70d4a11c469894ef0ada3c3a40dc7370fc6309c40d87e3136237ec2b682532cb6179c9dd87730f9e1be41eb85bf108621ac6f6955309b6204c40a8cd110de0d34244486ba7761f3c383841d1251210e2b685e707ae34c4a77812b091221b44398843115221ac92b8539095618424d8c7cf0e161c1c9dd83fb034a261c7128785158653bc36d85bf091221bc40a95532db237b449bc0910909248e36d8740914f00442088f9100fa229a207c3c527ea095c371853501664c34a7594df0c060fec20789b912464e2c49b896108ca5d02097c12f1f21261e1fd94c929ee261c3c781390dd20d9c99f49918c061e940b791cb090211fc20e89b9083e26424d1d43307fa2dcc1e494d711d52656bf18dda83472584073950d034524de49187bb0ac613b44b049178fc63382475c4bd2b120442472d55929ae2dca470c5bf0b722a92466c7e31585231e95f8eba8e071f8c64347018b72329215ed3ad29bd0aee3878e18817f17dc3d083e304a60ec475d881322a2240443195b5056e0af415d8121068a1dcc3e187030e0202fa462ce37284920de37093ba8e73172cab046e18f1a1e1c319c795090918361f194028b33513c9e287388a630df4aed4485a3b6107448b43f787124cca0a3c00b000e051a1f9c05d23a6037a16ecf7f2266115c7b9428b801220da060c07900ea006a01ac0c12c3a00d2084ccd71be502d6076922c806b03041e687a3006a02d40b7810904aa4f7406b83f7132a4ddca3982ab01b602ac31686790406018c4ed942d11d61664b734109816a06ac08441d1ad2218cc7f681511e4d04260e880c1016a069401a83cd0f4653d4a9d88b705161b842428ead1d5255342cd85990a6a0b741b997e5021214c41f98393051202843dd80f70c5a2584072873d0e825d8499543f382de516c1f982570f7514c62988d2887e703dc4b081a282134e7c9038285050e0e4c08442dd8a6a442412b82dd07e514d6055928687e7095c1f985990b3624dcbd180d303450b761f9939f050e02ac49b82dc8a631e5cae5858310a6444a16ec2c105f6045c9bd853506810746060803503b202d40b783cd2a760a2c3708ead1876539c717875d299607440e2428b806a030405a85312ac5074634a80e52e721cfa084c0e1034502d601a80c1079a1e8c05a810904aa56441f5915e821300d408480b5051603040e888b7036234a45b08dd3024e47fc4108823102a216c63f8bbf156e3794b3b8a88851703040e888b72a760f348eb83ef15f653440a2950b2a2e5fbc2c18853214a2efa0e8c3cd03b20dac20496e527d20e4c3ae916313b60394a9a9426816b030401a80b504aa07440dc420baa761b8416e8eac83a302bc2ef8e9522c6597205ac0b50371031e1c980c6816b02d408483732b5e03042ef8ea916c2558c06081091d2a00d4a1f85df2a921b54a9d81d1264e40f41c98e250281041e33a81c4816b030401a810903720764057895d016a50fc74a8107264e1b544f78635246a01cc105942683a303043708109024e0a2a084c0350182074472e81088a6b004499c41d18f4600348ae80d5216d042608481b9006a0304ab186e1015e257410397a11d2905162d085a9140a2cb2084c035028a074201ac0350356336429a88e5006a04241f580c104aa06c455b8d29057236bc5b085c92c0259d229ac1090182003406a80d1216e231400d8255079a18b414181db27590a2e621828b1625042601a8109118e336406088cd11ca31fc29a955f018206ac70487a11cea16dc37083cd11c20ae430648e18b6e2c4c61e8ecc919b39d42cc83cd0dc25eec75697ff07de4872084c0c1006a0f3408488c70dc239dc75697bb271e1c7c9ad48c7806a06ac0e84869800e0452084c0c1006a06ac61881d0806b030408488691dde06e4a358e6b006a52a412a83cd02de4f7406b83f7132a1c2415593a311c223349154869aac621a408483f9018209541e687a30372035c30189b090d30424ab180c1015e257412a93270072483c0f8816d079a39f41fc97ce8c1b03fc1d981692bb605ec0e588132bae0a12084cd6d021233621b2c0e105110a2e6938d050b2e3432084c10901820a2ca6d8ead1d521d4c2eb8c3f156d0a2e084836f06ba03041b2860d2aa22d84a0585d70182046455081b90516160c8088853a97e378a306cd8306cb06940e8c1d116c104266b6810906ca183466c83db18fe1efc06086e1079a3ab475497bb156e175c07f8a2f02324e3c9a38dd10e3e1624a7f87052051183630681090182214c6208cdc90a704247048c2d018118360848d8306cb536c06041099ada04240e8cc471b5d04266d78cd918fe2d841eb81a52b262ada060c0c102120f24a6b81d118390c766e991fe83a304240e888b7035639740d8831d16c21834694431d8212030418e84c71c110c7608481d1036239740d588b716c22adc1b28783196507460e88d6c859b051416641d183a20c741ed8853296a36bc0d28e5f156d214e18e81d102120f2406087a3034a44246d78ab71d76) (ReplayFast.packedGroup 6 0x542c2698b172d0e2b5a2efc8b70a4a0504269882e8b73177c0e782cd0216181c3fa89b313b6181c0dc83d70d6638ac41088a30fc61fd4a79856d078e585c07c8e9106c253bc6f68bc70e020f5c71588230fde04a43f18c271bda16e4b36965b1e2612a474249b3936628bc3fa49b38d660f8c3fa94f31366356c2b681292d9e3eec71588230fde20840b585e509b659b4ba684a51aa126cea798d788d672b7c3fa45dfadbe2dcc085860703720f240e7810b02da177c1898e95287e1d8c3ae8afb07ea3d1496786b312ba27a417d89b295f7149445b8a31828228c2519c0c30b3928c6292892b825220be303968f0b06410a189cb650fca2c9a17fd28901cd0ace3038de31bc22c3469141cf8566073c17f82cd021613745ac8e5d028222fc72e83ef1446542c690831317710ace17f81cf056620bc495882f0fbe37ea087c487021d20be0d8961d09790ace08582ff0566121c1fe810e8567042c16682ff039e2d64159892b0fbe20bc60c492b925637da417d5790fbe3732159cdab116e176cb04875303620acc60b86071bc620bc57d8ddc905f55e46e542b3955a28c4abc8a92839f0bfc41781b1059a0acc72e8a33039d1f5669987d51a61073e04b971315fe073c57685bf08220274bdf8b3b2f89073e04b9713039d2cee2f591fd09823b7a0e7caed12a6073c4108815268a2c3e6f687d51bdd25662f58b0f0fbe2af44ac8d2c961f2b0c6988b0d820217ac09391952b090ace166809703620ef41598b0f161a2c462b994610fb237a2587c9ef161b22dc28549ef877a142c09a85db13de1ee43a98afb161a55e46f44b0d9b7e1f646e24afb82024d1440b88a50a010ace04b81b107de17fc7d2920328ae1f34159878b08fe1abc0e78821102a2bec500ca0115792bee2df8afb2f72476c04880b32e025fea0e7c5eb23fa073a57dd3452a1e5fec04897708ab7156c38286ff16d1156e2ad8b48905f0bfc0858097105e5c4c9798a33812e17fc8fa97e90db6191c3a0482fa702025c2ed8ed92fb5156e37e8b4485ff0bfc061855b05fe36aa2adc2ff012d0c5e8c8855a85ff0bfc41783170fc653cc6fd43179aca0bfe57d882f059a0bfca798607284a2c3451987e314722334613976b04a616fca798607284a480c3f18d310bfe0f8c0648e85062e1be4409886d23561f24bad91492db212241c883870f0a1e5407c8091069a1214a5e4a33a9e65dac2f591fd1042454440a88c114652c361e293f501664c340634a33a9e658fc51984111a7213042bb8610960f5e4439f430f84a6512a17fd4f30c0e509417f92031cf65dac8fe915110da0c3c3f18c2729de1222187d4f319e22fe4b67969923fa45444608825108a209c0648253078e53cc1f185eb02d618442608e6701f235e43cf83b9070a34e4093958506b20c3c5cb829b0d3e55da57fc3c50dc6268a57dc82f02162b7ea798a7295bb0e4c1c393f494e72c9c3f18b6a948716f42df8a18945f181c4ed45ab8e3e19b43a042ff8bfe1e941e38e67016205b4a7586e327ea537c9868f1713720e4c17f85ab26961c2c3e849398b7a24e24edce7b037120be166810b105e37d44e8c7e51ac920be4e88b65012e181c6be83c916e6176cb0e91f10da6375461189a5105e3a124e8c6071afa1f9459389d1254a16724e8d61d17f255e46a849918166539a38cc3f50e321f2a166c2cd186d261e26d81290ae616e42f5816b098a18447dd88c111860e048a888a910ca28bc76e44ddae26155a166c10b09ba0b3472e81b1097a5c4c57b85eb149216fc6448c69188a049c1ef9717020231c420897d518b213047dd42cda4fe539445b81b1149212f42df961d0bb63b64b048753130e31c463c82cd18d1261e6378bd318ee544c9a244dd930e137462849878fea53cc381c9db18a1042e0d5810b0e0631424a6c62b2bbd23ae3ef8ce0821706ac08587031945239667187d919bd229e67187d519c11fde217911a881f1a449a490a685fb0924bc3966a82172394381810a834712a429c410b834a12f408581a313a10b3626288ea8347069425e80b30356180c1fd82cd29be103c9d781d903ca068cb4588a72ed633c49dd85e70ee61fda085c1a5097a06ac303810b05fa034c0d284bd129a04be09780a9106d25360d284bd059a06ac4c3968b2c665dac3e793bb0bce1c1c4948a33102a230c30884c1082634e2085c1a5097a06ac303810b05fb33546be410b9196069425e81ab0c061e940b78607059a5dac53b8cf10f9e4eec2df8bfb0e0e1c2c3b98add0baa264452193550f3225b43a3894d01f20bf4179810b022605ec53988130242543442b9231048e2e5a56ed3bb0ee61f3c38385e7034a06ac25e83fb2d322b7471287f79ab628cc6b284db0fed2b760d281ab14ee16fc36d85e71466205446186110982255c69c42df85be5512539c8d112c33e444b04a5f88224f8a522c3bb2e6d290e33a83fb02de551a519cd5b1af2392c53b4a2f895e59b2514c7052fe9286e37f8d5291cb297c1e481ab11ca04424fbc5b1278527be1e4961d29ae2422475c10125351c0e38189ef0fc623ac0618cba93df27bc38189f70fca337c502d3bb0bb6439c3b086df0e8e28a43b749f78e06245a4f7c7030fba338a40dd38b29bd034e06995c28e071c0c0d284bc8e07206c4f789f719aa1f9438149f793de0b344ed49ef8fba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194a5f7c5f52d751f7e3ef8d6e861f0f741874bdb8b8a550a4abc6db12ad2816a798a0490a75a3c4294b0b8c4a2c2a5ecc2bd1d4525162e1894492d71cd44b54bd1ad4e53fa5b9cb732ac52bee1ec8afa900b02ac4024145871a0512498c5eb126110ce3148432979f0b3461942ff859e0bfa0e7c2cf039d030e24380c296c70fc48d749f1843a5e923bdc17113e1067e3d3819e805300a43bd4b51a5ee41f257cc55b15f12d2eb4d90e496330f7c64a4b118bca17ac59045678ace37a2587c6f91d092bee1f383e318a5297e158820f2915291666184c119591fde26087f68cf719ec9834a3da082435c29490c893ef419c89b85292249051e0a3800f236a02ea35dd48b0d75279e2d989f692b31af401f832092a30f5458c4191832212bc299492b8a0e0c82460c05d2b411ebe2f598028eff05cc67945bd8a2e2bea0d1c5bd0b7e2b0a05bc1a3016e0f1416782ff04aa181c31a961d27ea35f231ac7f51465068e05b82cf05fe0facac881a30e6e4bfc25e45738f4a0fe406d83c5016615cc42393648ae70f1412a80b309022014144973116c6006a0d1c3c504aa0facac880b3108e5ec205bc2110fea084416782ff016e53cc0d185732d86297a2b9d4f308225efa0d1d7bd2d865a3a05bc21129e60b3c17f86070ae602dc1ec83fd0fc65094b61890b2ed637ec3b981292a6638cc6f6858b1f7613042088d96816f068c73d81a3016e0844a7982cf05fe181c0d894252c2e1c3ca3784810162256ca67873f01aa507c159c47501cd068e31a8607034606e42b9821129e60b3c17f87011cba0acc3d7812911821dfc3ea48c185660ef48d9834d1cba1c044d58823101e058c3bf94f304521e5c03796ad13b602723d7c8bf0eff242ca0093550cde104435242b3877a46cc1a68e5d0e0253ccb61841104521f5404e8127135601bca9b41a38ae60844a7986350c0e0acc0dc86070a4a160c2b98129042253cc31a82cf05fe0ef48d98e5d069a05043bf94010e1e242c82f974720d61dcc83688c10f5e28f409485eb07be26aca99882303463702460c129118229a468d8b4b17dd230609485eb07be26aca9988231b86068e3f781a28567084416782ff0c0e0acca1296c31ac90ace2f58211059e0bfc1de83eb236639741a6877f2d862abc1598ddf12ca3482159cd2307be0aca3bfcaed12a62c3c4a887d48ae70844a798635059e0bfc9798a7314460ef48d98e5d03620d3497996c312164d545ac94010cde1a942088573169e285c2698a448ae72d445758a1916320edc76b4271841e1ba2108c2110e6e084416782ff0792044413882c107f205143bf89e7097909c61088111012e0b3c17f84bd13ce4aacac04211859e0bfc10882710ae615dcbdc84112f9509c645b968f05c22c42108c635059e0bfc303821104e24e046be83bd07d61c042048e5d2f6a0d345e981271356208c407816300de5f2a138c2cf05fe0f248f885db0da626942408271036202c45b997f30e26035494042718792084445b91f113de0b3c17f83c923e2176c1088607116e16243dc863503721c044ea83eb08120be43d186bd007e0ba41d282fb069a2f4435383c923e2176c3dc875d0c0e22dc2c48b490c6a0b3c17f82e12fb6242409a85eb0b7e0edc4608bcf0c2242947ae806f234a0a740218feb1b09084620882110c6a0b3c17f8607270235f4bdc83bd07d606c44ea8958842309c403c82cf05fe120403a94d501ca030403586350c0e0f242ed87b92fe606e41f5840913aa0d3417d8bd92a4e0844bed892b1c812f6631a82cf05fe0b84a2f97db0242058c4059151135656d46994271859e0bfc240860704e206c40588d7d2fe6035407342718c6a0b3c17f860703720ef41f589d504e24e04bdc895992b20f7c5e9cd2d0fbe34c2138c2cf05fe181c31a81b907d60ef420485db0f720bec138858317a3549c0e84271859e0bfc303863503720fac1de87a323e21af401f84090bb61ee417483a505f60d344ea82e12fb6242409a85eb0b7e23041388610974712840734271876e16fc128827101222e8ca2f81212e6e37042628de884e30edc1389700979f5f6c5d99737024e2e3a460c8c11186454440a89ab268a34625d5c1411f2108461f583bd0812176c3dc8f0516921d7417482fb0b4624b407b821101522e8e24080c101ce035420a801a8903096c06884810146023a5b1c0d5185d084606a8210937717944dd4b4b876e5cda5a4c6210c4631ca108d3e5055e0844a4546b3815a1aca586c6c11cfd2bfe190874095f73a8c28c830695bf464c8534a3188aa449a517c59b283527be018941e93b7269c3ca8957198926ce01793949363417c297911a905f1a5c34e81c48c6b06ac31a4701877a4ea231ac7010fea0b3c17f870101ae181c46283c90dbe55bc3b1875d121e4df4157873b0ce618d2380c6070e0235f2402c255078a2012380c1a5136212f2359c03101cd177e12d91728b733fcc79f42ff8b7239740e782cd021616e417f87370a4a05042ef81290ada181c359852514611ace82185578822161a17fc10b039e0b342dc85df116e137417f8111039e15b416681b113dd0bfe2928607116e160c0a085df0aae1e8c1de85db23e25874b0486d307de15b40948e8907c638ac411880f077a3d441a682e902c60e9403592cf05fd177e72e85250282177c97983ef1446) (q (ReplayFast.packedGroup 6 0x13048eb834d094e2d92260c5250c0e160c2b382cf0dee5ee407f902b0eae38321bdc105021e2af2015c10b020a043c2f2856d00561f946a884c114ed00ae3038d7d1466587455e8c2306f634b41778dd50c0e35f41fc85e50ace0bfc2ce85db1bd255cc3a987b50f721b9463e91e30f9a24b42d1802a85ff16fc463415f963a264c56d410b820a043c0af82ff021604d447285bf0ff61f6438c8c8a8ff7042c082810f026a0bfc472815f0b7e321438ccedb03565f6a085c2ff02be0414087810b0ff60f0c0d58719059a12f4b0e91f118fa4c1437c88eb17ca330cabc8b0491d72c0c5f18e8519811c66087810502be042c3fd81ab0786581c38c85bf11d6245c2b68edb02520ddc5bf49178bca15b48cc84c5168d23ae087810502be042c3fd852503560f0cb0387190b7e4b345b28edb02520ddc5be47fb82be0bfc082810f140249fc46185bf1db66052085c2ff020a043c3fd82cd0216230c25e961d19be32545828be519860f7c66648c391d6337a3fdc15f020a043c0d587fb0b7e0dec58b8edb18891fee2818719949212f4b0e8a99142e2af4abc8a368a072f4c500837b8b7e0dea0afc10f02be1f9453b82ff0bca15b46519199098a3542260c4c52331057e082810f02be2af42df82ff190a337c1eb956086f715b438c41a387125bfa0afcd73020b043c082815f2e2612f20afc15f020a043c0d183bf04aa4fd425e41a382be0414087856d03462bb42df80b7114e3b3407f87191026205c3ea9151101e06ac97981291dba247c1bb80bd069a08a41bd91b2834712f42b68e3712161c3c3b9873f0e7a02dc33787950f0e130452d8b05025216fc05b8c9513560f7c41081a31f7513062b685e50a0604a429d8a691a2216fc8cc837709822e3c34f8cfc82bf041408782ff02be12f4308c3bf18024fd405986e329be2e1c12c94cf0e8210248fc897882bf041417f810f0ada12f40d5815f14b60b3458285bf07c604a47dd8e2b1042068e40a861082bf041417f87fb0252043c25e97130ada17940d188c31492466476680ff06ee1de4409881716fe0d348a8880f032a057c63480bd00d613040738c59015a255c34f92329187041408784bd2e26068c2b683e31db638ac561882111462a644a28b3b154a104454147fb821e041425e97130ada06ac5218a171d9a205c45285e523322d1c2608b6b166625142088b4e8c232f94522934508223322281c56d1486285c38c8b16820b043c3fd810529e612f2082c7fb0a06043c08287dd158a338c30885d71d523ae425e949306ba1b7c40a886f09121b246454611820a043c28187dd158a16fc67187fb0bca14946f796c52c6255cc40a87531186184487387dd2dd250ea082c7fb0a06043c2f2856d14ee041425e858d8b1a104469c46538fe2326a2c6c5d71d523ae42c6943b0ca613046a846538bae1b7c3da875b0b7e3aa475c86111186205439e87412e0219b449b458d8b7e5c7227fc6531af504163fd810f0a4a04142ed86df0f6a1d4cb4b8d5b14ee136c27f41058ff6140c08785252d2e356c26d8a77020a3ae4756875309ff13fc6514105821e140c53b81691ab6136c2929697287658cc2f28d7b0f42328c08293df1026205c43388a50b191fee303850328491fc607f810314dd1dde48b8ca28a371e5439e45038a06043c92f4503821e140c30384bd140a06e2281c5030fc6043c2f288cd14e6068c2b684bd1c6e1f3c08587072ed6466438c84c10eee34c2281c10f0a36140c25e451b821e146c2df85e50ada29cc25e8e370f9e042c383976b23321c642608cf10eef1fec4ab87ec8e3304ac3f8451b940e12f450288cc8a07281459342118a064eea087c1b10eee181c5b982112b12043c17f8777287e3a541e785250c0e286c73386d30626146c2b6812915f231f438c852129091d2e3a58af519325ccc6744af595ea5ccc5eb957919412bd6696957917d1286e519877784223acc3fa456b8e161cfa108c7770c0e34d408781b1042206943818a7307c615ac17f8e2b22a221b450d87e310ee338250dca7307c638ac41088a30822328ca5296cf2c9a356a2b5c1a5036229cc08785250c0e0bfc2c393e302522be4219976b088a15ac3fdcd390fc6365a3a5c2cd2e6630e2108c1b10ff5043e29281b1034a286c57a83cf07d2043c3f2874b2c3a399c1088313259a03e4bb68cde8e970fa40d88a32821f286c57a83e9287e3a5432583cf07f21e940d281b102da1494303810f2c3a399c3698211062615b428d812915f20bbc49489e90ede3c2c3e6874b24e6325a57cc1412a060dbc827410f87d206940d8810f0b390fa61e783e895eb06c4b6f8af50fc6286c0d281b10bca242c3b98a7307b21fd405b9533016233846f6853b0dc234c257ac1b12dbe286c0d281b10bca242c387877314e61fd405b8ca30e7a14ec32686cf13d233c250dc1b10c0e509408881b10c0e3acc5b944b7817a12da2adc55b15f22bd2332ca291435067e33283f9079a09540a291890f724d940cf86e72c8256948ab4c05aa621c4471245e98bce17a46ed4c01afc20af24bcc6e30b565cd23fbc6e329be2f6405993628bab1e941fc880501b625e48a586bd0dce30d401f915a8ad715ac3fb41e583ca3a8a207c21d081d0b462ea82d097f70fc4a3448c5918a35f2513c3b7144d2bf62eb8afc919b233453b46538a4a) (ReplayFast.packedGroup 6 0x81415542bd833e030c0d88aed2926204c8a897d903564bcc8fe97c484531e843cf8e12833f030c09b819f039f515c04b97e903971a6c491419f818606c40158aaf026e524c409915105c2179c0cf8d2103560da41668efb12dd067e8ff81ab16b104de04e80c3016e04dc0ccc8a72e26025c0874137816e02745c280c3013a04dc20680b7021e5b0c90183b4826f027405b810f24060dc2087c02b19a50276061809d021e0664b8c8111036258741af8135121204dc2df8ecb067d0666087819f23ae030a087c09d033e030c28597b504d60ddc1f785ff17a61f3415c83510f161e1404b81b1140216fcaed8ecb03965fec36b93e8813b030c26e80c3033e06c4167802b021e22fc1148aed012e0d7ca4980ff057a2f6440b8953101e073483e8ffb0c1e0464208816500de0272087c02b03320dec06181ab03322b5c2f58baf036200ac1cc810f29265b0c409915123fa26ac62241998186067c20681b1035600ac1d89203059a2abc49c89bb039e07349018dfb129e0d7c40995db22a20df44b784b703310ec6061819f081a06c40d582cf07320ec4b6183b5a8ae4e64bf48647081d0ec62df802b039e3b2c690439981860fbc0158a9914d22abc50b85e72a5214ea0cfc2cf00560d340cf8371026e5c641bdd203177104de0618377078604dc08881b12c3a176c09a89090f720ecca4980ff039a1d4c9e6413786ee030c90181b1062604dca4980ff2c3a176c40b81cf2c1221443a9812286ef142c901826a867f34cc3ec8d2c864f00ac690431380562aba135c02b07c1067e1a682cf0186067c04b837103625c4c15e8bd90356480c576895304524bcc2df83b3039a524c07f95db0bd641f44098819102e0e0c1be860f22a22104407819902ca02f403580e7012209aa17fd5390b69067e061802b033e22fc177d7130221067e06182cf0f4a0fbc0cf890b0e1e2cb41b884330f0e0c9c20393350e7a190c39f419f818606c401581ab155e067c16682e1126647f2170c02b1b950b360158b588417038c02441cf8056305a0cfc02b18f106467f590d682470ec40e6835f05c5043e5dd8ad31d8a2e22061c60701862dcca12810f0fba18d4a79961d1d66535c8738ce31d722f9c562838b0ea617a41ae949301fe204c40b881522a221444378dad2ca60b8c2448d3306fa07346458bc91c2a02f406b819916d9043e08780c30c0e2dcca12819f28863acc53b858d082215dc69c410f8186181c5b99425033e3acc53b94f31946524c40b88a501fe439c3a98d5b2d321402061c02b0c0e030c6be810f0fca37d40918191039e337a0c8c10f01861f943038d7d02465874611802b1bea480c696834f03220cfc55e41918186043c3f2802b1bea480c696834f0572181c6be81232c3a308c1d581a5079e3a541898e670ea617acab691fe821f181c0618d7d0056043c0c881231946073e17081ce832300ac061810f2406064410583130bd633c453b893323fd082e0c88607018635f409185db059e00ac08792030bfe05bc9dd83fb06de540c105840b02325a643f890110a7e152c4da420b8dca1b4c4dc41918246181c0618d7d2c3a0b3c015810f240617fc0d283cf287e02c41898e670dca1b4c2f580f912c626e4712855f07f215943a54123818628ca087c9d11ac5030e01580c30fc6048c08787f529e6535c502961d19a62c141c38cc317ca5b0c8d68b0f0599043e3bb810f1bf5048e061802b059e048c4e187f50ec2535c8738a052c3a3acc36f88e1070e1d4ca42884901220bbc6ef8b59182e2abcb8096550996204a091c0c3059e1f8c0158dfb2d86480c3818d31069e1cdc0918c27032229cc2dd965a8323030c01587e31bf60b3c9018d31069e1cdc0918c27034a0cfc4664123a9d62b7415e94df03ba3892061c02b0186064409184c71945048e64e81cf1c6e082ca7988b707d22c445f98d3d2d2e352c17f8a70818700ac09189c31aca030ca6b90e70dbe0e1c177c99d1c49048e167802b1aca5b0c901870319e20ae41ee819f024658fc1da88cd02d2540caed949303961fcca6f8bf904a60e143cf8d788247067c0158d65240633c4b6187030bfe1e940b681a514e617ac091853b1ab61dcc8e5971f0f9a5dac23d86f9070e2fbc733860f01f25cca0cfc02b018506463bb8d65021f5b0c0e7410baf2607341bf8a268187025c0614105ae925512061c0c31a7900ae303810f020a042c0158b73026a142c1f585bf078610240d5834d016e5f6c34588e48057042c082810f005606440cf81ab06ee02dc52d8b05198616fc2b684bd130e04a42628cc91f760bbc58c4377816e230a0cfc1910fca00ac05b8ca2832300ac08280b719bd05161dd879f025205a426d81012a8a5c5c409915111522bbc0c88edc8057042c1fc8525059e00ac0d5837b033e05142b68376833f0dec2df819f021600ac0d583f90a4a5a3c1bb91d7122e0d34253437b833e042c01581ab020a043c2f28a01142e2a641e184bd130e47c43698aa50b820bbc3898a691df24c120cfc10b005606ac16783f9020a14941bd84c1259a0ddc0a2c3c3028a475c2eb87b92312067c325875b125a4c1498882ad055e0e64a4580e3277e19bc1b88e8104950dde2df810b020a043c28193810252524c1bb88132f6a4544b0382011dba0e2caff44c186f616fc01581ab059e041408785670232))) (q (ReplayFast.packedGroup 6 0x50aa332c1cf0cca314a241cba715ae2ebc5e2859716fd09ae13581c48143507c21288752f1d023e12b80a1011e120cbaf4b9390d629d25c5d74b2de927ee1d689fa90d72e1c01a886a970f06cc55e4b298ba25bda58cc0350e4206ac6be45e9835a17a258ac7e11b2d17a601a85e90fc206ac4994ad38fb6366255cd0af2c3529f63ed8c8a8b2715a453e453b8bea14ea148c5f707ce54dc0cb4097824e025c2c9829094fb0d740818e909383229c0e682cc8ddf1884377495b92b63fd482981551e85256e4ad901502923db24adc14f02963cca2dcc95b0b72056c0ac8f2492b73ce482781571fdd0d4e094812b16290ce61ce804b060105b60b6895b01120b9a103c607128a03245e741e1836e07841a98a2483c30d347a883bd036e0b32086cab915a60d34170835d059a2c6401a8a810f3e04341e281d9040e4ceca6f87d5284a03e452b9463165205a490185eb08fa204c4c38aef22a25bd450094a10625043601a9425069a2b4c55c82e106ba0b3458c88a7021a0c4c9dd87cf14fa1a6c0f0824f24a6038c468410d85c22b4c1a68ab906ba0b3458c8d8305c200d454083af0f3e0b040b6810d078e0694189816b07b20d3c1fa8f4504a20ce41938b23240617ac4108987019223e414a87732a66280473d924914ae1d4c755433985821c3c1008e471cc2270419c82af051a55fa5c1c03503562dcc6be4b7d8956133a5b9d3bb16e61f3a5bdca810faa392c5004b738e0e26e45b4c6470c9a1d025b0c9870b0e0424b7e857696bf0b84512832729361e2a5a9c3c5074a5144bc480ab16a52ca68ac8b2896ab5a7c936464b8c9607dc5134b538712546259ed38b2e492cee4098b31a2a22c8a596c5f5032d2ca61f68a7296470c9c58ed1fd0bd52c6601a8d7c8e33192c8fe8718962711d490c4b1187ea24b4a23427187e21e441384b0f836e35ca4aac5f102522552015c02b29612a860158aa0821300ac08442d380560b4a137c02b04dd00d60158034960700ac91044cd8056133247ac02b11e92c060158cf695f300acb3e4af580565962579c02b29052bb601595d495cb00acb304add80565922361c02b0d852b56015961495a700aca5a4abb805654f255cc02b29e92ade01594c6956b00ac9bc4aab80563472552c02b15e52a560158c80899f00ac2674a8b8056380a540c02b1c0d29ce0158db094cf00ac55c4a57805636ba26bc02b09ad135601584d48af300ac2bc4a458056310a521c02b14cd28ce0158c92945300ac67d4a27805633b2512c02b1a5128860158d2a943700ac68b4a138056355a502c02b18d928060158de493a700ac6f349d18056304a4ddc02b1b8d26d60158b54935700ac555499d805635824c3c02b1be525e60158df092c700ac59849538056284a4a8c02b162525160158b00927300ac591493780562d7a499c02b1a6d248e0158be0923f00ac65b49178056331a485c02b199d24260158c9e91d700ac66d48e580563372470c02b17d523360158c1e918f00ac57248c380562fd245fc02b1835229e0158c1c90e700ac5c1484980562dea3fdc02b15a91fd60158b8a8fe700ac5c947eb80562f023f2c02b15751f8e0158a808fbb00ac54547d98056295a3eac02b156d1ebe0158bc28f3700ac512478b80562efa3bbc02b15291d2e0158dbc8e6f00ac686471980563532381c02b18e91a2e0158c648c9700ac626463580562ad2307c02b1c01181e0158cbe8bd700ac6e845e9805636422f3c02b1c0917960158db28bb700ac70545d7805638222e0c02b190516fe0158c208b3b00ac6c6458d8056364a2bbc02b1b1d15b60158caa845f3b3c1178e1c8acf1f845cb455f898a29da29fc7d71589142e2c093968a07365c3eb8d9889bb1b74b1d44cb90e62b0a262cac509831f5c56142058d7a1b7401f8204897b0954b1a916e896f0024003880501b9103e3c594e28817023c06042b5820217142b484db0be205ac15a42b1921e522c15843e98c8623ca1f0cb290fa62c921e7cd670fa6358a1e5c7a70f5207121dac3ad24ed0ece6cf8d3b0fc2368a1d8cb1b0fc22cf21ccc3ad13a504b60fb812d20610dee1fc93b886ef19243cd435babea1a9a1a8c38726990d3e0158035284909961328b52867f0f2c91a80a505050c9e0158c7e862700ac5b042ef85de0c4c3f087d71c1d0c4e6b987d31af50bbe7068e130fb635e2170c02b1ad90b360158cd885931f5c6f742bd8fc21f5c5b441cf9452073a15cc0b323f509ae188933684cb1f6c5a6420584aa0fc44d4890f04aa0fc44d4917f041e0b244888284839f313c37d8c48833f040c07f8aa883330f644a8413784aa0efc8c188472e5904d63c1894e82231e54251410f8ce60d1a04bc34f012d030e02b813e816f09943f5409d87520d6c74b4097875256aa015c02b018602dc0878097118623940d884bd1f4a17fc6694097821e030c04e80970a1604441e181b10bb6581c09a87b9067e0ecca4980ff0ea60ae41a995d2812f030c09b81991db2176c04b41998186027409b81ab0786581c0d882cd06262884193413781860fbc0d8810f04d60ddc50085ff17a6524c3e688130ee6215ca809814821f030c05b819f0332067c0618137016e073c087419f8186067c177819f018606c457694931026454415e80c3026e0fac0d587af25e626ac3ea960706d208041c4838b0682) (q (ReplayFast.packedGroup 6 0x14c685b8b528337454442b95f9017a066c2fa8776894f420c3d69086878730844994383875e0ee4461408d811a0e921b4c3df02d6218c128960086bf0fbc2ff94570f9a1be43b98b75179904d609a91fc86b74ffc2c642e3848a1a9a16ec2dd17d228c45f58f74840b129c5e341ed96721d54681402f836e00ba09bd33d210103461df94ca805f06ac0d882e301a2081409b8273005e27541ad81ed0faa2b943b985cb114e1e2c2eb8313138217dc1f3894f2bb65c544098383130e24049f087890f221f0c52b86f90a3507b612a8b81187607b21adc9d505990b8e06882bb84e61f7c30740d1840a04dc4ea81b101a22e043c587d5059a229c4e080ff05c641e2068c035005e0cc406881b104e614c43ea420586d208044ea83eb08122e041c58e1501c63a04123413793aa04dc166835f0f1504de0d58313069a04dcb0285d6826f080401782bb0f1a581c100907307163854588897d01c61a741ad40d1805e0fac1df8255177a45fc07080d10cea460cb988137040a23ca171c21d04c659ea139c035150100be0db8035005e2a020f6c40707d609542b6881117a907ae07f81011995048e2e88034805f06ac4ea81ed059a1f7c1e1894f1026454418985d707ce56d45bb8121017a07ac5be860f041e00bc1b4834d07860eec2e589d5059a03fc4a7881710a21e2c40c884105c605a41f8856d114e270409195db0ea61eb41c1933704e64f84158809114ae1b6c242456d841e0fc412a83bf216e26a4beb832883db0f0c01781ed0a63480c0d585cb06d20d344ea82cd0f160c4c4c389c10a625c52171c3c3005e06dc50089d50f562c0c37b817502320eec1b4834d07e204047388e731c96101c40b8851059a1e2cb0c82e3056e48344e044a797661d5c5c243c3836e07f21bed26100f907f60d887d483db09541df83f1187642dc4d4802f0f4a4c14b38892d01c25cc20f5c02f13aa515406a8b7c805f00bc4ea81b7006a07ac0f688eb19be1f4c98288e483db07ac0db8035035600bc4ea81ed170248141f881fd15162bd449b8af90b96253caed8813056e0df48a883451c5604844bc95b5299a179a0fec0ff240a0fc40fe8e8107861f4c3e597270b7d0f0e98287d30f5d07f63f588cd06be59ecb9341ed83d606dc01781b10c6a07b498287e483db06c40db80350fa6299a0f5c1b7006a06ac0178bfb041e083490283f1036227545c087cb081216641c483a707160d149f2812101c21cf435e81eb0a36129c3a981ed11d625143ec88e50b96207cada41ed806a18140f6879b0ae21f920f6c0ff03da176c3d7894f2302048a0f6c5710fd607b43fd41eb8c0a16240f587eb0f361fec3d781ed81fe374c1f3971683d70d7c0e68f9d211a1f9404c85e4805f0fc40d889d5170210240d581b707120f0c1a1834504020a9c090878b03fa07b4387802f0c0a07ac3b6856c8b1325143ec891f11ca046c75d456d8b120b340e68ffb01fe1f520f5c9d507e206c45c081ab036e10241e18389068a30e41a18201054e1e2c0fe81ed005e07ac2a8864d2ea507ae090870f0c0a07ac98c80e500f25c9c2b687d9123e181c04c84bb1f5907ae090870f0c0a07ac1af88eb0d96247a0f5c1210e1e07ac302c8cd146e231c49185bf236e0f9c95a41eb806e3e7a017c1eb24b600bc073458986be0b320f6c1b7035616240f581ed24c2480c8bc45898de61b0c61e8e8d263107f61f889d5187230ec5c0840907120d0c10082a703fa1c3c2408345071e0e340db81ab0b12181496e80e68c0b02b4054951101ea181495d458988220fc42048389068608044ea8c3918762e040fe8345078606dc0d58588917f42fc85c88f51f99162658186f7094e276c5e8858921d1129e9e8959f027d07f62048389068a0d0c1e181b7035606c475181fd117e480c8c982cd06be5c9c4668a37118e27442e580ff094e4064293900c917f22fcb9388eb19be1f4c47248bf919a22fc3e985be987b4304841822d21d930ee1f8940698730a7c9944b7d87e23172527cfab1f2e054478f47f18f462df2329c6530fe2293a619c5031a712b36125824f06622b32618c3730d2130be34a97cc985b30b482c90fb029e3dd2616cc2d209605447b24c2d82a6056c79d49178202245a615c6e525b530863eb858c91fb0d9c47e4c1f85c206cc53b4c1d82320dd48094c1b9bf627246f64ac987ae2b22515c7e11431287e50f87db14552f263ed8bc896df1f6c5b74c198fc236da392c3611ae51c8e391872522321cbc88b47258e461c9439491148e4b1c943914c15a09a3d9c0a891028acf159c5e34c1388062a5a53eca7d18912fd635a84a297d72fa42298f84969b4f54bc64041808212ac9978b4c97d30b74518845d08a23dda518c46108be28c25bec7a505dd0b7616e913308c6116488e459d8bd216725a6c45516f9100e91283ad080621b44379151102a554c5a68c6f23fa36fa5f3c7db15892b4e5698d948ccb11b493a41cf8cca073c6bb4b8f971e2e5a49ac3c512692f8e18482c106e52b1e3ed8ac697c3146405a4bd7a2e244025e9c4710d4d24ee1fa893a979f04a45384bc386c20d64678450b8a16471259cc755024e2ce25e0c2db19bd2e3e1b08357171d2b261ec8ac8977f29dc4aa8d6496cf0af45b34bbb8ca24a825d3cc690df6322a050d38b2b7602825bfcb650fc22daa43ad25d256e) (ReplayFast.packedGroup 6 0x104c328841b0c9a0e3c1ce81a108f2154c1978063043208cc12e8121233604f4184801501b204c40d8836e826347bc3d180bb1c72181206cc59f0c2d035e19791e70472065c23c818b0342153c2a98063097a086411991a104ba035c06c9263233604f400a81b3036e0dbc09880e726860a8c14e945107920bd48aa818d064223220c6c73b05dd04c695d80bb1e32422c24d91e122a903660d680d7865e479c11c819708f2062c0d0854f0aa6018c25e91a104ba035c20a92bb0642063409887bb01b2177a0c6c32f0316018c10c91a1233e466c0d785dd12ba0634203940526861cf46b541af835e50120c5c16f24c62e8206bc1a123ce08e40cb84790aa612f419780632342097406b81a5233e04f401a81b10316039c0c494d9212a126c18b418ba6860a8c14e83a5031653643bd86b1062d035e8f38239032e11e425e832f00c646841ad80e701ae22c40d7c29d035d0d6e01a81a123ce08e40cb84790a9e154c25e832f00c6468401b835b043604c458c80d70f7618b4307948d010e1c242da85e1082e1bd43a0435b865e018c8cf813d002a02ec12a81ae862f1cec6b541af8372101cb6383a4832f08e48f3835b032d06a6213973d0849065e8d2825d032e06a40d583c2835306840cb8601035215642cd861683530cbc03184bd032e068430081a9043209740fa8121069a1dcc0d7831f10b2205430b85b70ba21734766831706d630ca18bc17514a2456465741af865e33f20cbc1a9065e018c12e81a103ea04841a683170ee615542b6819716123404ada8821102a185c4e485d119f2392c67f4197869a0c7c42c885f102a209c0d783df2b6a065c2fa8d86835f185c2e885cd166a392c59741a9865e018c12e81a103ea04841a681a9062e1dcc2aa856d1286282454381af14c515b64b1858d145206be2fb938923fd06a60d0825d035e0f0c30081a9150e29ac0d486170ba21f5c54241af834e06ba25ec2390342479c19780632b5a19fc33e867905ba0c5c30084bd0ab106be0d787e2897b166c30b873f0b390f0e1e18272862f04f407a85590bf215da11cc1a123ce0cbc0318239233a562c9d083172dda169c2d485f90c02547c931919f233649bc1b88373006a188411c83eb077a036c1d292672d525a7c20881d30e76183c36192430e6643b2248d243081f1ccc39890ec862f018c11c92dd065e018c07a813d0342139411c93a10c4246748c391e72daa1eec240842a84bb068419780630bfe0c5c2078e5304b90c5e2ff806311960c5c07a813c86b7469416e425d83420ecc1ad832f00c606842ff83f90922498c8cd813d04ba4d0c8d5425d8f4a0fe406d80150bfe12f40dc96172d42039c12e81890ef512f62ff80e703663ef405d44918bfe0cbc1f7836b265a103c9d0435b83420d6c2ff832f07de4cb43d28063080e51943e69343053e1c44b31966913720e949318d8086b70cbc1b741a1a3264cc41ad849123ce068423c85e886b7479c0d08479092236541ad91e728020d6c19788cb02810d6e8f381a108f212441ad832f25f90d6e1ad8272892b1cfc30741a1a3ce0cbc03182392a1a541c8ce81412b1605c407a942f035a2c6401a860f27ba1cec1d081d303420c82248d1e7065e113c16e823923990afe10e8ea3057d0ece0d68b82876306744b04379a612158a1aad1fd0e6d079e36e81e70ece4902142c0612385080e1648dec8337337c70687571bd1023ea0785730baa0fe440287a501b6452c8cb871126ce066c0db808f0333132c53b408f833606dc2ea8573281e0a141d98285033606dc40287a507f2036c8a58255055617542b983c5281e023c298806311a230ec1019197097a02442e483791af22ec40cc8d13075a0d544f94379850a066c0db940f1baa1f846a84285833606dc40287a507f2036c8a58255055617542b983c5281e023c2988c3b2a9e080c8cb84bd01221c4c1bc85f50762172c248847d1732204c40c915111162c3424a86bd050a079c35194e106e647fc3558b8c892b172c5cc881911161252248c573033606dc12a87a507f217541e2940f100a036c8a5808f0a6230ec8cb84bd01220de41d8849119ce17d45cc96a3102512463f08db487630de42fa819b036e20143d283f901b6452c12a82ab0baa15cc1e2940f011e14c403188d11876080c6bc8199075a0ec45d48d0906aa257a1d8c3790baa066c0db8d790bea0fe412a88050f4a036c8a58573078a503c04785311876465c25e80910b92249c409881922a2222c1d891ff1a5d0ec623e85d507f220143d280db229615cc1e2940f232e12f404884bf09210de640287a507f2036c8a58255055617542b983c5281e023c298806311a22dac0cd81b7100a1e941fc80db2296095415585d50ae60f14a07808f0a62018c46883b1281e15cc1e285d507f220143d280db2296465c25e809104aa0aac047853100c623445b285cb0d8239fc446881d1731066e40287a507f2036c8a58255055617542b983c5281e023c298806311a230ec8cb84bd012207d40cd8d7d2b220d342f583130bea28940bec3df024e47fc4108823102a216c5cc831b14e60de42e4817c8337503c30788050f4a0fe406d914b04aa0aac2ea8573078a023c298806311a230ec1019197097a024438893670eee1f74533879b1486254c2e386c107be198473f9365110a0adc55d81270335)))) (q (q (ReplayFast.packedGroup 6 0x318a0f4cde902022e4a0edc01500220372055c035079a02acb0e82590ca2145caa086770eaa10aa055c1e90156039c33b83cd02461ee4290968c815700d40f481ad079a105c28686770156076c48a812308564e5c3de824e8cef048c1e680b32b9d143620b8035024606b41e684b72c3a10ac9cb95cf0dce0a1a20bc8b7082e0384055c3cd006a06b49d680ab03d206cc141825504ae037400881152d1902ae055850c882f00d40d683cd082e02ac0ed441781c20f3448a81e9006a0f342df841704b21d6cad1869705ba0934ad6919283d3048c1e681e90f71076e0ed850da38e0a2a12cc123079a1ee20f4c123006a0f3432881e90a2e5874aa0842b2b9e1d520f4c65102460f3412c80b30156573c32c84270a1a1d943ad875706ea0dbc33b82dd03d208cc36a862d00ca074236ad1a7058e0cac36a41e9879a092ca4780672ed207a23abc1b700691b5633b82dd0496019413b94a728b519de1e68241105e1b54a7d4259806a06b41e680e7036e096414193f3051200640ec93970cb21b54120836f0622272416e867700c2589c06e8015027e074212cc035036e039c09181ad04aa095c12c828b01ba018416e8651079a4624b0e923708561d943ad882f06e91d560d68009000e508407347298fb637ba389c5731ac91c2659387db16d91b8609486c393ca3592264c4c90025176e2ed90ba8d6742fc39990ba8d3b13bc00d46618c4e2e4a2efcdb51726337c2e485df0ef118d6882872b222d08867b182212151189e5f38c1e8c0f328c302c7db19c517a66f481011579179e01a94130bce04a46fa45e7806a504c5b245e58e4a2f120a5c14b02a6053c79745e199be177e1ae8d7287db36d45c983ed1ae5177660194508bb71ca486145d59efa054c79e45bfa46e2eec21341b5a87e06d22cecb1903711666326921a8577464c98382aa852f1c8401a8d7d006a2a0415d83ef052e1e2c2cc83bd2a5d166658c81b1059a0c4c3ea85eb129e17d47628813144a454401791fd064d10be2178012852f0a5c0d88b19059a0c4c3ea85cb0b3200bc90183271db6261a2cccb1906260a5c2f585f5059a06c43ea8ec514490a5e10e83ef03622c641de8e5d08120c4c3ea8a2507be049c2cc808f064e542c0fb8ea520620504a2b85ff0df21f343b9923110b2217440a884517320a5c04882512f61166658c83ef0626397451281b10faa229c2cc85eb0bea264c4b28a5714021674a2b8711083a38922cec5eb0626289409381410822221c5b04599862628940938abb043a0fbc193950b03ee0d7c570459181fe0f7c093858d9ba65c5a15dc721057516262d184e9298515de07f810117b915c62b884468ae715a46ad42058dee1ab410290168aab1b6c2aa87948ae3470caaa844c8adb3d948258149201915561e596508a735e743ca45379d9a03fc9e74503a69e0a1a27bcbc3171d01be037801285bb11e416e44bd89021acc00d42dd85ba004a20dc321246d101e5b48428878706b401a81ab11890dfe29c85910a6d0d6e3708e42836b462c08c418d8da21c1c39e40d99cbe0dfc42a40298dc61d0200bc1b30069004e00b8d990052004c69c4029836e15da00bc35b002e34e40c683c31b2d005e0148bff002e35fc5998577036a2a0c75d80d9102636548a8976718b247f46c243c380522ffc00b8d7f0d9615dc3f08d952ece06cc62c909b150500a62038a830aee06dc69c83ad002e35fc2e48b3302d617ec3d283c3031a36546cb97670f3e31646c2847d0bea03248fe882122a2205447c886510da0fb449384d901222a3c4238cfd14f22e7c26e841b0df21c2c3838bef038a12343a187b109ee362401485cd139216d40a092692a7247147d8441b802e35fc2038a830aee06dc69c8b3307863654bb38c591b0a47f44108815124e02448a8886d075a2a3c67e8a79173e13742fd91ab28561cf41c986d122c626e465692271b15101e0d98576878715dc0db8d39162a063659983d907fa005c6bf8577031a2ffc0d986271506172446b9561073232b445b8d88831b2ccc00b8d7f0aee06346ca97670366316454189ff1b0906362bb818d01b3005c6bf89931b09005e5998577002e362c0db8d3907b2036471685852dea22dc8a889f5195903665998d8507862ffc6cb879f0aee17ec06c8c592ece1f846ca43c39b2e005c6c58577036606dc0598a831a72172c1ec8b151b2a5cd440d94df0dc61d0438586492e2a5df4a738cac802f15dc00b81b71a71005e2bb85cf0bf20ff400981ad1392185c6cc8b331b1206cc2b29203150633f446b83ad25dd004e009801718b1004e1ad8b330aee1efc569850328262ffc0098d8486b706b42bb40178aee005c0d68b32802f15dc3df8ad30a06504c5ff83fd002e204c1ad8d7f1d7606321adc35b1d661b7c6568a830d9257846c44017a2a217dc00b91ff19f9005e2bb87bf15a645445bb80bd0bee140ca098bff0ba20ff42c78b9f07861c3438489a5195a4f4c00b43c3855e1cfc107977f0d490e86095835716850d6ea798c32862f166c94a425d8bf2278211cc129024e2e220d7c1ad00690686a098034832f2a8448b87d8831b06cc541418b9f6e00d2098d38b2e0d03668fe8827019205ac41d8e85151a33f206bd1e7097a035c1e5864d0f520e8419780632342097406c93dd0e821c5206cc23923ce065c25e80d70796) (q (ReplayFast.packedGroup 6 0x10ac04382772de602bc13e862d2f0a0b1c1a296c7043606e42f9844c810f028c045804b007a2e84041867f25e2039c04291911d02021c0d8850504be02ea043c0851d02195401e80a30106012c2158ba10cfe4bc4073919100ce464c27294c9014a006c04f808704fe06e491d85b4814b04cc7c840a3809600f45d080830cfe4bc407380852322019c9a980b1016602a4250849f1d0204748fb8505014613b422640a38cfe019c06892ba8117012c01e8ba1234a020c32a867f25e2039c042919108ca134403381c50116029405880b3014602a424f8e8104c213bc2da850501a3072450e844c814b08cc01e86550856029474096ad1ffe48fc19e80d10905029632a803d0856139c02582772de609f4b1e97850cb2120a045c67f01064bc407384992b350216041803d1742469423284d1046619fc9788067040202940c38085053e0a9408a40858caa00f402591a5010602940c3842b09a20804119867f25e2019c1e180e70ffe0a0461a8189010a2eac04f4085974219fc97880e7078610ac100846500ce051c05d8f91010a022c9f2827e8313039c1e18ba100ce126c0c480bb010a187c9f2838704fe49448f0830484ff07240dc4189813e06247c8855329b1061e33f92f11745045607380d1007a061c24140d1807a195402582eb030207cc08a827d23790296041867f25e2039c13f804b0caa00f49a98ba1234a134411980d1054a0a7c232867f25e2019c24182eb03e609f48de80a5022909fe0258655007a4d4c5d091a509a208040688eb104fe0a7495d854f13c50a76041867f25e2039a13fc655007a4d4c5d091a509a2020c10080d1054a0a7c33f92f100ce061e02583c301ce467c09e83a5002a09f40c340d188ca1cec24880d10c1d047624884990a11022e00d80a9027a021c21592510905020e01e935301060a9c045873b0922183c32a803d234a1194068d23b0a19022e33f930701164e5c041829d0546012c01e8ba10caa19fc14a914b01a207cc13f972281a30b0c175945e8107022c9cb84d10466012c01e8ba1234a19fc9a986552322020c068811d092e0cd42a6833b0c0214542da948703e50cee01e91a5066a022c9cb811d0caa4d4c268808301a2464433f894101120cec0ec93f30dae1bdcbae433b89a2012c01e8ba1272e125c2a69191046619fc9a98e810a0a4dec1fa833b05de19fcb9d433b939a30aa19ac67f260d047632a803d26a64694045939701060344232867f260e464433f80e101df28bca6784a30aba11fcbb140d1a322119433f80670b9e127498393690f1e1e240e280d10e821c6a068c73b2dd6183c58c80dc8107464433f808302664c1a041c03d1742022c8c8833b01a20cd491f8121272e012c8d284d1046619fc03386550036020c0449785074e47440778e81078e141408e931b260e0a562a785530641047605e85cf114e0c9c3ea82e11502210c129816907ae1e7c1898295032503be041940d21560efc98d85cf108606e2068c03d0caa012c076898f01125e14175811d03e5022e025803d1742469420880d10a3a143c07780ed131e452c04540ef8a3a00f45d091a50822119426882330caa19fc9789353092a0a9c151829d05d607cc8a5804b01de46f4855827d0e7617545278723182a36d42469110892b19fc033804b007a2e84068851d0a1e113429091a5082219549a991912eba071404580dd035a180458c94990929022e33f8067089a02f4216808b173a16d42f181c90c02295c18985eb0bae0c9c23e870507ce261228ec4d1046619fc97891a508ca5a32068c04b007a2e848d2846509a208cc33f92f10b9a176428f80d122960a8c14e83c3090603cc0dc83a5077e0ef474040d189a208cc33f92f1234a119428f85cd0a3a17642cd80d10907120c34b40d1a32200f45d0867f0caa0674b2f833b247e06e43a88e5b038a03440f9433b85460cec8c8450d8c2e072633f80670391142639d860f089a17e4a6c4483829616e2224c66d0ba25dfc30985810d421cd43da89eb0a1252621f6c07700e6006a1bec05706f90f368a582ae856b1bf454e41f1802a0452005c00b002201f20f4c4f722ba138a055d4850891003600680ab079a048c93c87b882cb0dcc27b86b282bb176c31a400d806a02ac1e6961d001a01dc03d85be801b00d40d981b7035a38b4a0980ab2c3a0f3409187b90ea6185c2fc81f103d2057407184f7001a059438d848306c2356c6a18d650e262c9c0e791351e2a0ad20b2ca1f06c2307a0aec035282606cc0db8e2d2c3a0f3409187b90ea6185c2fc81f103d2189c01a9413036602ac03581b7035a38b4b0e83cd02461ee43a986170bf207c40f4815d020219846ad415d82ba0594132c5690eaa15ca0b2c165101620348a888a317b6099458f92a31abd0996748826482bb057440688151aca554c394415d82ba1b845ac41e9972636d46f481e90b9214341f641f1806a048c30b85f9079a4624373961d1c5a02ac07281ad036e01ac0d99413006222dc1ba84e303e20a0c12a8777172636d466f85c901fe588c40b880f0bce05723bbc71b0bb63a3485f475b8e56430a3abc1011ab519863aa81010cc11d563948de88dab5f7c5d386fd13291a5e2dc86779ed205340a88f288bab3cdc0ad814f2085156e2ea815b2f51143640b88a528f637d220bc123174a00d212cc55b0252) (ReplayFast.packedGroup 6 0x22602a907f02b23fe40a9902f01da092423a908109aa11a483d865d086a21fc459857909e648b40c1803100ae006c74e8e9b00a601348388fb9033a0224bc2919a886b135483e8249086a12ac0718fb8886f013425584cf086d1356292820a8493015483f824920f6114483e4249a0fa015483f845d25c642020c0c3171bad015602a908120fa1ccc124907d00aa42040c08fb911ea119483d41818302135483d418180aa42042be86652812087499f8181255243dc8428f47049241f402384a90d0f1b0c21c44d58afa01543329409049213542bf91928ccb1b8433290710afa3d1c0c0907d04920154840801f08ca41ec32e8047271a01c484287f9267e0a9c9a19213159a0cbc21d9673211119962be8f4704920154840804501c23e6c00f93928afb11cc12441818492060426a857f0415060683c824909aa15fc2c08f470afa05540a781ad01ce3fe48178181220d15f67a384d5049215fc0aa814f1ff2237481744cda67a421425484cc89ab09242398f4709aa41e40a78155205e3fe428c80b50362043226ac24908e63d1c232907b008e0154840865d0cca14942be843b10fe22d426a86870d16092c1539343159a0c341978367211240bc9478705210d1a2e02a933f28121e2a343d07d1f7223d4073872f2116420a26ac24908e63d1c232907b008e0154840865d0a4a10ec43e889b20fa4cf484284a909a9199612484731e8e119483d907d00aa42042c185190a2e3fe48438021029218ec8178665022a1cfc5808c8d281119967a380472102197410e824b11723bdc1978fb926864212124c24900aa42047a3846120f90926124907900aa420483e845320f649e4018936124b2016c843807d20e242243a2821d0cca0154840865f0a4a152481782d9809e0c64477424980aa42041a6907d08a641ec018805b00fa469412440558dce3d1c02a854d0af6082a02ac6e71e8e4a6493c8ff9210e41f402a9079060e0b6416640558dce3d1c9689071006211dc343907b048a3b5403e866d00aa42141578fb923ca0a4c34546e78dce41f2382c0350ded1b9e343907b08e21152370c0e11f35133e91184ce8d8721f444d84d483030604ade4697800e10a2343d265205e4b8c7a3814925323fe22e0cf8b227a115489843cfa062411c1498fb2858729fc16190fb0a5e444a161c52917ad0a6e14d83cf0fb60b0a14dcdff131a35a2141c2c1078a211c12a880526c60fc40e1828284df2da48bc41938282498488390ea82fb0efc522895107c609cc0d88e2b148620842e59715102a28cc5cc817d01221e2c29a8289050e4c34063936b02822bcc51282732fca064c0fb8326832740e43d6903a82fb06dc343836b0f161a1c20283bf02fa03943a0873d108e484433694cb0e3d05f61df89a31cba06dc56e868706d60d341df817d01220a2412886970b8209bc51081270e7a039c37c80bd0326513414d4697864e1a5c512812729fa2094411884510b60c7c3e0829b0d7303242f5469783ee28920bece5d036e1a1c1b581b1069a00340be8697064d05f600687e504de28846e9817c8d0f06ac1df91b3081206dc0d8835101221a1c18946978bee28943ea81f702f91a1e3ea8273064e2e64409915116391a16b5683052dc251f233bc14700de3eba330c57f1759195628b82dc8c6b0eec1dc8a368c5b16ec2f54627956e0b8230fcb3110d918461899277130d180691d92008927026436584928be70f0456741078e8e041a1e0c6750781179e55e8d7319be37d407f8e908bb710446d045d99bea004c5dc444f889e2b5a2dfcdcf235506a601881a88b732d445a58451192116761e28288889f004c5b24071889e01c22cdc44f0d0d133e22784ce89af113c26b44d5889e13522bcc44f0af110ee227843a8873113c21c4435889e10d221bc44f086d004e34280128987130c00944bb8976004a22fc45f002515be2b7801288b7116c009445988b2004a22bc4570025115622a801288a7114c009445188a2004a231c46300251186230801288bb117400942bba3720aea020c455008102861e480a085730ae4308458f8b8e2c322bad39b1571157603d956a8ab751945a641e583be07920a5c14b0ced0fa639a83e886ef19cc1bb45538c5e2c2a2a7c12313490ce61c783388a9b191c589453b965200d2290c1ad1631147657180348a2b048cb7340bf82d202fa1eac3d51735143e2fb858e8a1b0f2c9a54509879625b2282c3cb288113466dc87d71b6d0cee24a833b0937322c3eb8c88892b376c3eb8dd886770cec3eb870516d63a14613433b985216ec5b64335866a26ac0d68a10866b06940d989b485d71b0c6fa42c3931a37da151caad22b237da14ec01110d10a5e930876c850359ac125427fa96e1a2a13ec59d0c1d097e14581db022d08ce2ad8c14843749f42729694831342ec860872f217d061e08093d8828f15d40094097812e38346b983af06ae0f7c59b8dd4812f025c6b983570c1e0f7c45b8de907322e1a04bcd7319be051c7078187012e32120c3c60f06f61dcc29d8dd4828f337c6b983df13f253f208ed1892f2e1ed208ac2970c1d03461318e811f3d02963ce85290a4e4122051d03f0f3a14ac86a409f8b9e128a045c6b90b69021e2d990ac810b1e0c38c4083a70e0dba033c03d0caa012c033867f174213449788233010602148c880e70146))) (q (ReplayFast.packedGroup 6 0x571226ac2530dfa50da268cbe306e913362668c131a9d13362018a37142a16ec52344a79e62114c795449d80de004c7bf449397ee2e546ac8a750bca0edc33b4479825217c41db82df268a1dcc40993b922a252e2231c06f02c510d621a8f8688b3416482f84551e7d10d622a912887c31e0caa242bd857a2dbc5b343c187c22caa1aaca3b17c90cfe4d08b56857f241495b930b21390a5695b89050fa10a3e2fc92e12dda375a046c08d0b6909f631586210eb20472138d48524d909263298119294a405a102d2e5028602ea0ffd10d1ee2115488041cd86ae2fb20dcc5bf0f99056e1d683ab146d05662bb8a36825f13446a140d384e2037204ed04520821174821408792421e1c16083f5125214343838086810b1a6c78d402b80560f0c0dc402b821a09cc04e87d501a6021401585cb24060b344a7881322a20c4cb8a89bb23fa1c0a042c939121202144a7409d85c204543ea812f129e2054193886f013a12243c588a70f9e056426e869b01c2056a097c2cd01a709f40e682e10372229c3ea80d3064e1f544168a570faa00d4244886f102a2dec40a8b99012220da069c0d3006a233454a83d71cbe0e64539812f13a50776048930d038907361398d830f3e00d43ea816924060c4c2f58987275e52842f694df16f6280456c8a56834f03e447e419d8b923aec9eb8492832f0d54522418f8dee065c08c902a830b1d1cb1b4183870e4b4a0b6c1cd0001056e310862303ba3bf438f41598e0e1fb20a8c119040904de4fb89b10a56149c82b40eda60e0b72065cb692de1026e04d80cb1fca11447f040cb88ba115c7ee409b9fc63f7c2298fe88113295429d407f94b21c1c9ea406d97f2504c6b94065885e3242022c70d079501060069208803f007c7ad84592191007e228845f1eb100060298f4700aa41fc0008151205d0006022908100a63d1c02a907f00ca0114840846720f601040298f47008e41f402a907f02ae056c7fc907901da035c838866b003e220c000880109e60564038401f80a63d1c0238439087612ac2928ebf1f7100060298f4700aa41fc0ad9079003e422419981571ff203b4023887d10fe220c40488b3100215e403885250002050475f818f1f7212ac065401f80aa41fc0298f4702ae3fe441992550a4e007c43f8f9b11664a4c279857880830114840864700a63d1c02a907f043a0104036846720f6055c0ad8ff920f203b432c803b01ae10ac83884f30a3e19ac03f92d721124954293887f116615e203fc0531e8e011c83e804521021c8434384ab09523ee48428ebf1f8e27243da84a7150101b60298f4700aa019483f4041808a42040298f4700aa41fc020806588b24dfc83d4041890e0874022908100a63d1c2338415082241ec83e818320e20894335907900ca4224199837306e2014c7a3805520fe3a740ab8ff9008202d42028fb900ba05b2032c0531e8e015483f925502ae01b443d8ff90082200c05a92931f7205d47cd898f00fe026a022c0531e8e015483f868308c60194022818328110116032813711b602240224137830a014c7a3805520fe118c03284110d063a7474d868d296618ec31c9087210611e414a8497093a41f49878eb1026d061602980550d06197c32d90712112035c12791a28113014c7a3805520fe118c2088021003e02247fc4045a4e201940298f4700aa41fc231804520e2060e20880531e8e015483f815702b63fe483c80b5034a514a022c0531e8e015483f8463008a01c2032c0531e8e015483f80650cb2055c7fc406580a63d1c02a907f210e18ec032815b20f101960c1907b00ca014c7a3805520fe118c34180d720e25024022865f0d1a234c46c871d11664ba40ab830d1ff200ec8e7919b0a4a15e427981a5240d060e02980550d0610b416e4159803e02269498f9a80a7015483f824909aa11d4234908120f619740448159061a060c0c2902f01ae0ccc838908900a610ec43f88b3116a15e433384f30e8a5d14843418583060924234907b08ea420432e84d520fa015483f8ec3029a21fc4408ff91166236c32c8579210e13cc31d97ed0b36193439790828307121c0c18249090e11a483d84752102197483e805520fe40bc761887d1136135c1248475128d060e0ac830d01120924234907b08ea420432e84d520fa015406b833320e24224029843b099a21f443f8883113622d441e861d03fe135c3df828f2e7d0566124846920f611d4840865d0062135483e805520fe05647fc843510fa21fc44d88b30af213cc27c90872df2121c39984d682b3022401881590306015c8cd876d034e0dba0c1c15901120924234907b08ea420432e84d520fa015483f902f1d8621fc459857909e6046403d81b106d90566044824908d241ec23a90810cba41f402a907f05f6421c31d8159205e3b0c44088db0e66166a0acc089049211a483d84752102197426a805520fe015c06b919b01da41c4029843b10fe22cc2bc84f3034a48b2044c24908d241ec23a90810cba135402a907f20f2054c0ac902f1ff210d402b80ed10fe22cc2bc84f3245a4c7c83c808900aa41fc0ac8ff902a640bc076824908ea420426a846920f6197421a887f116615e4279922d030a060c02b8031067e492c949888111b622d400d907d061a0b0418186510cb2121c98d84cd0d5e0f0484486670c361d0c3468043057d) (q (ReplayFast.packedGroup 6 0xadc13dd523061109de0178035069e05d41de8abb043a289439f91b3064e4f6c12bc1f7213d05d6512802b06260d3c16681b10faa50542eb4035821a0b84043873d0d7a00fc39f8643005e09cc015803507de06c498291f528ae1f543b995a71ffa19bc2f181c50e8e0784579814102ea3e4451183bd2e421a9449f84110dea023ca91825704f60c2406080e701f202f48ac881322a2215c0cb8195063e09fc13b41758e7e4c14337873d0c86515c01795a7038a021c015803503c22bcc0a08175081a154420882f78212161c82741758056515c017814115e61cfc1b882450d3e05d4169c1090b0e116213fc1f70ff5065e015819712a109de015827f154908468ff860d0bc60b4c4ee87cc83cf06c41a741e58b561cf2017c21103ce09dc0178327059a06c43ea8273129e204c2f5915103c909de1a78211840a480c13981b10faa172c760802f064e08440158312842304d476d82cc826b242c09a89ba840b043417041e7806a3974a1241e580560e0a086c10d04e5076622990e2821b0ebc1fe810d00560c4c0ec861f2bed077e34a856a83b300ac1d783fd069e043438795310c2106ae7519408834b2da4b5741438496464416e411391da001c45d40cf81ca1212015c1ab069e2c64307802b078606ac46580cf021a2dcc089802b07862d7c58c860f0aba0db2089c02b1632183c5b982f703560e841fd86030f4a05bc1b981130762050c122807300f6162457f923700562c6430781ab06e6050c122874082870bdc58c860f0742044c1d8802b03560dcc5b980cf01ce069434f8142834b084416e414387f6180c3d2816f2a364eec3cc84e7257222ea089c02b05ee2c6430781ab06e62dcc01a80cf07420fec1e188cb0c06044c0a1841f03ca5164468893d2a364eec07081090f3247044e285511696229a067c02b05ee2c6430781ab03b20dcc31383a116e6161c06780790226050c7ab903d02924012067c02b1632183c0678b730b0e0bdc0d581d906e6189c3258565074206943ea827307622344090975101f216f40158b190c1e06ac30183fb06e60e843d2816f03ce104410280e72582077a102c3c507f62c64307802b02de00b413b9377040a07143cc870724510816349870b0c71077e1e285310bba392428941d98c960bdc0ec81df1632183c1d081a500562dcc1d8858711a21a7c03d9405040a084498040cf819e23445b992e48c9700ac1e188cb1632183c325893d16e6161a325c02b03560dcc17b8b190c1e06ac0158627074209cc3e793bb0e0e192c7e394c50ece041a325c02b0786232c0d58c310f150f76941848485ef06ac0158ad507860bdc58c860f06de0d3c465855d16e6161c1b6c10921790bde17b81ab00560db45768273034a1f542e583c3006a0c9ca1288cb213e192c0fb8ab52ac228ca17bc02b04e606943ea83c310e61fd442483dd0e720bda267d61106e100e6123824d0072519a21cc4cf087119168208733208918b63e98bf1001a35722e8c64d2fd9160e26d856911c515d62768dd688bf3d7c86c845f21c5154e74796b30e81043e352931d021d10d6887845321f510ce323917c877f0f241df40a58866191c1fc917d014a1f22219c64712190f7e1ef9168878f0d5c68843bf8ba228d208fc9c3023d0ece2b78e9087530efc12a959107d63d2c8e34383a3fa0c4a1afcd7106fd0bde0d587f282eb515c4829304805706ac0ba81a50055063e2c38109086905d601a8906818f0ea4406880f109e21c44bb40b98ad2171408084db2546208445184fc815f0f9c4aa4087815e031c04380b91d8204342c18853217902e604380c707422bcc0a0858310a6413c0f0810c810f02e41a680af010e09cc06383a11d8206c44298af30faa18d4b9b8a008173021c139834d018e0e8417083830c2102be13980af0362031c1d087ab16061bdc2c18853017224e4509899d121204a4081906d107e40aa05cca010626261c2c982cc815f09cc3d580c71606160c0574087818e0e840438af30b06214c516408784e61eac0638583010e00ac7608b03015f214c0c74087810e05d40d88c1e810f10cc1fe802b015e45341af83b318025034a6f97e112ae02e417b808716810ece0c680c70b0610cc9cb8b69050e10ac4f491d527d90d7e40d8574818f09cc1d083b306be19143ea96c30cb6031c0868313064e18b445340c7875e02bc98680c70d7a1b4437189b914ae171c1e387b10ea65c7c2a989ca878f23dc8a88b230625031e057930d078e031a32dc35f05c119162ff83a114020c4ca378b3b1c950d7e1d985ff07420fbca379203077a288c204834d03621f543c5835f17a219145a78a050e9601bc8fe88231436049ca954645877619da1afc5ff23ea5fa434c87410dba0ecc1f783bd08120d342ff946f2406288c1d08313144a0c9c09388a706be1e2a1d9c3b30bfe47d4144cb692fd1031e063828887671eac58186f7021a480c1b790c4874306ac0d283b30faa00ac13983bb021a0e845098a272ee626721d0c987144a0e8450040a58cda4f02046c5810a32145cb5c408b811a022a051c0a50145127e24f884c8c731cec248860e8c471eb46bc461d9a6233c43f08d2c8c37356c2dfcded0fc237a216cc66905b115f6334874505b109a61348f1c8a57190c322818a8a3f50ac1bd92d88a1b132c53a44f99642049c67544dd80f6) (ReplayFast.packedGroup 6 0xaa04fc09f00550fae224802a87bf2b3c01543c1a83200aa1deca5900550c5e18b802a84bb097401543b9983600aa1d8c50b00550ea643a802a87432c3c0154383a36200aa1bdc37b00550dc6a15802a86db2464015436ba91200aa1b4d20100550d3ebbc802a864f4ee4015431faece00aa18ec83900550c6e991802a862b0c540154313a84600aa187c99f00550c16716802a85ef3ef401542e99c8600aa170ce9900550b4e91d802a859b17e401542bd8af600aa15cc58100550ade2bf802a8567173401542898bf600aa13fc5fd005509ee30b802a84ef185401542738ba600aa12bc5cf005501060208758844f00ac9ea86af14b1087ead387c88437184c0154219805617ec209893a84230394021c02b0cf2173c0218bf50389081e01595110ae908163f881b283ef00ac05685cf03ee02a20fec2af0166465ca02860b07e208620fbd495249d079e336811483c3272401541b7836e00aa0eec4a90cc610e20d9c92b283d06c671a802a835b06b401541978f461e9411391a51d4210bc0c7c4951aa105f60d9802a82eb0af41e04143855a0a1415541358c7a1a32096c0e3214d045632386a0805700ac08a410d87f23012084c0012e9e087c1158f4e81db016447d40b788a611547af409d8712068ca608342810f1a44af690a6806b4134828845d209d00be2179058805700ac0178035016e021c096810902860434102840d026a2bcc0a0809d0d7a1d04267970f048a0b4a04ec02b028608140178035016e021c084810d026a050457981e104e606c4a3187d50e1e04b438581750e6a02742b287790599027604e80e301d905d60158143040a00bc01a80b7010e0424086813502822bcc206812d0e82418c267970f048a063a0b6c69b152104d638397c90dba17fc38387a50e821a6c34f8c2f1c4a26e41c8839506a218fc10d91ed0a25043608682e1021200d405b870f025a0c9c017827300560fbc0d887d528c605b41898edb129e04d440985ff22a2215c3e6891b032d05b63ea802b123e28cc4a282071246571c1ef414382ea00bc5124109825a00bc0868109144e28cc15c88e102862f640b687f4828702dc086802f0212289c0d887d5006a1c3c0968327005625441f187370bea28cc13981cb2fd22bcc95a4109806a02dc017810d005605d417081e103965fa4579814102861a7cb8781090b0e0bdc1228458828702dc043803502ea072c086802f0e1e04b417097e90056050457982b90e8205f42ab809d813a039c3ff8142813b01ec04e417d8e8200ac017812d006a02dc3879343051659ac4b84175821a0b8405b80350e1e00bca08812d03c205d41b8832700561e2c5798141206505d605b8289006904b601a80b70e0e08140968b692f9104b601780350df202dc3878175025a00ac4a888e1148a3a1439b412d805602dc102802f028200d43878a2328220c4c3c58987025a0c9a0bac10d05c205f40158175062505f605b972114460fbc0438e650faa0f1401a870b0e0e1c3c01782730056065c41088151732456404880f9261a211cbf481c515560b143af827b02f905d605b80350e1e07740ba832683bb02dc0438e650faa00d4383827310b2217c40a8827173247fc0488931261a5f220bac12702ea02dc01781e114460fbc0438e650faa00d438587070e1e09cc108892510421dcc40a96ad03ba2e620bac0b714461e2a05bc02f069e05d405b81b10faa2894015831304e6049c56e80350df217ac6e991ff104220944118815108a216cb8b8b9901f2024442383a9064e03240f3878b06d65e020f3c1f715a22a2205bc34f02ea02dc3c58701064e229c0158313006a1be474285ea816f00bc1a78175077a289401a821d157602dc8d983272822095a05bc0b7005e09cc453834f144a00ac18981b10faa172c13b86bd0e82079c048970103fa204a13bc02f04e60d3c0d887d50b960ee4512802b06261ec447b81fda2a20c720f3c1e7016e08740178273114e0d3c0ba83bd006a1cd413b82e903f909de7d490f283fb19b41a781b10faa10144538a2500560c4c093926d2c1a07f47a98f950d96050452b94cf145e119c238855883fb229c71c8949074a4e4415941e7843a3a8a05bc21d04e6229c1a78175077a00d43d6803f016e012c17281e7080a0e949c8855301cd079e016935d0e8102de1a781fd0ea60004017834f02ea2894015831304e6049c1de8add016e0adc13f8308816f00bc55d8273077200ac1898add02d6289401a86f90f3e02dc1938bcd04a6212a05bc27307722b740b5834f0f3e0fac1b48dd3102647fc5cc80b7104105d6017802b0626289413982cd03ce16443ea4035805e09cc015873d0e7e1af401a834f0626289456e81750f1609dc166859103f909de09381b10faa09dc13fc0f90b1909de2e583bb077a0dac20483911d6e0c1412187531ea61ec404888f701ce454405e83de82eb09dc0178035069e09cc0ba83bd043a28940158313024e2b7439e86bd0e7e06c420287d50776172c13f832712d6374c8ff9717104203e440a88f917321ec40488753061e578c1568ea32d510c3e35e803f0c8630d415780e726be0c2213fc02f006a0d3c0d887d504ee10141398175077a2aec512802b06262b7439e86b903ee172c1dd81270d7a00fc1ef8821104a208c40a88f9108a216c8ac87b1061e0c6c07c8753114e))))) (q (q (q (ReplayFast.packedGroup 6 0x507c0058289036e00bc1be8375116e08f42f5402f803e02d407282f7051249d40db802f0626096417b802f003e0394189814c805f007c0398031001610d407282f7299e507c05a80e3036e06b40178141079e08f425e831507dd00be00f8031001610d417b834d0512038c0db81ad016a00bc18a8b7d0242018405a801f00d6058c405915105d600d4b7a845c806b35ec9518b26805f007c018800b086a039417b94cf283e193414480b524ea033c062400b803e039417b94cf0512168c0d680b524ea033c005802f01360824100973b235200d204dc0cf05ee026c01781ad0b460a2400f80e5299e002c0db932912fa054c18a8313003e02d493a860a84b3180c0c74153819e0bdc04d802f003e00c407294cf283e193414480b524ea03160a986810da609aa04dc2f70512007c07180b524ea033c04d80c525da19d41df873f055e1b52062c09b05ee007c07294cf0062507c0d685a30512002c01780e3016a4bec75795fd018a0f040a992830f89054e0db80cf0e7e0bba04dc0cf05ee007c07294cf035a168c144800b005e02d493a867d04021e4cb9d92e7006b1b541df402f85ee0a24067801f016a49d4071809b036e06b40178797003e02d493a8141019e0efc0a9873f047a0f1c0ae8dc8805f02d400f81ad02820bdc2d1828901ca533c00580730062507c32680cf01c606dc3cb802f097a17ec7c8890f2a0608f43598df4805f033c17b80b50512007c07281ad028206dc93a83150626096401a83c70bd615bc0174259835a134c17b814d851206dc05a85ea8017007c018941f02fa06dc05a9275019e01ac005807d06fa016412c83cd0f2e13dc1718035058605345ac8dfd2aea34821e6c405068d096600f80b524ea033c01883bf0e7e0f3463182590ade410a202c6af0cea101438f9435053910d602c976e878f0f1c6a84153895a12c488d90f902a6415a1f7c2af003e02d493a80cf077e026c6e584ad07de25d457843ef819212b4258860122350f3e0a08f9106dd0b8e21a9102825704ac532423d803e02d493a80a283230dd43748372819f007c0c8866d1d1a08f412b8369235215348bd80ce847b095c39a851f04f5064600f8031047a038c15780b508de0fbc00f8031047a3a3417180e3055e06dc0d680b503223abc1e7970518f10f3e1578601079e5cd46e58d6502a6183a171c01f01c6007c018823d016a11bc15782e307df15bc285970518d10b8e00f8031047a0abc21980b508de0b8cb8289750b12130c6e542e3816a31e20c8c01f1d1a0b8c07181b707de13942c680b5051211bc2e6873d0dbe18040c8818e8b9b007c018823d2e0a0a2474680b501ca0c4c2f942e3803e3a341f785a504ae4d6400f80310a9a3a341f785a325f60b8c25080e3036e13942c68289035a02d4237823d0d4e04542e6800d0eca1834b82856f0c21183600f80e3036e02d46428601032229f2300c56f18f1173637797811299163600f8031047a038c15744e587de007c74684e50e6a147e07294ce89cb19b400f8e8d07de0a242d2825723524d621f7c01f05ee3a320d4c00d2b663a0205ac01f059a06a40f0801f006205f42728429016a18841f744e589ca5b821f7d2f907dd06a617b81a88057092ca048bb6803f007c07380370a3e00ac21496d10c420b7422b84448a3f147c45d82dc8057078400f80e710f200ac16e91a5256e221c248873b1bea007c2b7858c8057078400f80e710f200dc0d681b7117602cc17b82890b9a00ac17784090c0100aeb87801f01ce00dc45d82f7051202cc43c81ad036e079431786290c1a00ac300c6010c2335944d78dcb0c1f31e45ac85bb182d1806b8781b70c1e15bc3008d508c1f007c073970f012205f40d6943d0ade432c2178a9913f6330a306c1b70c1517360f0970f003e039c01b88bb05ee0a2443c81b70b9a079c364860b831e17ac301c56f0c0310bc86545ff835a06dc59345fd836e17aa2fdc2cb02821e5c07b92852b3d173639e85cd055d17e60b884e92575007e00f851f08ae5ada030c56f05d5007e00f80608be715bc2f5cdfd1aca1f5c6fd45dd9aca0c4c2ebc9bf1bf5117e3b5931c80c33d7486b84610bae01848df845e8baf432c22a90d68ba7095ca67827a8b9f481c0f08eae8b9b19cc08a423d80b208f22d5d59f2eba04f22cdc2c90771164645b82ee8b1b5c146424589a7ce15bc18d8df48b0f498424140a5814a0bba2c0c37106f64b9a095c12b024e28422bfcb69084d15d60f084468aaf07842ba800d0aad15d645582dc8aaf06dc3f881e10566086c2ba96b70caa141c3dc87b5071a19342ab457b824655ea2bacafd01cd15ae09181b48ab313a42c24557a6061bc22a9d07506dd14c61b989c506dd142e2b78feb0a15147e28981e11155144e8f484231da6109431081fb05b9142e2b7842f22350df60d6837c899f071448786ba892b236c2cd448583160bba23ccd2d19e21f6c699445d8e122d920b9c25702e645aa22ccb7f164d115e16682f680cf0934033824e88a35e9cad643bf877e114489a84572241114622e845322550efe8a0912f08a244ea015c3bf0055112623c802a851f0a3c015440d8a3e00aa204d18d00550d6e1ad802a811b023401544058be600aa0d4c1a9005506060c0802a80db01b4015407f80fe00aa1fdc66100550fe6300802a87df375c01541c98392) (q (ReplayFast.packedGroup 6 0x49c5ab41eb83d60a6a069c0d31e75007600e905b08c2415a118c40f033e436a0ffcf35204e115481041fb89e24aea0f5c12902e90766adb8684832f1bec37f8a4c82b30b3415b827a829b1d0439f978b16d219e41e5813b86421bd2009c013027643e423090fc8277116c22a910482673fc422a856c81a73d042298f3c805f034c017901d08aa408a017c0d3005e118480d4045800a01140d692630282152c0304045800a3c3498b8585059a15042a5813b026606b40ec80e7000606dc0be8be105d2065c0be81b7000a0184210828b029a1d0439f8045064105363f882ef06420034204837509c603440ac814c83b302a49cd41978af6294c17741898f465d5a00ec45508b64182009cf671eca114c7b540058572086c00281b70026145c28c841f003a06243538ed50cda1cf4b9a819683130624002801d083e146428b8013036e086c15c87410052065e4978ea303660e3c2684189836e001400e8375116e0dcc20e841f0026086c15c81890d7a00fc1024189a3b611fc0abc3bd05dd043ebab83610675004e0db800504360af415c80b30026145c28c8ea32562007405a84d10fe20e34bbb40b5a56e1cfa009c01305721a9c00284a126e23b52009c2b901ca001446781b70436195428c801d09a20e341c79776800b0ae400981a5002606dc10d82b90566145c2838519238a00140658b6906ea0dcc26880e7116e24d41c6838f0b6a54e439e86b10de9004e15c82bd036e043c2b280131ae61a9c0cf90db2be602d2095c00d1af1044e5c88129159502d635381b70aae12742b34013836e004c2f286a702fa06b4089910506ea0dcc45b82ef08b20ba496480b520c1044e2f285d9089e04a4b7a85df104622dc40784632e51004e35381b721b2055c00988b72e51043e15c810f022604ac2648c1882570ae46da84bb1ba9044e0db82b9074213246a1410f836e22dc1ba8004816b04a4028c98b1bed00160be81b70572471428c85170aca5ae427180050d4e1acc5c98db519be172407f910b0a6e11848094005836e0ae428c85172d72138c0d682bd0afe001c93080311fe2001408981d8803b086c28c8517036e014400e84e30b7a300c05986e30b39014605a82b90fe2107c283820525760144271801c816b146428b82b907360e3401f868f0d7a4eb427181891d3e398c5e08ef2803b145c15981b702fa086c00e81970d662e4c05a810f071a00fc77987b90125043e15c801d032e06b40db821b0d6605f415e8b93016a113c3f8841f0a0e159410292bb0bce014628c851700a102d620f85190a0e145c15c90131dda3bac10292bb01fe337c028c5bd1806167200ec21b036e1074283851705720acc353931d0d4a4ac4873866d06e21cf435e8497007e16d47738ef1016a3b8a002c5190a2e0af415c91c5035a05f40658b690afe007493080310ada114c22a8f6b1e723ca47b78f491e3e043c0f580510a5e190416d812b000a07b20cbc41f036e145c15e82b904361d0487386bd007e06cc3d28eed0bd6065cbab41eb8c8e4ac498e81fe83b3112c39f419f8e5a43620c4c7210d4e0dd4271818882a711cc0a982b70aca07640db81ad02fa067c2f085e716c9067e0cf87311eb5067e15c817d023206b40db8731200e05540a486530fb642ec820836f25960ba40cf8ce283b311c43a0415786ea138c85d4153857211cc0ab8f6103d6076480581530e8107ae37b90f3033606dc0be94a50232132c3f081eb2015076615c817d0231075e19382ee82af0b8409182b7057206b40be856b23120e9c0ab834d2016194c4b49277142e04045a7415783ae062c15c856b035a003423982b712b64984a3b824f02ae402a0ebc00d05c2048c23982b906ea138c0be856b27a6405498c86ac82af054c7b040df81be039a0a9c15302ae43920a9c471009f013c7b090db08aa433a037c2b31ec2013c0a98ed1019e4a6428b8507057a075c781901f031606b410d81b70b6a055487f806f029241749308141259622ec174933708fe0bbc617975683af3d8422a90da83ab00dc45d97772da100160de80fb01320254002883103ad054e02781531ef23e042298f8882a7054c23084552259054e89c845b223d013e02790ed0157191c33880ab03f6109a055c2570c8e5c3c8df82cd000e10a415e827a809f054c00581d9057a26040ec82bd27163d3431e85491e86151c87a853d059a149471486831da24aec79091a5004e3d5483b804f106a20ac0ea82cf0afa3e3c94680aa83b323c47aa8f812d6e3c8c786925d256e3d0c87a8f8d06320a4c2568d11057e31a20a9c461001607640a98519204a0524786906283b301bc23085250a8e152487a90630292469481290b3250a0b643a2913e82a7111c22286210d2d05361ba84e3183a403c229900c81a7129c79640c581ce12dc0038003001246949db96b706163c34a2c873f0a7a034c3f8837309ee059419082311f3e2dc2030c0610851026e23980310a9a026a030d41f00c102d6254818e8137507c90d80618e82103400f402f88b6114c796401f836e1944242400b803e00c405a80cf24ea002c8e28513084e57cc15980e50b720a1c3a0827b051209bc2488c2280170184017801f0062002c21a82f70512039407181b7035a02d42b783ef0bba3f0a030c01f016a033c93a90d703b2432a017c01f006202d407282f7299e) (ReplayFast.packedGroup 6 0x33c829904d091a3e5c07280e108ce30b42558fb4801f00e4159827b0bc616a42d380cf0d3e00b40db817d035a00cc1f4812124c2050475882c1013a03e41468eaf220e039c031800f078a26640f294cb07a602ec0c797572da642e42558fcc817706dcbab81b702fa06b41b08b2714ee5c5c6bc409d813a033a01cc0cf0d3e06dc0be81ad06ea00e414b809d88ea5a3201cc1b7019e1a7c1ba803908ea120a01cc1b7019e1a7c2718375275a00b40be803307d20a742b88475046630b40c785fd2eae12ac084933f05b63ed2019c66d024600349758033035e062c8c48389070e0e2c1c68039017606a4364831107d6270c35a80cf062e4bb434f809d0282196408f41a9817600e400692eb024600cc8c4838b0712062c33680d30a5606bc08e81b50e92065406783830b4a047c930842a823f120c07b811e832b054c2c240bb824605640f091e8807300349758123006646241c6866d01a60b841ba869f00160fac8f44033801a4bac3368115047219b408a812302b20c140d6800d25d600cc01c866d022a1c548bd871b1f861ad435b8647032a05f405d41958246106408e40bb8476191c1a682e1001a048c3d1842b2b660dbc70a83f1187602f48a5894b09d20b1c2da83a50696178c1d3812101760bac93b845c827b30446da40bb8176084c0ca40bb8e122c92043cd5317fa29ec6bb89931a8d00e633682e123be14541ba4033817619b408a8039056e0c1400692eb1f9200cc0d493968067021c336811500720adc0d68305001a091c019932501cd00ce15b817d0066120c94b800f24c64ab409e4087824619b408a8039056e06b418282cd02fa003497587a30a2a5fe41e4876523be1ad412394d9264a039c0078595267604f42414039801a4bac204866d022a00349758153035a021c71e864906ee4f140f980390b0d021e0be800d25d619b408a8153017606b40438119090649840d1c4672b9902ee33684750229021e00692eb0cda04540a980bb08ea06b4182800d090649840a081a3010e039a0d1c1230f4654e4070805d1d7e3f2400184e9048e16d4100831481770034975866d022a054c0d68305052e0a74019864708ea48540738247054e068a019c03303e202ea0d1c1230f4619b418a87172ace237c35a81a30f6e14442da839b072a0d120a8cd79173249ea09dc47d0bea12cc4de8896823f0394071840a8227048c1279188815b422c15c8878810f02ec00791d2810b0e3c3c0830881070adc0a99261215659aa016c02d036e02b4144834f02fa0214349869f0e6a0dd427183712356156c1c3808701061b8c751847502120542043c123023d0216144834f005a05f408c81ad036e02b418f825d056e0214174814106de540c0ec978d010e1ab40898fee810b1cfc385978b015a1af401f828902fa00b40db831f0f8e020c12b86db0dc61b7c3ca850907a21d3c4f3408384ba06b40568289069e0c7c239864d21162254215402d835a06dc0568289069e00b434f807b0e7e02140ec813b01064d0c0dc413b805a01ec04281d9069a04ea0ecc07b0d3e02b4144834f160e06e68459404810b0a2403f8367010904ee144817d04ba0adc2b281b7069e0c7c137813b03722fe46ad81d394ee112459341b982b606e45a18a371532285c2dd8a4883732d3c6068c710b76370209dcd65155e46146ef4089851201fc2a881d3248e1e641b8402d96d202b435e803f051205f412e81b7069e0c7c3d2807f06e600b4383870b038a0b140448327070e07643a492790276039c13b91dc82771af401f828b020f0c842154089805a1c1c38581c5058a02b4044828900fe06dc1b9825d056e1af401f87a50f8e041c3a681b9078a04ea0dcc2890372552ca3a402d836e0a2403f837302fa0974056834f063e0dc48d5873f07220e1c34984770112463cb49830304be00b4073426f89a6240c5ac425d851209ec18e80ad069e0c7c0d685d12392422c44a40ad84ba06dc056425d85120e0c11cc40902a502b612e81ad05121d0434c807f0d3e13dc1b9873d0d2609bc0be831f27b60d3c11c80791366498c0738109015a00cc8f6848302a20adc13b95152b1e0c041c6920a84730a243a0869900fe08e40a082d302b108e63a084750e821a64349826f0c5e0d94712825d051201fc34f84f706e605f418f93db069e039c21581ef816607bc084903d022708e4564811286cb097414487410d3201fc34f84f706e61cf4349826f02fa0c7c9ed834f0f4a0e441c3839507a61f1c1b282b702a611dc0ec80e70e9209dc2da91ed016607bc084903d047308e40898b4f073227f21b2c2890e821a641a7831d0855097614487410d3201fc34f837302fa1a4c1a7831f07420c9c9dd8391070e0e4c12f828b03b655a41b2837d04ba4c1a1b2c69f02a60d94acc43a1863e0e841dfc1ad05150e863a0869304de1e1433d873d0d3218bc7fe8107051205f434f834f063e0df40a99629035a097a1bec289069e0c7407195cc839b07345fc42cb8c4a13bc16583bd2d610d4e1ae8a5a863335e432988bd0f610c2eb7a8dfe85c71e5426742db9fb614a47ec42d9885e3542167d6d10b820b3c22d84531f050b3e7bd8461224509c613894f316a90afe5b582938fae2db2137c7410e7a1a64bf342598f2e19d43c983f12505093e1c3832681a70224204401d803a034a11ec3531a3e))) (q (ReplayFast.packedGroup 6 0x8b40728411036e00b42f580a3a9e60c4c36f819480a70304029823900b2036c12b831504f5014e10e801f045a005406080db0826104402c806b00ea05c40be80a30282030c1f980f5036e065c076826500a5065e12b815d02f61e9414485b508fe24ea0bdc197039e0d8420140a3843a005402c801f01b608b406084110146014c51e848709ae226490982070193438c86580e31c423f4a029c411090e08745568ddd1b922d5c63b810123fa014c4108ea3102a003415140a383ea5424051817d155a37746e48b5718ee171408091fd07c603244108825102a2114a6e817a84cb087410390a51d4605f400681b71bd217945c985831f5e088e1dd8d74840f15a46f4415da1ba43bc86888f51fad036e10e801f08e608b200fc01f0183087402d407d95f62cb200fc059043a115c00282b7036e01f42cc921b2716026c00f92d92a1253dc618407d843a00142cc874080b3087402d81b700b211cc103405980b2087406081b70016104c487837301c6088a02cc21d01821fdc751803100b61a4402c89db00f9030624083c3036e087400a805b01c6081c23984130182036c15782232a0e099433e815d09da0a3a0aec14102ba08f481e836106b233ba0aec0a302ba0d841ac8cea84cb038c10e805b036e081c06d841306e6088e15783f114bd081e0be80e300620874005807d000a4a3494580592716060c268869081b71204060841308e600c400a892d040e036a108c00d05dd081e276820722ea06c206dc4130422087424080c10786088c0a083f101b6104c496841108e606dc00a805b090e4294132805281b7012c9d680db1d45014e07180528447038c0db8473002a09e40518413125a087402d848704460a940298ea3001a0a6a111c473002a028c10e841300b6121c10882ab04aa3a8c029c0532f823f2c21b90cd0446428213cc413125a095c33a81c5235211fc9ac427384ae0562117d0a1095242a20e4c48f09f1018631a8a391af1016e23a854d000a002a00ac06108ce005423281c9043a016ca0440f181e213c2088c257038a11fc08840f186e603d407883f709a107260e482f6825b0b34ad6844107962de200ac21d1d4602cc10e8ea300c2104c00c843f0886005200cc257038a1b5cb974015843a0184233812d082a119402d844d2586174c10e8ea30032459c9d682f10822012c13c86e3045e005427881730512096e0db82ee845f08740d681b701ce1dc406e412d80c208741178ea3025a11a44f8412d80c20874059850308261b5c4eb867f025a0aba117c06108da0adc56f41f99e1a497410e8005234a095c348834d06e606440d6822f02fa0e541cb83f50a8611fc0fc821d0e7e0bbcb0e8239099a124a117c3f1032108b600580c5800a1612030c21d2562087402d91a504ae002c75390a7000a4974116938b0b4a126403081ad036e03141ba422d843a016c00285852716385c2a1405b80b608b20b8c1710152000a02ac22f00a908b623492dc8457096c000822b045a3d7a12dc0012bde3d5a0f6d1fd002d04be0db812f04b600b413f812f0512096c0f6802d013a003c32391ab27aa0dc439e83870726569c72686f483db096c0978273051200b40058741035a0a340f6829796d201fa146c12f04b600b413fc1e114a507b61d481ed2be60072139c02d00161d04022825d035a050493181e108490976144807f05d2193c929425b9b6a30646a1425983a2035cb46424f85120bba11cc2390e561ccc8774239a1b21c9c86e4233a83e06160c584090309084e1c48391061d07ce5e48b9683e310cc0f3837083b31894ad84197af06065c15a8a408373001401682890f4a03941f68633031e05ca0c6c1a5002505b60a3800503c2003c34a816d05321cf20b6c38d028e1e8c10d82b9000a0acc1f586950e7a1ecc0c785b528fe00242bf4147a9ae1b7c1c6873d07d61d0200bc017024b06dc6a84017802e06b45a34017802e376c18f8c6907ae00b41fe81251b82051c0b68d11078e049c8c281b882db480c17486311b9504960be81e11b965bd48a8886d1046203c41088150be204a400b8ddb05120acc13d80050aca0c7c63483d71532049466181df116e3764b8b8b9901f202440ec8da11d7630240c6816d286227120ecc0171bb60a24159827b000a077c18f8c6907fa0d6c31983c70ebe12244e28c08802f0f6c3eb8dd9035e2d1c0ec8dc103c222dc00b8dcb19862a641ae971501fe0ecc2e485da83b31f5c6ec81a118120f6c0be8a990b8a0764ab08099198653cc6d041d98fae37640d78b4707b60ff41cc9553017227ec1a68361078e204c6e58cc3175e454406982092b6a1e44a0e41b982fa2a620d4c27f05ed063e27584e70b09047e5b58293164d033e2768558817709cc456409d8b0a002a007c66d001e191c1e5821b05720acc74688bb0196141c003800305fe039a031c35d26e900e69ba80ff0989003e0db82b30cda033c18b827b0d3e1a642d385a90072003c1b982c100c64b2419596ad038a1adc1d282e705ea0f7a031c039036e033c34f800f06e60acc13d85a90b4e00b4019866d08ea0744179846700c6028c2f5406386621e4c19692830542096c034897e801f003c067806308ea1752031c00f019e1a7c01681b700660fa4097818f0bd6018c233866d05861e5c3c982590e9e0d0423a933f046630b425582da80c7) (q (ReplayFast.packedGroup 6 0x18cc31785190595004e02a802d013a017c1448059018a072c03f826f02820ea400e92990a2e0154016809d07fa0a2402c80c500be072c03f87a50ec2005c1d4814123d6004c1e781df01161d0403782d100ca02240ea408b8f2a063c4ac401380264a64283851701162564027406587fa090429880650f5a3ea4574406596b60194575408b8ada04cc2178f6f0f5a2d6a044c39b071a16cc8ed80e100d208dc11d83092a063b8477284551c3d017e02a802d07fa016402f80a30e6a4adc044808b06de540c0c6408b80b20154051805f0d5e2da41de4089805a017c35e803f018a077c13b809d116e022c5b48088811700b414487a5078a2444162818f2d5a1f1c04540a380be00b406281df013a0a241b893d52356569c3cc83870726259c726855080bf00b404e873d001e1d0202acb6d052601545b54059801600b40db8b2716da1f5c5b5817d142e01560d681a100aa2ba45a781e1116e2c141ae80ff00b2159415c8147167e1724863853715ee01ac0b68887270a00ba02cc8b7160a0d740f081a115d2002c2088b3f02160f548638ad7162e2bdc03d869f2c2208044d393ed050101560d681690f42171408095531026205c4528055082e2d6400b8aef28f611f43a990e7167d01560d69553102e2294080856500aa2c1429d87530a010156aa9881510de0f6c43b404386c200ae9f58d7b02362c9a00fc02d002218ac10d87412e76099c25084810f4e039c06a84150d3a0c8200ac21d002207643158015003e105475193ad0056085c02194ac8057004416283c50c5e18ac312821d00561aac061850500be0a940fe402b86e64dac98a97590b5e1d4200fc015043a00440ec822b06ea0dcc198802b0b020bba00ac21d00220764853837506e60054973801f05de00ae3ae853a803f0a244e74015802a0adc10e801103b2429c1b9837507e2007c0c88581043a00440ec90a706e60fc41ba862f0c561c541779625055a23043ae8ea3220e5aa200fc0110e8e1e1c29d82ee802b087400881d903560044312821d082a0764853837306ea1e9c317862b04ae0054973821905de1bacbfc401586ea0f1416e837304aa1dc41f8877f0b6604b415d4011803e06dc00c801500560b7420a8647043a014c718805500220dcc160817d0d4659e4bcf81ad00b210441088ea300025b0411080a302f6081c4c184812a2237d2051c01f043a00640158053002a5e7c16e86471c6206dc02c82111d460004110872b2589016600c831c80a70064029800a80ab08741ba95f10211014e00c81a904ae056400f8019002a0b743498647022212641718415082206dc10e805309ee0dcc0a08215016207ba029c019063a007c00a82dd0d261e4c323811109320b8c20881b7043a014ca7996ab016202cc7518059252656f4a558347069a015202cc307069a096402ad6c106761c4a029c01f002a104400c82dd0c8e1dbc10e81b709c60dd418e86930222126417190e7180202c419d82488057002c00cc01f00b2014c10e8005003206dc01682b704ae086c4ed873f00521d04b9d867901464fbc75182670dbe125cb4f8ea701e216d200cc1ad01b601640db8011043a0dcc20982b700a6001400f82570436006402a84a1023a08c40f5845905d24f544968129262600aa02ac01f0032086c06d8059036e004410e837506e6104c15b825701ce01540f582e927aa24b4113963909450156029801f00aa0adc10e8005079247c41338c2b064213c40ed820f2811006602c81b7002208741b984130031036e02c81b7002208741b9841300a6007c06d80199d4602cc00680190c52055a06dc17d069a08740028565018250241978644818337a45c991851ae5016610e8053002a007c02c8005271608ac02a9409036e0114062800501820dd498a82cd0ac616bc191920305de2d241e4961d23e210a41948c2b0da600244c18260818313dc1b9801280b3087402980052716007c39f94090cf21822029c1b7043a11c4029866d255d014e10e805308e24abc3378673000a5b4400492992db603141388059003e04241b9837509a25aa483a83f7055a04e406f4059843a0014238938a80a708745e9401180a6007c10e801101820164107820d02e2030c2098e308187087406140c1803e005410e80c10cf208340b880c3043a11c4bcf40c3a6a208aa02cc3f1214e04245fd82ad0c9219bca454011803e03b4b69801101860054243805901b608941174059a172011c02c40ed843a03b43238e3080b342e402c90ba81db014c00f8411043a08ac9d68ea30582010c1e2817d01ce00340d6825f2979010e10e85608023007c00a8411043a5e7c06092d9062a0adc47d8e23242a010c00886ab03f5030e00f8015043a030c39280db01da043c96c92152b7d043e10e80c309c6007c00a805301b603b4060933f1c4e0fc414f82c1041a05c41d283c9021e0ba4177410f843a030c00f801501b603b4bcf82b7018219e4473871112e503b67b18f5b09523d6206dc3611aa1030e00f8f568183087485393a50211014e10e84f7003e005406090c31eae42e402990ba8183007c00a821d2f3e11c4051c01f043a08ac85384131d4602cc021405983ba430a029c047090e077200fc1ad00b2087400f822d00a600b402d80e5036e104405180c10e7e255c01480ed24ce043c2b984732149030600f8053043a) (ReplayFast.packedGroup 6 0x5f40d681b70bd608a4036808d00c610041ff835d057e26dc0b585f102525bd44108823104e20543f7837f0a661dcc2c584df09c23984b5680b1014230a4562970104a602441c286330382195c474877c81431f5c3e08c271d0a005a046c229061a08746bc8d7b164e29dc01a85cb0bde05ac09483e70776208c41397172e2a1fbc07c80fb19460d8c1bf88fd10c21dcc3ba8bf9038239841c28253016101b600c81e100ce0d340db85eb007605f40d6812f00da02c40468d791af62c9c53b802b0b8e17bc1f281291db65c5c0d38ca2811b0064033834d0076002c046806280572c9c094802a80db04bc0458887002e12ec8644067869a006401d800b0e4205f40d681e109e606dc0d088b70186540c0a3806701420f040c5806d07160e3417e83eb13b1028601d800b116e06840b695fa80db0d341e0818b070e1af40364067869a00ec005814703c206dc06188b703421c840be81ad09e6082410080670e7e1cf429586bd0d9a09ac19e806d80da0d741a98cb906aa426c61b406d932e35ec0368b271a8629dc62880bf1945019e0f0800f2e7500ee15c80ec80330d3400c803b013a0284033834d036e027405d873f035e068427b84e3058205f406983c90cea19e41368193068d028601d8019013a00b41a681b70bd6019cbab8361036e356c6bc802d1af606b40be8b27015e29da033c07b0d3e019c2ae84dd2c221cfc33c978b005a0ec42509525280900ee00c803b036e0bbc30d817d0332014c0d6804308b1014e6b2898b1bf5010e5c581290be235e45df83bb07a60b7c3b98326807700640db800d0076010c1e4853b0ea605f40d6805306d607340688d5b01423592068d1eb06ae348453484491a31014e1a681b708ba0bac06a8053080203444358e0f017237a2068c7db17ce03446f74043803206dc2f080431ab635940508d7b0a42117405c8c1e814300345fc817d035a074a021c1b70bc200344d7835d0fb633245f28ce302fa06b41a98449160900ee00681b709ee138c2f28409079214ec1b587630eba07cc00886f1138e1abc11c4019869a06dc16680a10076010c091827b02b203c427185e50a7607cc3ae80190fd103c61a681b702fa028401d8043001a048c0d6845d01aa0564029835d020a03c4671410580760d340db817d0142010c0068123035a117406a805306ba05643ed8cdf01e30f24160813080a735ec53b8d5b17f2014c1db9545017a57aa06ac1cd08f20d5c0938d7b14ee356c19b95b480a735ec53b8d5b1ae62fe49a2881322a256d409095fd09aa3142021c03b0142096a01dc0a1059a0d340db80d5035a010c15b8a53080e2da49c5921b000e00ec01b80e7000603c4029806306c20c1c19c97572d3e5aac8c785391cc218bc0f240f1869a06dca7984e328f20a2a029c1b7035a0b340be8d7b14ee356c5938d7907ce17dc0808e4b2e2e204c090805309d61e241bc4053a2a2014cbab850f03da02c2021c2cd05ee105c00580d5035a02840be834d036e2da49cb842b2fda137401d84e32eae4cec0a583c5008503561a681b709ee035415b80ed80f61a7c033c06705b903561a681b72a06028406a84f681bf53bc1ab823481ab002c1668a53080e2da49c5921b035a53cc93196cd048e1aa43b491a5292d02860db920309ee028401681df14a6037c5b480d481430d3490181b72a06028430e80ed0a423ad2050c1230426056405040eda40606dc0be861d06ae036c1e340dfa7760dec90181b72a0605f4263801701b610048f58357188a29a40828d1881b729dc6788d5b164e25ec6bc40d58f0a26e4383851a81a324745ed40c3805a0c142c288b70db2540a05dc69f0d26034c27140b189363142049c0c5043a1fc42c285190a2e141c10d8093016205f401f80b7009e44e41189025223e44fc07180e50c762e4c32e8fe71f5a27b407d80fd0d12013404088d4816f0acc2da864d06421ac4af980b68163024c10d858505661fc4283803f0b6a02c4027864d12b21ac405bc5570dd902c6049803f04361fc42c285070062106c8768453219d024e2c285170d7a062c0588093016e114c86940b78b0a145c35e818b0162024c86f40b18b0a145c35e818b016244f43d682311c1902c62c285170e621af40c5924d21e1028e5e78a06811700e403280b71eb6116c86c4065813a002c00280650566086c28386470d2a0f2c35e803f0b6a256401c80ad010b5e540734065813a0194007873c80cb027400580050c8e1a541e5821b00ca5ddc059838d29ae005c21781b70e7a1be40b7808480cb0274005821b0a0e00143238695079605cc0be8039009e146428b80e7036e06b400b873d031610bc37c805f00ca09040379427010b005c60b8b591d0a17ac18f8c7880df01bc4d78d6480df334c5578dfb01fe1eb480b4065802e10bc01c94df182e00060278b5108aa09a4000405f854e250201cc09d0016001410d807700e6141c28b851902ce00e432386951d1a091412183cb25720c1ca6f841b002e10bc02f8c1704160c1c06882d505ae3ea4800405f836e32745ef89af01a100e604e800b000a01cc0b385190a0e01dc10d805f0e8202b491b841b0dbe125c1ce87a50096021473680bb036e17ac01c82d880bf038c229809d0016141c10d8017095639540d2805592b21d02009c05900aa00b4062809d03be017c00980e50372)))) (q (q (ReplayFast.packedGroup 6 0x16e2cd83e123e5015e1a680070aca04842a592630b560d9c5b18753074e15dcb9b816117e2031c5ee404d801606dc02085850e6a0132020c64700164a9c0f380410b0a47a416681b704ee016c02b80a480b7002c2c282cd022a18ac08e80a4808306dc00581150436141c3f880410a2e062c005821b014900060008c908083256402040578d7a00fc00586df00ae027410d841f0409015e00586df086607c494c80ad12ba1e8c24b82570d7a00fc2b282cd0636151419089ef09b25f4c02b8a991aa2238c6e0405780161594261805700b617a40ff405b89521f0486a40579aee2b044718dea809b0784005821b04ee1cf435e8643007e47a424b86df0d9e1554b37862b0d2a0044bab403983e62f12012c04500b600c40138077080e07840228031004e009400c80c508de00e412290b8808b009493c8027004a0134022807700c606b40be92cb0b9e01d403387a300ad01d60128027008a018c11f80310e8206dc12e8553064d019e00c806b004a15940908163101a20544059151036e05f401482911af62b1470996f52aa626fc0f082c880c70094013936f00620064033805700723b8a026c0310e82009402680050b3101360188741004e013436f95f2809b01340188741004a166401887410d7a00fc0db802703c200e403187a51d0601ce01481290bd5013603980310e7e009c95e4031836e009c026821d045a05f401286a7000a0064035803105de01ec901816480630094026821d000a009c01280310101013601380250aca00640358079036e01340f882ef001a01d40be807c80eb06dc0138025009a07c417781ad08ba01e42b2801903c222dc0be85e6809b06dc026807300ea06dc03c80250aca0064035817d00f6003403ec07d1bd101ee2b2850d1bd201ec7d740818466026a03ec07d02b63ebc55e407d94ea3bd45fb407b875a088a03cc1b7004a009c0268079046201cc2cc8075804e00940f0807480f301cc03b801926ae079c3ad90ba80eb15d4049404d804e012611686a7178a06dc0b2920303e500a60db81ad023d009e2398025801611a407180291fa2023401490d90052435c01490c90016023403c804d0cba0094292815903c210ec16991c9110218dc1188494804b013403e8029001602340718317004e02840128a3d0cba01e403a807b087621fc44088b311b615e4279809900925f0409a40258cba0134040817d035a002c03c80750b9e04fc0a080e90666438485190070a4e06fc01287e68143006485d40278cba013403e8081005205f40d6800b00f201d403d8019004e173c09f80d723464014074910d004a149c21d89df1a81009e026807d010200a400c90bb0cba00a400580e302fa01e403a807b062e4c8409b843b10fe220c459857909e6026402481bd004e071c82080e901d6045c8034099a7624eb475182e5272e03dc053407d805203947d1402981ca038c0148f9301ca00a47d080e5011a00a47d3873311e900d610185728053002c03e848701c6023417b828901ca533c01a84d7113a236c44c921304e605f40d68079036e0064064809929660044014917b017602847e7815c8053002c17b8289082209cc0be81ad036e006402c80292d7a17ac03092770ae502ee8bd80a1095a057204cc4d71132201c8668fd5009a077404084ab019a057400b926a806b1c843998239219a3f548d48657006901f604680e3017601f439990cd09563f5203ec0bf00160234071817d035a01e403d81b7003201f400680d11b6a4f2404c8a7502b6030a068c1b700321d04b5e88b706ea22fa03ec0bf0176002c04680e502fa06b403d8317036e0064035812f09161234068802d16d21cfc3a080590bd65fb4923855f076a04a46bc93d92bce0eec07c83df0ea61ec447b915121324a8c03e8cf50506329a068c12f01ca05f40d681b701a2034c15980d5849e09ea069d3970ba20a1a068c01900c24f2406180998132308a061caad24ee29d205fc00b011a03940be8079036e0064035815903c2060409182d3272e1744090812f16d208c4143850d0132302c0c38c248177002c04680e502fa005c05d815903c2048c9cb85d1025e08c41438a970132301a05dc08d002e05f40d681b70032028411882390c9a1abc02088f3060a1c52050c0171a9e2a5c5a283b51b91023623a800a80af4dbc02b816700c6019e2a5806681170b74323803d05a6002c1209383275a3a8c17c852320aa5732036ceb51a59019e0f0809a80c7002c018809d0a0e06dc10d809308361d0201dc517069100d602684ab087100661a681b700320acc0f0803b006a0a2413d8005057207c404988f1049a01cc2ba4035807600640be81ad03c206dc22e82ef116e00342f082eb00c600d41ae8604806b15bc2f8812902fa06b46bd8a77006a328c1f388232e2a1fbc2c582d90a65018e303835d082200aa01dc01902fa0acc0d681e1036e00ec2718005116e002c18b827b00b200b42d385a90bc6005c2f5975702520d846bc8d7b14ee00d41f383bb0b965c5c41080f9102a23e420883df173204bc015875308fa07a43d880b1091a14b201dc019035a07841a681b70076022c005856500ce018c03685eb01be09bc27f835f006901b600c834d00c606b40f081410076022c1b6826f207d018e00c834d0076002c10d8297061a019c00c834d0076002c2b281e10116) (q (ReplayFast.packedGroup 6 0x420880111ab2357c316801d000210440db801f04e63552010c2cd0002039424c849f041a5d8200fc3b7000210440d68b4f003a06dc6af83e71c56208440a801104ae05f413d94cf012205440bb84090ca5007600084110022095c1d6801902b209ec144801d003e49dc4cd8ddc803f00040ac827b051206dc2c182ea803b06b45a78583067d004600084110021006e139800080231d04000846708ea11c434f869304ae06dc00b801101c202cc7518159003653cc0da83752d19006e00c8003000200b40db817d0bd6018400297570abe2d0c01a96c1003612ac7e9401ba1f64e8482c40118e820004a67847105ed003e2388230801301b411e80c0800f15a486b81ad02fa001c00490090202002c50584bf1419002e1d5801924ed0026003817d035a15a427985252b7a441c8218129003213cc0be82630b2a06b439083fd217a4ed45a586f3060a1172003c17d035a15a42798721075614941fe8001000e050493092072012040408180251eba5a340aa927714060d9c00a8ad6800f0004003802703a1001e000802702fa13cc08c8569208604a42ea87e1217a0bec0be84f3023206b42c1853b1431000e00180251eb5000e050800900d6432400182dd062e191c0d6800b061a410406b832b06660c940d8926105a609ec0078023258a001a007c5a905ba09040e1808a800f001c85888332169002e0358003001241040d680010282498c0f082732b99000e00084710005001e02380070001000e050834d0012002c0d6806b00020ae415b856502fa06dc10d80c10c8a067c1189261028200fc326908b044e039c1778ebf0f46000a005c001056e002486487210e822da40d6800b24c200f421e9060801701ac00082b92116039c05e81ad0d7a00fc0db802d0e420adc2b280a1069a002486480472d7a10ac2f58029003e3b74bab8823101e0584010807124e2236c00594b320c1002e00082b702820c94197832b06ce020c49e40098012053c85d4009824201ac0008e3f2fa60adc15c81ad02fa06dcba1811905f60f04002802d08b204a40294007a74e4a7a002c1b700e5000e07a81068003000c0038001001600ec0db87f100121212001c003008a00048e2800b0006294c065857f0e7e00140739459054e0efa003c001000e0c7c01280cb0afe06b444a400780024714001800b000e001406280491da608ac0db92de80130004001800f00161af4857803f0a0e02da003c001238a002c0018007057a00c412588f1036e024a003c00b0002000c2c284232736109476986250c42039c00381e324064d0cad291a08003003c00880090006002c0d6817d036e009400d8093057a4e2c00e89590462000401b92bb12260b3c1cd838d0376062c184819a80032cf40738001180e02f45738c0b17ee28dc2fa95530f0647ca00ec00b057a000c012818f1312033c00e922d005e0524adf85e88037002c01281ad0022000c007873f16d21d0435e80ad12b200fc073818f0366243c14540118006003c2d687a50f460e8c3d3804b2a3a00440db82ef031200940a6824a801f086c00540098016003c2838959057a145c00481b72d6e00940c580e725760e5492e81d6801f0024001800b0b0a4e2c2a3853d12b206dc04d81f92a4200e408997288013000c00580090b0a14f402a40098006002c15e80b48007010400186470016001434a83cb0a0e086c15980090d7a02b44ac803f004a02142da40098082000c0db86470016001434a83cb057a019428b850704360acc94c8565001e05f40068ff70036013c02b80e7108e0a1c1a881ad017a5adc2da91c5048208dcb9a847b009a1be400b812100ba050409f80f300de0d0c2f687730011015e05996f080373a3412194de801f010400181b70036002c15e8065000a009439e800f01c20a140008241003242e2026c025003215b2007c0410006002c15e873d001e00940278517031606b40db8647000a1a541e5850704364a6407392bb0bf202a41ca804d00fe0a540a08088809b002c001800500820af4007821b0c8e1a541e5802501ce17e4054850725760e541cf8619000606b402081b700160af4032851701563c1c00c833b0c45006e32380410016000c002869507960af403285170a0e086c15992990aca00940d6873d0df2003c20f8173009a01fc3838c09039a05041d48c2f0ada0b2c11d836f003601a4b568089017a1dcc2da8c1708f617b425c88930fde09bc1bf404d8006010400582bd0e7a003c20f85170316086c0be80250c8e001434a83cb0a0e01341e88057121e017c9c8914b0552588202fc0e7257612640fb8395073e186202bc0030082002c15e873d001e191c026821b02fa28dc0d68025000a1a541e580650a0e4a6402b80e7257602ac7348e5101fe2f2a026c0410006002c15e873d001e145c10d80250c8e001434a83cb0a0e4a64026805701ce4aec1cd838d06120904347405781c20f72026c6f90c8e01040058003000a1a541e582bd00ca141c10d82b30aca243c00b96ad058a1dcc22f87970d1e391c100838d030604842da80bd08f6305c2f68009915e0dfa001c0410c8e002c2c2938b2db615348f496d10a4a0b34a6f80e7035a05f40db82770012001c05e8003009a1cf42518a2f0cda4edc02f93910b6211fc00b80dd038a4abc123810d000228dc02b8563030a018401485f517f2) (ReplayFast.packedGroup 6 0x1c0db80011a7a0adc182812e8027002c00481b70026264c5fc8021897e000c216847d001e165c2fa8289036e00346bc8015004a00848ac88131032223c44584b5242e163a010c1b702fa0404625808f0ca5004e0048124801700240db8d73000e06dc000801302b207842db81231af2002c09783bb2a8a206444581b70fa61b045ae8d528027001c0db8d3d1a9635a44c987d302562fca005c1b70fa6357a004c0090fc2000400582b70a4a003c0db8013060a480c1dc861d2aa6204c8a894b71bb1004e009800a803b001c097400b803a00243ed800f036e0bbc6fe800d001630a200ec009001e06dc0be82890036005401485be80370a2400381ad0002048c0068305057209f400d8141003a10242a786af043d00760128007036e05f408c836f2a063fc435980330eb5006e000830505120fd428e81530c9a089a004c00f07b2001c6da85c90036002466f97151be9006e00781b70026480c04b8d2c802700040ac812304b5002600c8013075a003c0db80091bf204a45a185911bd500260db817d035a0a2400a8021060a0f242b2836b001100561a7800080271efc0078007036e00041778123001a056417582ed0279003e00785ff002a06b40008059056e004a007c00f036e06b422c400f801e06b45b285ff002a06b400083fb0025003e00381ad036e006c58d8721002a003c22c401b8e42005400381ad00322dfc59f800d15d21b1406c401582fa06b450b401180020ae41598368801f00340af4007800e06dc0d68b270036004400381b7001e35e400e801500461efc3e9829b015e3562011c01d0036004400381b7001e35e41dd81ad003200bc011801b001e004400381b702fa010c6b2402f800e06dc6ad401d800e06dc000802d1af6006c00381b7001e35e40be83e7177e00546ad400f800209cc00381b71aca001c0db81ad164e003c00a8007036e356c0948305001a004400381b7017215a45fe83b700325cda007c0150022001c0db81ad001e356c6b28b27017235ea007c00f0da61b9400381b7035a00741de8141039206dc00080190c8a11ac001872b207a411c1b7866d0a9d00460be81b714ee001e003800102fa003c36f802d00221312003c011000e007e0be81b7172500460038011001e1b7c00a800104e606b45b28de92aa6204c8a896f51be9007600786df002a1b940db817d035a000414483050aca0adc11380088023004412b800102b200641d681b70bd600145a184110405004612b800102b2001c144802d05ee0ae4010400784ae06dc0be81ad00021c840088007003a007c22c81590053010c029401f800e1c840be84ca803b001c0be801d000e0044000872104ae06dc0d69553102645443f087db02ea0564185401d8fc22b1a003c01104ae001c000801902b205f40d68b59155e0f641cc4007801e1b9400680110e4206dc0be81ad0ad2006400e80070016086c22e8a17044e134c8c2401d8ad205f40d68a37243e2ba2008c1ad002200740068015169e002c606401d8e42095c0db8001003a0ae406a401d8e4216fa008c011002b1044000401184ae00040ac8dde801f000400e82b7057200a46ef8001003a0ae40d68029169e004415b81530812007c007802100161f840148001036e00440d6801d004a00540a984090572303c4c88bb48053004400e8001056e0ae40a98409003e003c01083ad036e06b4aa2881322a200a4b7a845880531f846fd4021875a06b45b28de92a8a204c8a896f500a1003e00881b71ae600740078000803f06dc0be8a77002200740be800102a61024265401d82fa0004208801d003e00841398a9e804300740be81b70002104400f8a6f00222a8c0d68a0f04ae002c51b800d154e1f4c1b48aa8803f0074008817d035a007c2e1801b004e008450a83351432001c0068a368043007400f85c30036009c008817d00422ac455f85930016297451b80b300524d8c2ce8a4b04a25572010c01d0036009c008817d001a0c1451b8021001605f43ed8aac804f06dc60f401f800209cc00f801d0002104c20a801102fa009c55683f91359009e013801f005e17d40b596f509b615a4094882110461fbc299842d000612947648864805f0074008817d035a285419a8007146e00345154027803a05f40d68a0d003e00740be8029004e28da014c16b003a05f400680b3013e2a6c549847b2dea136c2f89490804f007c00e800108261054008817d07f200843ed8a96804305f40058ab2803f00740db817d14da05f40db801d035a281c0b5801114ea000420882570bea00a48a888a923fa47fc51f8a61004229c405184db0ad2007c7158edd0a6622941c084af113d0086240800108261054013951101ca03842288020805305f40db801d002229d4000841104ae228400f827314e100861e58020803f05f40db84db0ad2007c27d86530ea614546bc87d306d229ea013c2572636128ca8880ef0f2209d200ec01d0ba5007e26d856909f9007600f85c5020200740db81ad0002024405981791026454418e8029004e2b6c5fe92a304e62fca014c011003a007c080831d0b8a02440bc881322a200040db81ad164a35dc95182731ac5009e008801d003e040418e80010822095c0db80271af2000411881b508ce000c398900a804f0edc0db81ad00021eac00c87d302b2008e6b481eb1685007e18e81b7003a))) (q (q (ReplayFast.packedGroup 4 0xeec3cf81590b6e0784012816b22b2204c40e886711fe00440bf87b100161af429a81a30e81004600281e1036e13d46ad400b836e2fe2004c027036e000c0008005056e105c6bc83bb02b216dc0f0801902fa046437b8653294a405c18c888906e900160db80051af235940068001000600b400381b702fa06b40154005804a00640138001000600b4007816b000e06dc3d585cb077604bc2f580050be22d0c00483e725465c5c4cb8d5b104220a407c80fb01fa0ae440a88f9062e005c5cc83df08fa5c3404880950ea6137c07387b1017a1b1c35f848d08621ff2004c001000600b40db8d7a8007000c0be81b714ee000c0be800917ce0024001817d0016006c265400b800605f400082b7060a132a004c01f000706dc0048d73000e00240db8d430012002c0088125000e003c0948525036e05f42cb847d097e000c21691930ffa02f4009808718a6095415781430df20f4c09d4013897e000c216800f07ce1bec09d40118016149400481b70512004c00d8d790022007400a8d48803b0eec007812900322d0a008c009036e002c2928013003635e42e5800f0be2004400e899300422fc42b48144802706dc0048d728017002400781b70002002c01180131a9e358c2fa82b7060a35e40148d5912ca480c67740298022002a011c00b0012) (ReplayFast.packedGroup 3 0xe646f64007801e006400283d90002001c00683fb0016204c8a896f51b56397c60b400b800a001caa98c0d1d7636a2004c00f000a0f640008003005a06dc0be87ab075e14fc3eb82c92aa625542f58813056e05648a88017296e47f459685f51a66126c090805b07e2269c9b480bd0f122da415840058002000c016800f000e06dc0be81ad004e006400282b7082e07840ac8d79025e167c2d0801708fa002400991590022204cba89151120204848fe93690ee635ec06d80b107ce2ddc8ae94bb001612b40ce4013836e00140f08757004d004600480070006000400282b7082e04bc00b847d001e17d401381b71af2)) (q (ReplayFast.packedGroup 2 0x1c5628aaf098200340ad9276800f0024007800507b20eb48a380070566000415c827b0bc60014001802d001e06dc8a896f523fe37f42eb896f1a42003445b850f1d46305c669837511222ee2004c1e1000f003c002800102fa00640048007158600341fd815b24ee2aba003c0050012006400783d9000e) (ReplayFast.packedGroup 0 0x640008005000600b4007817d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41954 : (runProg 6 (evenMask 217) (s41954,get4 s41954 0) p41954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h72 h76 h80 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s41954 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,Z7210,(R u1 Z4 1)⟩,⟨Z967,Z5059,Z967,Z967⟩,⟨(R u64 Z1619 64),Z5476,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u109 Z2421 109),(R (R Z5863 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3649,(R (R Z7506 u24 24) u88 88),(R u1 Z195 1)⟩,⟨Z1140,Z5152,Z1140,Z1140⟩,⟨(R u109 Z1906 109),Z5579,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2626,Z6258,Z2626,Z2626⟩⟩,⟨⟨(R u12 Z472 12),Z3880,Z7703,(R u12 Z472 12)⟩,⟨Z1354,Z5242,Z1354,Z1354⟩,⟨(R Z2160 u34 34),Z5671,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2802,Z6580,Z2802,Z2802⟩⟩,⟨⟨(R u80 Z708 80),Z4467,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1476 29),Z5345,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2279,(R Z5762 u103 103),Z2279,Z2279⟩,⟨(R Z3023 u60 60),(R Z6858 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,Z7261,(R u1 Z37 1)⟩,⟨Z992,(R Z5080 u103 103),Z992,Z992⟩,⟨(R u98 Z1757 98),Z5502,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u113 Z2506 113),Z5996,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3707,(R (R Z7569 u24 24) u88 88),(R u72 Z276 72)⟩,⟨Z1190,Z5173,Z1190,Z1190⟩,⟨(R u98 Z1969 98),Z5604,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2675 u124 124),Z6368,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z512,(R (R Z4178 u60 60) u124 124),(R Z7772 u104 104),Z512⟩,⟨Z1385,Z5262,Z1385,Z1385⟩,⟨(R u98 Z2182 98),(R (R Z5695 u60 60) u124 124),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2840,Z6726,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z757 80),Z4551,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1497 93),Z5381,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6973 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3531,(R (R (R Z7335 u24 24) u88 88) u104 104),(R u1 Z89 1)⟩,⟨Z1030,(R Z5107 u103 103),Z1030,Z1030⟩,⟨Z1800,Z5526,Z1800,Z1800⟩,⟨(R u49 Z2531 49),Z6074,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z315,Z3758,(R (R Z7638 u24 24) u88 88),Z315⟩,⟨(R u93 Z1281 93),Z5189,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2035,(R Z5628 u103 103),Z2035,Z2035⟩,⟨Z2748,(R (R Z6460 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R Z561 u76 76),Z4274,Z7819,(R Z561 u76 76)⟩,⟨Z1407,(R Z5286 u103 103),Z1407,Z1407⟩,⟨Z2219,Z5721,Z2219,Z2219⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6773,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4623 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1529 93),Z5410,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2334 45),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3216 64),Z7089,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3582,(R Z7371 u104 104),(R u65 Z127 65)⟩,⟨Z1091,Z5127,Z1091,Z1091⟩,⟨Z1837,(R (R Z5556 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u49 Z2586 49),(R (R Z6188 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3830,(R (R (R Z7665 u24 24) u88 88) u104 104),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1330,Z5215,Z1330,Z1330⟩,⟨(R u45 Z2096 45),(R (R Z5650 u60 60) u124 124),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2775,Z6498,Z2775,Z2775⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4383,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u12 Z1430 12),(R (R Z5304 u60 60) u124 124),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2240,Z5738,Z2240,Z2240⟩,⟨Z2989,(R (R Z6824 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z924,(R (R Z4682 u60 60) u124 124),Z924,Z924⟩,⟨(R u29 Z1566 29),Z5438,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2381,Z5841,Z2381,Z2381⟩,⟨(R u64 Z3279 64),Z7139,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3385,(R (R Z7231 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z971,Z5063,Z971,Z971⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R (R Z5485 u60 60) u103 103) u124 124),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u64 Z2441 64),(R (R Z5867 u60 60) u124 124),(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3674,(R (R Z7510 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R Z1145 u88 88),Z5158,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1928,(R (R Z5584 u60 60) u124 124),Z1928,Z1928⟩,⟨(R Z2650 u60 60),Z6266,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z492,Z3923,(R Z7708 u104 104),Z492⟩,⟨Z1358,Z5248,Z1358,Z1358⟩,⟨Z2165,Z5678,Z2165,Z2165⟩,⟨Z2817,Z6594,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4502 u60 60) u124 124),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1485 93),Z5357,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z5771 u60 60) u124 124),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3041,Z6869,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,Z7274,(R u1 Z43 1)⟩,⟨Z999,(R (R Z5085 u60 60) u124 124),Z999,Z999⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z5507 u60 60) u124 124),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2511 113),Z6012,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3716,(R (R Z7574 u24 24) u88 88),(R u72 Z284 72)⟩,⟨Z1194,Z5177,Z1194,Z1194⟩,⟨Z1983,Z5610,Z1983,Z1983⟩,⟨(R Z2680 u124 124),Z6408,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u12 Z519 12),Z4198,Z7777,(R u12 Z519 12)⟩,⟨Z1391,Z5266,Z1391,Z1391⟩,⟨Z2198,(R (R Z5699 u60 60) u124 124),Z2198,Z2198⟩,⟨Z2846,Z6753,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z807 80),Z4575,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1501 29),Z5388,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),(R (R Z5799 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6979 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3543,(R (R Z7341 u24 24) u88 88),(R u1 Z99 1)⟩,⟨(R Z1037 u88 88),(R (R Z5112 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5534 u103 103),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2552 113),Z6096,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z320,Z3762,(R (R (R Z7652 u24 24) u88 88) u104 104),Z320⟩,⟨(R u93 Z1293 93),Z5194,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2042,(R (R Z5635 u60 60) u124 124),Z2042,Z2042⟩,⟨Z2753,(R (R Z6467 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u12 Z567 12),Z4330,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1411,(R Z5291 u103 103),Z1411,Z1411⟩,⟨Z2224,(R Z5725 u103 103),Z2224,Z2224⟩,⟨(R u113 Z2927 113),Z6795,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1533 93),(R (R Z5416 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),(R Z5824 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3258 u128 128),Z7093,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3595,Z7378,Z139⟩,⟨Z1114,(R (R Z5135 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u98 Z1848 98),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2590 49),Z6198,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z406,Z3852,(R (R Z7670 u24 24) u88 88),Z406⟩,⟨Z1337,(R (R Z5219 u60 60) u124 124),Z1337,Z1337⟩,⟨(R u109 Z2116 109),(R Z5655 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2779,Z6506,Z2779,Z2779⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4411 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1444,Z5309,Z1444,Z1444⟩,⟨(R u12 Z2246 12),Z5742,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2993 u124 124),Z6832,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z928,(R (R Z4698 u60 60) u124 124),Z928,Z928⟩,⟨(R u93 Z1580 93),Z5443,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2385 45),(R (R Z5847 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3320,Z7152,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,Z7241,(R u65 Z25 65)⟩,⟨Z981,Z5067,Z981,Z981⟩,⟨(R u98 Z1749 98),Z5493,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2457 u16 16),Z5871,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z247,Z3682,Z7532,Z247⟩,⟨Z1160,Z5164,Z1160,Z1160⟩,⟨(R Z1946 u34 34),Z5592,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2654 u60 60),Z6280,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z504,Z4146,Z7713,Z504⟩,⟨Z1368,Z5252,Z1368,Z1368⟩,⟨Z2172,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2172,Z2172⟩,⟨Z2828,(R Z6608 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z741,Z4527,Z741,Z741⟩,⟨(R u93 Z1489 93),Z5367,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),Z5781,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3045,Z6887,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3495,(R (R Z7320 u24 24) u88 88),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1009,Z5096,Z1009,Z1009⟩,⟨Z1782,(R Z5513 u103 103),Z1782,Z1782⟩,⟨(R u113 Z2517 113),Z6046,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3724,(R Z7605 u104 104),(R u72 Z288 72)⟩,⟨(R Z1198 u88 88),Z5181,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1996,(R Z5617 u103 103),Z1996,Z1996⟩,⟨(R u113 Z2713 113),Z6426,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z551,Z4215,Z7784,Z551⟩,⟨Z1395,Z5272,Z1395,Z1395⟩,⟨Z2210,(R (R Z5705 u60 60) u124 124),Z2210,Z2210⟩,⟨(R u64 Z2854 64),Z6758,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4587,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1505 29),(R Z5395 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z5809,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3183,Z7054,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,Z7347,(R u1 Z103 1)⟩,⟨Z1042,Z5117,Z1042,Z1042⟩,⟨Z1823,(R (R Z5539 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6134,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3773,(R (R Z7656 u24 24) u88 88),(R u72 Z329 72)⟩,⟨Z1315,(R Z5200 u103 103),Z1315,Z1315⟩,⟨(R Z2053 u8 8),Z5639,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2764,(R (R Z6474 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4357 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1415,Z5296,Z1415,Z1415⟩,⟨Z2232,(R (R (R Z5729 u60 60) u103 103) u124 124),Z2232,Z2232⟩,⟨Z2942,Z6807,Z2942,Z2942⟩⟩,⟨⟨Z900,Z4651,Z900,Z900⟩,⟨Z1552,Z5426,Z1552,Z1552⟩,⟨(R u109 Z2358 109),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3263,(R (R (R Z7110 u24 24) u88 88) u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3616,(R (R Z7489 u24 24) u88 88),(R Z164 u8 8)⟩,⟨(R Z1119 u24 24),Z5142,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u98 Z1858 98),(R (R Z5569 u60 60) u124 124),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2604 113),Z6222,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R (R Z7675 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1344,Z5229,Z1344,Z1344⟩,⟨(R Z2133 u97 97),(R (R Z5660 u60 60) u124 124),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2783,Z6520,Z2783,Z2783⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4422,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5323,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2253,Z5746,Z2253,Z2253⟩,⟨(R Z2998 u124 124),Z6837,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z933,(R (R Z4711 u60 60) u124 124),Z933,Z933⟩,⟨(R u93 Z1590 93),Z5457,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2395 45),Z5853,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3335,(R Z7180 u104 104),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3455,Z7246,(R u65 Z31 65)⟩,⟨Z986,Z5071,Z986,Z986⟩,⟨(R u98 Z1753 98),Z5497,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u49 Z2490 49),Z5978,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z267,Z3689,Z7546,Z267⟩,⟨(R Z1172 u24 24),(R (R (R Z5169 u60 60) u103 103) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u98 Z1957 98),(R Z5600 u103 103),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2666,Z6350,Z2666,Z2666⟩⟩,⟨⟨(R Z508 u76 76),Z4162,Z7723,(R Z508 u76 76)⟩,⟨Z1380,Z5256,Z1380,Z1380⟩,⟨(R u98 Z2177 98),(R (R Z5690 u60 60) u124 124),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R Z2836 u103 103),Z6690,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4542 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5374 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3049 u124 124),Z6925,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3503,Z7327,(R u65 Z69 65)⟩,⟨Z1023,Z5100,Z1023,Z1023⟩,⟨Z1788,Z5521,Z1788,Z1788⟩,⟨(R u49 Z2523 49),(R (R Z6056 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z293,Z3737,(R (R Z7634 u24 24) u88 88),Z293⟩,⟨(R u29 Z1255 29),Z5185,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2003,(R (R Z5622 u60 60) u124 124),Z2003,Z2003⟩,⟨(R u113 Z2726 113),Z6440,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z557,(R (R Z4243 u60 60) u124 124),(R Z7803 u104 104),Z557⟩,⟨Z1402,Z5279,Z1402,Z1402⟩,⟨Z2214,(R (R Z5714 u60 60) u124 124),Z2214,Z2214⟩,⟨(R (R Z2888 u88 88) u128 128),Z6768,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4610 u60 60) u124 124),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1509 29),(R (R Z5405 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),(R (R Z5815 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3207 u128 128),(R (R Z7083 u24 24) u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3574,Z7363,(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z5123,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1827,(R (R Z5548 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2576 49),Z6171,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z340,Z3797,(R (R (R Z7661 u24 24) u88 88) u104 104),Z340⟩,⟨Z1323,Z5209,Z1323,Z1323⟩,⟨Z2083,(R (R Z5644 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2771,(R (R Z6482 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u12 Z581 12),Z4367,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u12 Z1421 12),(R (R Z5300 u60 60) u124 124),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2236,Z5734,Z2236,Z2236⟩,⟨(R Z2970 u60 60),(R (R Z6820 u24 24) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z920,(R (R Z4663 u60 60) u124 124),Z920,Z920⟩,⟨(R u29 Z1556 29),Z5434,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2362 109),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3272 64),Z7119,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3642,(R (R Z7501 u24 24) u88 88),(R u72 Z180 72)⟩,⟨Z1128,Z5146,Z1128,Z1128⟩,⟨(R Z1869 u104 104),(R (R Z5574 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2614 113),(R (R Z6246 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z459,Z3874,(R Z7697 u104 104),Z459⟩,⟨Z1348,Z5234,Z1348,Z1348⟩,⟨Z2152,Z5665,Z2152,Z2152⟩,⟨Z2787,(R Z6571 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4458 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1469 29),(R Z5332 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2263 u60 60),(R (R Z5750 u60 60) u124 124),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3018,Z6851,Z3018,Z3018⟩⟩,⟨⟨Z958,(R (R Z4727 u60 60) u124 124),Z958,Z958⟩,⟨(R u93 Z1594 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2409 109),Z5859,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3351,(R (R Z7203 u24 24) u88 88),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,Z7216,(R u1 Z8 1)⟩,⟨Z968,Z5060,Z968,Z968⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5478 u60 60) u124 124),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2424 109),Z5864,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3651,(R (R Z7507 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R Z1142 u88 88),(R (R Z5154 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1917 109),Z5580,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2628,Z6260,Z2628,Z2628⟩⟩,⟨⟨(R u12 Z475 12),Z3881,(R Z7705 u104 104),(R u12 Z475 12)⟩,⟨Z1355,Z5243,Z1355,Z1355⟩,⟨(R Z2161 u34 34),Z5674,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2805,Z6584,Z2805,Z2805⟩⟩,⟨⟨(R u80 Z709 80),Z4470,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1477 29),Z5347,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5763 u103 103),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3024 u60 60),(R Z6860 u104 104),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,(R Z7266 u104 104),(R u1 Z38 1)⟩,⟨Z993,Z5081,Z993,Z993⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z5503 u60 60) u124 124),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2507 113),(R Z6000 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3708,(R (R (R Z7570 u24 24) u88 88) u104 104),(R u72 Z277 72)⟩,⟨Z1191,Z5174,Z1191,Z1191⟩,⟨(R Z1974 u104 104),(R (R Z5605 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2676 u124 124),Z6378,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4179 u60 60) u124 124),(R Z7773 u104 104),(R u12 Z513 12)⟩,⟨Z1388,Z5263,Z1388,Z1388⟩,⟨Z2185,Z5696,Z2185,Z2185⟩,⟨Z2841,Z6743,Z2841,Z2841⟩⟩,⟨⟨Z776,(R Z4559 u103 103),Z776,Z776⟩,⟨(R u93 Z1498 93),Z5385,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),(R Z5794 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,(R (R Z7336 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z1031,Z5108,Z1031,Z1031⟩,⟨Z1801,Z5527,Z1801,Z1801⟩,⟨(R u113 Z2549 113),Z6078,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z316,Z3759,(R (R Z7639 u24 24) u88 88),Z316⟩,⟨(R u93 Z1286 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2036,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2036,Z2036⟩,⟨Z2749,(R (R (R Z6462 u24 24) u88 88) u104 104),Z2749,Z2749⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4302 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1408,(R Z5287 u103 103),Z1408,Z1408⟩,⟨Z2220,(R (R Z5722 u60 60) u124 124),Z2220,Z2220⟩,⟨Z2893,Z6774,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4627 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1530 93),Z5411,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2335 45),(R Z5821 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3237,Z7090,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R Z7372 u104 104),(R u65 Z128 65)⟩,⟨Z1095,Z5128,Z1095,Z1095⟩,⟨Z1838,(R Z5560 u103 103),Z1838,Z1838⟩,⟨(R u49 Z2587 49),Z6190,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3843,(R (R Z7667 u24 24) u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1333,Z5216,Z1333,Z1333⟩,⟨Z2107,(R (R Z5651 u60 60) u124 124),Z2107,Z2107⟩,⟨Z2776,Z6500,Z2776,Z2776⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4395,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R Z1435 u60 60),Z5306,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2241,Z5739,Z2241,Z2241⟩,⟨Z2990,(R (R Z6825 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z925,(R (R Z4683 u60 60) u124 124),Z925,Z925⟩,⟨(R u29 Z1567 29),Z5439,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2382,Z5842,Z2382,Z2382⟩,⟨(R u64 Z3280 64),(R Z7145 u104 104),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,(R (R Z7233 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z972,Z5064,Z972,Z972⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5490,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u64 Z2443 64),Z5868,(R u64 Z2443 64),(R u64 Z2443 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3675,Z7516,(R u65 Z233 65)⟩,⟨Z1146,Z5160,Z1146,Z1146⟩,⟨Z1939,(R (R Z5585 u60 60) u124 124),Z1939,Z1939⟩,⟨Z2651,Z6267,Z2651,Z2651⟩⟩,⟨⟨Z495,Z3935,(R Z7709 u104 104),Z495⟩,⟨Z1359,Z5249,Z1359,Z1359⟩,⟨Z2166,(R Z5681 u103 103),Z2166,Z2166⟩,⟨Z2818,Z6596,Z2818,Z2818⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4503 u60 60) u124 124),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1486 93),Z5358,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),(R (R Z5776 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3042,Z6871,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,Z7275,(R u65 Z62 65)⟩,⟨Z1003,Z5087,Z1003,Z1003⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5509,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2512 113),Z6034,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3718,(R (R Z7576 u24 24) u88 88),(R u72 Z285 72)⟩,⟨(R Z1195 u88 88),Z5178,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1984,Z5612,Z1984,Z1984⟩,⟨Z2681,Z6414,Z2681,Z2681⟩⟩,⟨⟨(R u12 Z522 12),Z4199,Z7778,(R u12 Z522 12)⟩,⟨Z1392,Z5267,Z1392,Z1392⟩,⟨Z2199,Z5701,Z2199,Z2199⟩,⟨(R u64 Z2848 64),Z6755,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4578 u60 60) u124 124),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1502 29),(R Z5392 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),(R (R Z5804 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,Z6985,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3555,Z7344,(R u1 Z100 1)⟩,⟨(R Z1038 u88 88),Z5113,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1815 u97 97),Z5535,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2553 113),Z6118,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3763,(R (R Z7653 u24 24) u88 88),(R Z322 u8 8)⟩,⟨(R u93 Z1299 93),Z5197,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2044,Z5636,Z2044,Z2044⟩,⟨Z2754,(R (R Z6468 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u12 Z568 12),Z4334,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1412,Z5293,Z1412,Z1412⟩,⟨Z2225,(R Z5726 u103 103),Z2225,Z2225⟩,⟨(R u113 Z2928 113),Z6800,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z883,(R (R (R Z4639 u60 60) u103 103) u124 124),Z883,Z883⟩,⟨(R u93 Z1534 93),Z5418,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2339 45),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3259 u128 128),(R (R Z7095 u24 24) u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3613,Z7379,Z141⟩,⟨(R Z1116 u24 24),Z5138,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1852,(R Z5564 u103 103),Z1852,Z1852⟩,⟨(R u49 Z2591 49),Z6200,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3854,(R (R Z7671 u24 24) u88 88),(R u1 Z408 1)⟩,⟨Z1341,Z5220,Z1341,Z1341⟩,⟨(R u109 Z2121 109),Z5657,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2780,Z6510,Z2780,Z2780⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4415,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1450,(R (R Z5310 u60 60) u124 124),Z1450,Z1450⟩,⟨Z2247,Z5743,Z2247,Z2247⟩,⟨(R Z2994 u124 124),Z6833,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z930,(R (R Z4699 u60 60) u124 124),Z930,Z930⟩,⟨(R u93 Z1581 93),Z5449,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),Z5849,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3325,Z7154,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3451,Z7242,(R u65 Z26 65)⟩,⟨Z983,Z5068,Z983,Z983⟩,⟨(R u98 Z1750 98),Z5494,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u80 Z2468 80),(R (R Z5872 u60 60) u124 124),(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z255,Z3683,Z7533,Z255⟩,⟨Z1167,(R Z5166 u103 103),Z1167,Z1167⟩,⟨Z1948,Z5593,Z1948,Z1948⟩,⟨Z2660,Z6284,Z2660,Z2660⟩⟩,⟨⟨Z505,Z4147,Z7716,Z505⟩,⟨Z1369,Z5253,Z1369,Z1369⟩,⟨Z2174,(R Z5685 u103 103),Z2174,Z2174⟩,⟨Z2831,(R Z6624 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R Z745 u16 16),Z4531,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1490 93),Z5368,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2304 45),Z5782,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3046 u124 124),(R (R Z6889 u24 24) u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,Z7321,(R u65 Z66 65)⟩,⟨Z1017,Z5097,Z1017,Z1017⟩,⟨Z1783,Z5516,Z1783,Z1783⟩,⟨(R u113 Z2519 113),Z6050,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3729,(R Z7607 u104 104),(R u72 Z289 72)⟩,⟨(R Z1199 u88 88),Z5182,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1998,Z5618,Z1998,Z1998⟩,⟨(R u113 Z2714 113),Z6432,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z554,(R Z4223 u103 103),(R Z7797 u104 104),Z554⟩,⟨Z1396,(R (R Z5274 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2211,(R (R Z5706 u60 60) u124 124),Z2211,Z2211⟩,⟨(R u64 Z2857 64),Z6759,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4594,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1506 29),(R (R Z5400 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z5810,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3202,(R (R Z7056 u24 24) u88 88),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3568,Z7348,(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),(R Z5119 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,Z5541,Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z6136,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3793,(R (R Z7657 u24 24) u88 88),(R u72 Z331 72)⟩,⟨Z1316,Z5202,Z1316,Z1316⟩,⟨(R Z2054 u8 8),(R (R Z5640 u60 60) u124 124),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2768,(R (R Z6476 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4358 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u12 Z1416 12),Z5297,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2233,(R Z5731 u103 103),Z2233,Z2233⟩,⟨Z2946,Z6812,Z2946,Z2946⟩⟩,⟨⟨Z906,Z4658,Z906,Z906⟩,⟨Z1553,Z5427,Z1553,Z1553⟩,⟨(R u109 Z2359 109),(R Z5831 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3266 64),(R (R Z7111 u24 24) u88 88),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3618,Z7490,(R u72 Z173 72)⟩,⟨Z1120,Z5143,Z1120,Z1120⟩,⟨(R u98 Z1859 98),Z5571,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2605 113),Z6224,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R (R Z7679 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1345,Z5230,Z1345,Z1345⟩,⟨Z2136,Z5661,Z2136,Z2136⟩,⟨Z2784,Z6522,Z2784,Z2784⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4426,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z5324 u60 60) u124 124),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u12 Z2255 12),(R (R Z5747 u60 60) u124 124),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2999,(R Z6848 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z934,(R (R Z4722 u60 60) u124 124),Z934,Z934⟩,⟨(R u93 Z1591 93),Z5458,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2396 45),(R (R Z5854 u60 60) u124 124),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3337,Z7181,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3456,(R Z7257 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨Z988,Z5074,Z988,Z988⟩,⟨(R u98 Z1754 98),Z5499,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u49 Z2492 49),(R (R Z5982 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3691,Z7552,(R Z269 u8 8)⟩,⟨Z1174,(R Z5170 u103 103),Z1174,Z1174⟩,⟨Z1960,Z5601,Z1960,Z1960⟩,⟨Z2667,(R (R Z6354 u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨(R Z509 u76 76),Z4163,(R Z7769 u104 104),(R Z509 u76 76)⟩,⟨Z1381,Z5259,Z1381,Z1381⟩,⟨Z2178,Z5691,Z2178,Z2178⟩,⟨(R Z2837 u103 103),Z6694,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z750,(R (R Z4543 u60 60) u124 124),Z750,Z750⟩,⟨(R u93 Z1494 93),Z5376,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),(R Z5790 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3050 u124 124),(R (R Z6947 u24 24) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3505,Z7329,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1024,Z5102,Z1024,Z1024⟩,⟨Z1789,Z5522,Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z6058,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z298,Z3738,(R (R (R Z7635 u24 24) u88 88) u104 104),Z298⟩,⟨(R u29 Z1260 29),Z5186,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2031,Z5623,Z2031,Z2031⟩,⟨Z2731,(R (R Z6450 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z558,Z4247,(R Z7804 u104 104),Z558⟩,⟨Z1403,Z5280,Z1403,Z1403⟩,⟨Z2215,(R Z5717 u103 103),Z2215,Z2215⟩,⟨(R (R Z2889 u88 88) u104 104),Z6770,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z830,(R (R Z4611 u60 60) u124 124),Z830,Z830⟩,⟨(R u29 Z1510 29),Z5406,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),(R Z5817 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3208 u128 128),Z7084,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,Z7364,(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,Z5550,Z1828,Z1828⟩,⟨(R u49 Z2577 49),Z6172,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z343,Z3799,(R (R (R Z7662 u24 24) u88 88) u104 104),Z343⟩,⟨Z1327,Z5211,Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z5645,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2772,(R (R Z6484 u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u12 Z585 12),Z4370,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1424,Z5301,Z1424,Z1424⟩,⟨Z2237,(R (R Z5735 u60 60) u124 124),Z2237,Z2237⟩,⟨Z2978,(R (R (R Z6821 u24 24) u88 88) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z921,Z4667,Z921,Z921⟩,⟨(R u29 Z1557 29),(R Z5435 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2363 109),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3273 64),Z7121,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3644,(R (R Z7503 u24 24) u88 88),(R u72 Z186 72)⟩,⟨Z1131,Z5147,Z1131,Z1131⟩,⟨Z1871,Z5576,Z1871,Z1871⟩,⟨(R u113 Z2615 113),(R (R Z6248 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3875,Z7698,(R u12 Z460 12)⟩,⟨Z1349,Z5236,Z1349,Z1349⟩,⟨(R Z2157 u34 34),Z5667,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2795,(R Z6572 u104 104),Z2795,Z2795⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4459 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1470 29),Z5335,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2269,(R (R Z5751 u60 60) u124 124),Z2269,Z2269⟩,⟨(R Z3020 u60 60),Z6853,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z959,Z4731,Z959,Z959⟩,⟨(R u93 Z1595 93),Z5462,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2411 109),(R (R Z5860 u60 60) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3352,Z7204,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R (R Z7227 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z969,Z5061,Z969,Z969⟩,⟨(R u80 Z1638 80),(R Z5483 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2433 u103 103),Z5865,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R u65 Z226 65),Z3671,(R (R Z7508 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R Z1143 u88 88),Z5155,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5581 u60 60) u124 124),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2647,(R Z6264 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z478,Z3884,(R Z7706 u104 104),Z478⟩,⟨Z1356,(R (R Z5244 u60 60) u124 124),Z1356,Z1356⟩,⟨(R Z2162 u34 34),Z5675,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2807,Z6586,Z2807,Z2807⟩⟩,⟨⟨(R u80 Z710 80),Z4471,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1483 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R (R Z5765 u60 60) u103 103) u124 124),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3037,Z6863,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,(R Z7267 u104 104),(R u1 Z40 1)⟩,⟨Z997,Z5083,Z997,Z997⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5504,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2508 113),Z6006,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z281,Z3710,(R (R Z7571 u24 24) u88 88),Z281⟩,⟨Z1192,(R (R Z5175 u60 60) u124 124),Z1192,Z1192⟩,⟨Z1978,Z5606,Z1978,Z1978⟩,⟨(R Z2678 u124 124),(R (R Z6402 u24 24) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u12 Z517 12),Z4183,(R Z7774 u104 104),(R u12 Z517 12)⟩,⟨Z1389,Z5264,Z1389,Z1389⟩,⟨Z2189,Z5697,Z2189,Z2189⟩,⟨Z2843,Z6748,Z2843,Z2843⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4563,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1499 93),Z5386,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),Z5796,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6975 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,(R (R Z7337 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1035,Z5110,Z1035,Z1035⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5529 u60 60) u124 124),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2550 113),Z6080,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z317,Z3760,(R (R Z7640 u24 24) u88 88),Z317⟩,⟨(R u93 Z1287 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2038,Z5632,Z2038,Z2038⟩,⟨Z2750,(R (R (R Z6464 u24 24) u88 88) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R Z563 u76 76),Z4318,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1409,(R Z5288 u103 103),Z1409,Z1409⟩,⟨Z2222,Z5723,Z2222,Z2222⟩,⟨(R u49 Z2895 49),Z6793,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4633 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z5412 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),(R Z5822 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3254,Z7091,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R Z7373 u104 104),(R u65 Z129 65)⟩,⟨Z1101,Z5132,Z1101,Z1101⟩,⟨(R u98 Z1846 98),(R Z5561 u103 103),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u49 Z2588 49),Z6191,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3847,(R (R Z7668 u24 24) u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1335,Z5217,Z1335,Z1335⟩,⟨(R u109 Z2110 109),Z5652,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2777,(R Z6502 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4399,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1440,(R (R Z5307 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2242,(R (R Z5740 u60 60) u124 124),Z2242,Z2242⟩,⟨Z2991,Z6830,Z2991,Z2991⟩⟩,⟨⟨Z926,Z4687,Z926,Z926⟩,⟨(R u29 Z1568 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),(R (R Z5844 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3284 64),(R Z7146 u104 104),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,Z7239,(R u65 Z22 65)⟩,⟨Z979,(R Z5065 u103 103),Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5491 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u64 Z2449 64),(R (R Z5869 u60 60) u124 124),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R u65 Z239 65),Z3679,Z7518,(R u65 Z239 65)⟩,⟨(R Z1147 u88 88),(R (R Z5162 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1940,Z5589,Z1940,Z1940⟩,⟨(R Z2652 u60 60),Z6270,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z502,Z4123,(R Z7710 u104 104),Z502⟩,⟨Z1360,(R Z5250 u103 103),Z1360,Z1360⟩,⟨(R u98 Z2170 98),(R Z5682 u103 103),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2820,(R Z6604 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z722,Z4507,Z722,Z722⟩,⟨(R u93 Z1487 93),Z5359,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z5779,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3043,Z6874,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,Z7284,(R u65 Z63 65)⟩,⟨Z1004,Z5088,Z1004,Z1004⟩,⟨Z1765,Z5510,Z1765,Z1765⟩,⟨(R u113 Z2514 113),Z6036,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3719,Z7581,(R u72 Z286 72)⟩,⟨(R Z1196 u88 88),Z5179,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1987,(R (R Z5614 u60 60) u124 124),Z1987,Z1987⟩,⟨(R u49 Z2682 49),Z6416,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z531,Z4210,Z7782,Z531⟩,⟨Z1393,(R Z5269 u103 103),Z1393,Z1393⟩,⟨Z2205,(R (R Z5702 u60 60) u124 124),Z2205,Z2205⟩,⟨(R u64 Z2851 64),(R Z6756 u104 104),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4579 u60 60) u124 124),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1503 29),(R Z5393 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),Z5807,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3169 64),(R Z7011 u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3563,(R Z7345 u104 104),(R u1 Z101 1)⟩,⟨(R Z1040 u88 88),Z5114,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5537,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R (R Z6122 u24 24) u88 88),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3764,(R (R Z7654 u24 24) u88 88),(R Z323 u8 8)⟩,⟨Z1304,Z5198,Z1304,Z1304⟩,⟨Z2051,Z5637,Z2051,Z2051⟩,⟨Z2762,(R (R Z6470 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u12 Z569 12),Z4347,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1413,Z5294,Z1413,Z1413⟩,⟨Z2229,(R Z5727 u103 103),Z2229,Z2229⟩,⟨(R u113 Z2933 113),Z6801,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z894,(R Z4643 u103 103),Z894,Z894⟩,⟨(R u93 Z1535 93),Z5419,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),(R Z5826 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3260 u128 128),(R (R Z7107 u24 24) u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3614,Z7380,(R u12 Z155 12)⟩,⟨(R Z1117 u24 24),(R Z5140 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1853,Z5567,Z1853,Z1853⟩,⟨(R u113 Z2602 113),(R Z6204 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3855,(R (R Z7673 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1342,Z5225,Z1342,Z1342⟩,⟨(R u109 Z2122 109),Z5658,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2781,Z6512,Z2781,Z2781⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4418,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1460 u76 76),(R (R Z5311 u60 60) u124 124),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u12 Z2249 12),(R (R Z5744 u60 60) u124 124),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2995 u124 124),Z6834,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z931,(R (R Z4709 u60 60) u124 124),Z931,Z931⟩,⟨(R u93 Z1582 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2393 45),(R (R Z5850 u60 60) u124 124),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3327,(R (R Z7176 u24 24) u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,Z7243,(R u65 Z28 65)⟩,⟨Z984,Z5069,Z984,Z984⟩,⟨(R u98 Z1751 98),Z5495,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u80 Z2474 80),(R (R Z5907 u24 24) u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z256,Z3684,Z7536,Z256⟩,⟨(R Z1169 u24 24),(R Z5167 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1949 u34 34),(R (R Z5595 u60 60) u124 124),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2661,Z6286,Z2661,Z2661⟩⟩,⟨⟨(R Z506 u76 76),Z4150,Z7718,(R Z506 u76 76)⟩,⟨Z1370,Z5254,Z1370,Z1370⟩,⟨Z2175,(R Z5686 u103 103),Z2175,Z2175⟩,⟨(R Z2834 u103 103),Z6639,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z746 u16 16),Z4534,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1491 93),Z5369,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2306 45),(R (R Z5783 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3047 u124 124),(R (R Z6920 u24 24) u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,(R Z7324 u104 104),(R u65 Z67 65)⟩,⟨Z1018,Z5098,Z1018,Z1018⟩,⟨Z1786,Z5517,Z1786,Z1786⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6052,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z290,Z3733,(R Z7610 u104 104),Z290⟩,⟨Z1200,Z5183,Z1200,Z1200⟩,⟨Z1999,Z5619,Z1999,Z1999⟩,⟨(R u113 Z2719 113),Z6434,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z555,Z4227,(R Z7799 u104 104),Z555⟩,⟨Z1400,Z5275,Z1400,Z1400⟩,⟨Z2212,Z5707,Z2212,Z2212⟩,⟨Z2867,Z6760,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z819 80),Z4599,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1507 29),Z5401,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),(R (R Z5811 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3205 u128 128),Z7057,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3569,Z7351,(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),Z5121,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,(R Z5543 u103 103),Z1825,Z1825⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6148,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3794,(R (R Z7658 u24 24) u88 88),(R u72 Z332 72)⟩,⟨Z1321,Z5203,Z1321,Z1321⟩,⟨(R Z2055 u8 8),Z5642,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2769,(R (R Z6478 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4359 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1418,Z5298,Z1418,Z1418⟩,⟨Z2234,Z5732,Z2234,Z2234⟩,⟨Z2953,Z6813,Z2953,Z2953⟩⟩,⟨⟨Z907,Z4659,Z907,Z907⟩,⟨(R u29 Z1554 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3267 64),(R (R Z7112 u24 24) u88 88),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3619,Z7495,(R u72 Z174 72)⟩,⟨(R Z1121 u24 24),Z5144,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u98 Z1860 98),Z5572,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2612 113),Z6228,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R (R Z7680 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1346,Z5231,Z1346,Z1346⟩,⟨Z2139,Z5662,Z2139,Z2139⟩,⟨Z2785,Z6528,Z2785,Z2785⟩⟩,⟨⟨Z671,Z4442,Z671,Z671⟩,⟨(R (R Z1465 u76 76) u124 124),Z5328,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u12 Z2257 12),Z5748,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3011,Z6849,Z3011,Z3011⟩⟩,⟨⟨Z936,(R (R Z4723 u60 60) u124 124),Z936,Z936⟩,⟨(R u93 Z1592 93),Z5459,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2397 45),(R (R Z5857 u60 60) u124 124),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3339,Z7183,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3458,Z7259,Z35⟩,⟨Z989,Z5075,Z989,Z989⟩,⟨(R u98 Z1755 98),(R (R Z5500 u60 60) u124 124),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u49 Z2496 49),(R (R Z5984 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3694,Z7554,(R Z270 u8 8)⟩,⟨Z1186,(R Z5171 u103 103),Z1186,Z1186⟩,⟨(R u98 Z1967 98),Z5602,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2670,(R (R Z6356 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨Z510,Z4167,(R Z7770 u104 104),Z510⟩,⟨Z1383,(R Z5260 u103 103),Z1383,Z1383⟩,⟨(R u98 Z2179 98),Z5693,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z2838 u103 103),(R (R Z6719 u24 24) u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 Z755 80),Z4547,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1495 93),Z5378,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),(R Z5791 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3051,Z6948,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3506,(R (R Z7332 u24 24) u88 88),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1025,Z5103,Z1025,Z1025⟩,⟨Z1791,(R Z5524 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2526 49),Z6060,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3741,(R (R Z7636 u24 24) u88 88),Z300⟩,⟨(R u29 Z1261 29),(R (R Z5187 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2032,(R Z5625 u103 103),Z2032,Z2032⟩,⟨Z2734,(R (R Z6452 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R Z559 u76 76),Z4250,(R Z7805 u104 104),(R Z559 u76 76)⟩,⟨Z1404,Z5281,Z1404,Z1404⟩,⟨Z2217,Z5719,Z2217,Z2217⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z6771 u104 104),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4615,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),Z5408,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2332 45),(R Z5818 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3209,Z7086,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3577,Z7365,(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z5125,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,Z5553,Z1835,Z1835⟩,⟨(R u49 Z2578 49),Z6184,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3800,(R (R (R Z7663 u24 24) u88 88) u104 104),(R Z352 u103 103)⟩,⟨Z1328,Z5213,Z1328,Z1328⟩,⟨(R u45 Z2090 45),Z5646,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2773,(R (R Z6486 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4374,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u12 Z1425 12),Z5302,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2238,Z5736,Z2238,Z2238⟩,⟨Z2979,(R (R Z6822 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z922,Z4671,Z922,Z922⟩,⟨(R u29 Z1564 29),Z5436,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2364 109),Z5839,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3274 64),(R Z7137 u104 104),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3645,(R (R (R Z7504 u24 24) u88 88) u104 104),(R Z191 u76 76)⟩,⟨Z1138,(R Z5149 u103 103),Z1138,Z1138⟩,⟨(R u45 Z1873 45),Z5577,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2616 113),Z6250,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z470 12),Z3878,Z7699,(R u12 Z470 12)⟩,⟨Z1350,Z5238,Z1350,Z1350⟩,⟨(R Z2158 u34 34),(R (R Z5669 u60 60) u124 124),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2796,Z6576,Z2796,Z2796⟩⟩,⟨⟨(R Z695 u16 16),Z4463,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1473 29),Z5336,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2270,Z5752,Z2270,Z2270⟩,⟨(R Z3021 u60 60),(R Z6856 u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z960,Z5057,Z960,Z960⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨(R u109 Z2412 109),(R (R Z5861 u60 60) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3353,Z7206,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3382,(R (R (R Z7230 u24 24) u88 88) u104 104),(R u65 Z19 65)⟩,⟨Z970,Z5062,Z970,Z970⟩,⟨(R u80 Z1644 80),(R Z5484 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2435,(R (R Z5866 u60 60) u124 124),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z227 65),Z3672,(R (R Z7509 u24 24) u88 88),(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),Z5156,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,Z5582,Z1924,Z1924⟩,⟨(R Z2649 u60 60),Z6265,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z491,Z3885,(R Z7707 u104 104),Z491⟩,⟨Z1357,Z5247,Z1357,Z1357⟩,⟨(R u98 Z2164 98),(R (R Z5677 u60 60) u124 124),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2815,Z6590,Z2815,Z2815⟩⟩,⟨⟨(R u80 Z711 80),Z4491,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1484 93),Z5353,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5767 u103 103),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3038,Z6864,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R Z7268 u104 104),(R u1 Z41 1)⟩,⟨Z998,Z5084,Z998,Z998⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5506 u60 60) u124 124),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2510 113),Z6008,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z283,Z3715,(R (R Z7572 u24 24) u88 88),Z283⟩,⟨Z1193,Z5176,Z1193,Z1193⟩,⟨Z1981,Z5607,Z1981,Z1981⟩,⟨(R Z2679 u124 124),(R (R Z6404 u24 24) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u12 Z518 12),Z4187,Z7776,(R u12 Z518 12)⟩,⟨Z1390,(R (R Z5265 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2197,Z5698,Z2197,Z2197⟩,⟨(R u64 Z2845 64),(R (R Z6752 u24 24) u88 88),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 Z806 80),Z4567,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1500,(R (R Z5387 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u109 Z2320 109),Z5797,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6976 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3542,(R (R Z7339 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R Z1036 u88 88),Z5111,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5531,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6094,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z319,Z3761,(R (R Z7641 u24 24) u88 88),Z319⟩,⟨(R u93 Z1292 93),Z5192,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,Z5633,Z2041,Z2041⟩,⟨Z2751,(R (R Z6466 u24 24) u88 88),Z2751,Z2751⟩⟩,⟨⟨Z564,Z4326,Z564,Z564⟩,⟨Z1410,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1410,Z1410⟩,⟨Z2223,Z5724,Z2223,Z2223⟩,⟨(R u113 Z2921 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4635 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z5415 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),(R Z5823 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3255,Z7092,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3594,(R Z7375 u104 104),(R u65 Z130 65)⟩,⟨Z1112,Z5133,Z1112,Z1112⟩,⟨(R u98 Z1847 98),(R Z5562 u103 103),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2589 49),Z6192,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3849,(R (R Z7669 u24 24) u88 88),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1336,Z5218,Z1336,Z1336⟩,⟨(R u109 Z2115 109),Z5654,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2778,(R Z6504 u104 104),Z2778,Z2778⟩⟩,⟨⟨Z618,(R (R Z4410 u60 60) u124 124),Z618,Z618⟩,⟨Z1441,Z5308,Z1441,Z1441⟩,⟨Z2243,Z5741,Z2243,Z2243⟩,⟨Z2992,(R Z6831 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z927,Z4691,Z927,Z927⟩,⟨(R u29 Z1569 29),Z5442,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2384 45),Z5845,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3319,(R Z7147 u104 104),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,(R Z7240 u104 104),(R u65 Z24 65)⟩,⟨Z980,Z5066,Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5492,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u64 Z2452 64),(R (R Z5870 u60 60) u124 124),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z244,Z3680,Z7520,Z244⟩,⟨Z1148,Z5163,Z1148,Z1148⟩,⟨(R Z1945 u34 34),(R Z5590 u103 103),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R Z2653 u60 60),Z6278,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z503,Z4138,Z7712,Z503⟩,⟨Z1362,Z5251,Z1362,Z1362⟩,⟨(R u98 Z2171 98),(R Z5683 u103 103),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2822,(R Z6606 u104 104),Z2822,Z2822⟩⟩,⟨⟨Z724,Z4510,Z724,Z724⟩,⟨(R u93 Z1488 93),(R (R Z5360 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2300 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3044,Z6875,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,(R (R Z7308 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z1005,(R Z5094 u103 103),Z1005,Z1005⟩,⟨Z1770,Z5512,Z1770,Z1770⟩,⟨(R u113 Z2515 113),Z6038,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3721,Z7582,(R u72 Z287 72)⟩,⟨(R Z1197 u88 88),(R (R Z5180 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1990,Z5615,Z1990,Z1990⟩,⟨(R u113 Z2708 113),(R Z6418 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z550,Z4214,Z7783,Z550⟩,⟨Z1394,Z5270,Z1394,Z1394⟩,⟨Z2209,Z5703,Z2209,Z2209⟩,⟨Z2852,Z6757,Z2852,Z2852⟩⟩,⟨⟨(R u80 Z813 80),Z4583,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1504 29),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),(R (R Z5808 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3171 64),Z7039,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,Z7346,(R u1 Z102 1)⟩,⟨(R Z1041 u88 88),Z5116,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1818,Z5538,Z1818,Z1818⟩,⟨(R u113 Z2555 113),(R (R Z6124 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3767,(R (R Z7655 u24 24) u88 88),(R u72 Z328 72)⟩,⟨Z1307,Z5199,Z1307,Z1307⟩,⟨(R Z2052 u8 8),Z5638,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2763,(R (R Z6472 u24 24) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u12 Z573 12),Z4355,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1414,(R (R Z5295 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2230,(R Z5728 u103 103),Z2230,Z2230⟩,⟨(R u113 Z2934 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z897,(R Z4647 u103 103),Z897,Z897⟩,⟨(R u93 Z1536 93),(R Z5423 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2357 109),(R Z5827 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3261 u128 128),(R (R Z7109 u24 24) u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3615,Z7381,(R u12 Z161 12)⟩,⟨(R Z1118 u24 24),Z5141,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1854,Z5568,Z1854,Z1854⟩,⟨(R u113 Z2603 113),Z6216,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3857,(R (R Z7674 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1343,(R Z5227 u103 103),Z1343,Z1343⟩,⟨(R u109 Z2128 109),Z5659,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2782,Z6516,Z2782,Z2782⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4419,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5312,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u12 Z2251 12),Z5745,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2996 u124 124),Z6836,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z932,(R (R Z4710 u60 60) u124 124),Z932,Z932⟩,⟨(R u93 Z1583 93),Z5452,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2394 45),(R (R Z5851 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3333,Z7177,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3454,Z7245,(R u65 Z29 65)⟩,⟨Z985,(R (R Z5070 u60 60) u124 124),Z985,Z985⟩,⟨(R u98 Z1752 98),(R (R Z5496 u60 60) u124 124),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R Z2482 u104 104) u128 128),Z5974,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z265,Z3688,Z7537,Z265⟩,⟨(R Z1170 u24 24),(R Z5168 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u98 Z1956 98),Z5597,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2664,Z6288,Z2664,Z2664⟩⟩,⟨⟨(R Z507 u76 76),Z4151,Z7719,(R Z507 u76 76)⟩,⟨Z1374,(R (R Z5255 u60 60) u124 124),Z1374,Z1374⟩,⟨(R u98 Z2176 98),Z5688,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2835,Z6666,Z2835,Z2835⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4541 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5370 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2312 45),(R (R Z5786 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3048 u124 124),Z6921,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3501,Z7325,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1019,(R (R Z5099 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1787,(R (R Z5518 u60 60) u124 124),Z1787,Z1787⟩,⟨Z2522,(R (R Z6054 u24 24) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z291,Z3735,Z7618,Z291⟩,⟨Z1254,(R (R Z5184 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2001,Z5620,Z2001,Z2001⟩,⟨(R u113 Z2720 113),Z6436,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z556,(R (R Z4242 u60 60) u124 124),(R Z7801 u104 104),Z556⟩,⟨Z1401,(R Z5277 u103 103),Z1401,Z1401⟩,⟨Z2213,Z5712,Z2213,Z2213⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z6767 u24 24) u88 88),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4607,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1508 29),Z5404,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,(R (R Z5814 u60 60) u124 124),Z2329,Z2329⟩,⟨(R Z3206 u128 128),Z7082,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R Z7362 u104 104),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),Z5122,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1826,Z5545,Z1826,Z1826⟩,⟨Z2575,Z6156,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z334 72),Z3795,(R (R (R Z7660 u24 24) u88 88) u104 104),(R u72 Z334 72)⟩,⟨Z1322,(R (R Z5205 u60 60) u124 124),Z1322,Z1322⟩,⟨(R Z2056 u8 8),Z5643,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2770,(R (R Z6480 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u12 Z580 12),Z4363,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u12 Z1419 12),Z5299,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2235,Z5733,Z2235,Z2235⟩,⟨Z2965,(R (R Z6818 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z908,(R (R Z4662 u60 60) u124 124),Z908,Z908⟩,⟨(R u29 Z1555 29),Z5432,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2361 109),(R Z5834 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3268 64),(R (R Z7114 u24 24) u88 88),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3620,Z7496,(R u72 Z179 72)⟩,⟨Z1127,(R (R Z5145 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1864,Z5573,Z1864,Z1864⟩,⟨(R u113 Z2613 113),Z6244,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z455,Z3873,(R (R Z7683 u24 24) u88 88),Z455⟩,⟨Z1347,(R (R Z5232 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2146,(R Z5664 u103 103),Z2146,Z2146⟩,⟨Z2786,(R Z6570 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R Z692 u16 16),Z4447,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1468 29),Z5330,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2260 12),Z5749,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3017,Z6850,Z3017,Z3017⟩⟩,⟨⟨Z941,(R (R Z4726 u60 60) u124 124),Z941,Z941⟩,⟨(R u93 Z1593 93),Z5460,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2398 45),Z5858,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3341,Z7202,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3460,Z7260,(R u1 Z36 1)⟩,⟨Z991,Z5077,Z991,Z991⟩,⟨(R u98 Z1756 98),Z5501,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u49 Z2505 49),Z5986,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3706,(R (R Z7567 u24 24) u88 88),(R u72 Z275 72)⟩,⟨Z1187,Z5172,Z1187,Z1187⟩,⟨(R u98 Z1968 98),Z5603,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2673,Z6358,Z2673,Z2673⟩⟩,⟨⟨(R Z511 u76 76),Z4175,(R Z7771 u104 104),(R Z511 u76 76)⟩,⟨Z1384,Z5261,Z1384,Z1384⟩,⟨(R u98 Z2180 98),Z5694,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R Z2839 u103 103),Z6720,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z756 80),Z4550,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1496 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),(R Z5792 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6971 u24 24) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3528,(R (R Z7334 u24 24) u88 88),Z88⟩,⟨Z1029,Z5104,Z1029,Z1029⟩,⟨Z1799,Z5525,Z1799,Z1799⟩,⟨(R u49 Z2529 49),Z6066,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z314,Z3756,(R (R Z7637 u24 24) u88 88),Z314⟩,⟨Z1278,Z5188,Z1278,Z1278⟩,⟨Z2033,(R Z5627 u103 103),Z2033,Z2033⟩,⟨Z2742,(R (R Z6458 u24 24) u88 88),Z2742,Z2742⟩⟩,⟨⟨(R Z560 u76 76),Z4251,(R Z7809 u104 104),(R Z560 u76 76)⟩,⟨Z1406,(R (R Z5282 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2218,Z5720,Z2218,Z2218⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6772,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4619,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),(R Z5819 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3211,Z7088,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,(R Z7370 u104 104),(R u65 Z126 65)⟩,⟨(R u93 Z1088 93),Z5126,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1836,Z5554,Z1836,Z1836⟩,⟨(R u49 Z2579 49),(R (R Z6186 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3823,(R (R (R Z7664 u24 24) u88 88) u104 104),(R u72 Z380 72)⟩,⟨Z1329,(R Z5214 u103 103),Z1329,Z1329⟩,⟨(R u45 Z2095 45),(R (R Z5647 u60 60) u124 124),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2774,(R (R Z6488 u24 24) u88 88),Z2774,Z2774⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4378,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u12 Z1427 12),Z5303,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2239,Z5737,Z2239,Z2239⟩,⟨Z2982,(R (R Z6823 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z923,(R (R Z4681 u60 60) u124 124),Z923,Z923⟩,⟨(R u29 Z1565 29),Z5437,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2365 109),(R (R Z5840 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3278 64),Z7138,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨Z194,Z3647,(R (R Z7505 u24 24) u88 88),Z194⟩,⟨Z1139,Z5150,Z1139,Z1139⟩,⟨(R u109 Z1905 109),(R (R Z5578 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),Z6252,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3879,Z7700,(R u12 Z471 12)⟩,⟨Z1353,(R Z5239 u103 103),Z1353,Z1353⟩,⟨Z2159,Z5670,Z2159,Z2159⟩,⟨Z2797,Z6578,Z2797,Z2797⟩⟩,⟨⟨Z696,Z4466,Z696,Z696⟩,⟨(R u29 Z1474 29),(R (R Z5337 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2273,(R (R Z5758 u60 60) u124 124),Z2273,Z2273⟩,⟨(R Z3022 u60 60),(R Z6857 u104 104),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z962,Z5058,Z962,Z962⟩,⟨(R u64 Z1613 64),(R (R Z5470 u60 60) u124 124),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u109 Z2420 109),Z5862,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3357,Z7209,Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41954 ok41954)
