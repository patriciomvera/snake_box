import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s30707 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375437) (lf 155653) (lf 155653)) (node (lf 417827) (lf 1080980466318344259) (lf 417827) (lf 417827)) (node (lf 869299194305118384) (lf 7379508364282998194206) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 9372026963314640552008) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 774708755769425936) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 8855301925681393827856) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 105565330604086) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 78074720927756) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1225005488064790536) (lf 1144021518205829148) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 31339638579237) (lf 8855220865286147522584) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117540287063797563540) (lf 8855337969871575646252) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443547861) (lf 9076626827968315326484) (lf 16443547861) (lf 16443547861))) (node (node (lf 118209782210711) (lf 900818886352986164) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526453) (lf 7527055294175667142684) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 7896125296833490157620) (lf 1827037) (lf 1827037)) (node (lf 3293449) (lf 2015350) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3539287) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1144046259834699888) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 8265006123018195828766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 9372026969911710318676) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049483) (lf 810731500307120152) (lf 95118293049483) (lf 95118293049483)) (node (lf 96218744414351) (lf 7379400274593406222360) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629957) (lf 117661166649416) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584177088541573222) (lf 96766418878476) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 945853788350218387) (lf 1008893184392585246) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702322458773) (lf 7896071238244798824472) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 7084360467899201519662) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 6789149499130388987926) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945329673) (lf 954863187500105782) (lf 48929945329673) (lf 48929945329673)) (node (lf 104466222563498) (lf 7822284264148849655836) (lf 104466222563498) (lf 104466222563498)) (node (lf 6241755165) (lf 8265006136212335362102) (lf 6241755165) (lf 6241755165)) (node (lf 3408159) (lf 8781695110963702595632) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7231862348606289805445) (lf 3178857) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 9371657637358869921808) (lf 11611234443) (lf 11611234443)) (node (lf 14430052551) (lf 8855401012569777553438) (lf 14430052551) (lf 14430052551)) (node (lf 15638257831) (lf 82472499068936) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980976582794) (lf 1080947480969371672) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416605713) (lf 8855148807692109463576) (lf 35737416605713) (lf 35737416605713)) (node (lf 130855441318030) (lf 131956428636256) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114718383) (lf 96766553096206) (lf 17114718383) (lf 17114718383))) (node (node (lf 117108257235077) (lf 14228676692) (lf 117108257235077) (lf 117108257235077)) (node (lf 93694038668630720082395158) (lf 9371900836136794882072) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348761) (lf 8855301942174068244526) (lf 53332287348761) (lf 53332287348761)) (node (lf 135256306679992) (lf 96768029491236) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 119309428007049) (lf 954868679756505152) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058205) (lf 9371900838335818137628) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 9371954895824997842998) (lf 15101321431) (lf 15101321431)) (node (lf 3359023) (lf 118760409858116) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 40133852274697) (lf 40133852274697)) (node (lf 90673421238057828838834188) (lf 9371720687753653223440) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12101460469257547055112) (lf 105564793733166) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16175145161) (lf 7969786148149640167432) (lf 16175145161) (lf 16175145161))) (node (node (lf 10671480971) (lf 878307490923020316) (lf 10671480971) (lf 10671480971)) (node (lf 8855301943827497320592) (lf 7084324427007554584600) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 102762089264516544363790356) (lf 7379517379178834346028) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507124957360) (lf 9002686729286012026900) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 47832447000599) (lf 963864884029186092) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 100066027552796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 9371909855430677545006) (lf 15101272277) (lf 15101272277)) (node (lf 1040497) (lf 129754720993336) (lf 1040497) (lf 1040497))) (node (node (lf 120958896808084) (lf 954873077803057219) (lf 120958896808084) (lf 120958896808084)) (node (lf 12953575583) (lf 123155906297886) (lf 12953575583) (lf 12953575583)) (node (lf 15101313244) (lf 9371900858127027437632) (lf 15101313244) (lf 15101313244)) (node (lf 3391803) (lf 129757942218856) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 1008923970718318659) (lf 1466531) (lf 1466531)) (node (lf 106115490054320) (lf 9371756724247253647390) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990851) (lf 9371900864724097204300) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 963849490866397200) (lf 1155085) (lf 1155085)) (node (lf 26941189349415) (lf 9371846788543219826704) (lf 26941189349415) (lf 26941189349415)) (node (lf 1925323) (lf 117659958689846) (lf 1925323) (lf 1925323)) (node (lf 132507057823949) (lf 90169349013516) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 97316510998665) (lf 810734798842003486) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987412517) (lf 7527082313574408159256) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834291348) (lf 8265060173910305767468) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023543) (lf 108861583835156) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900690) (lf 963877534721294388) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499763) (lf 7084360458003596869660) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 7896161325630509187124) (lf 1827019) (lf 1827019)) (node (lf 3490065) (lf 8707836070477622345764) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360903) (lf 7379382255796850196496) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377215173) (lf 7896107270340352737310) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 9372026976508780085344) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743109) (lf 864774695835664408) (lf 95117487743109) (lf 95117487743109)) (node (lf 7010555477762724118670) (lf 8855139800492854706200) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990904631520952460) (lf 116561923440716) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203907735783) (lf 108861046964236) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46731190542357) (lf 1144001175226966046) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 7822320290746845429784) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 9371756733043346669614) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372058511608756486326) (lf 101165136543766) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10330573011789929414664) (lf 963877534855512118) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575901) (lf 9371810766343270563868) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 8265042165009354391606) (lf 15101304989) (lf 15101304989)) (node (lf 3522847) (lf 8707746009480191049784) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 105562780467216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503909063) (lf 9372026940224896368670) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 9076473698983914684424) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603766799) (lf 1144021517937393688) (lf 25840603766799) (lf 25840603766799)) (node (lf 106114751783085) (lf 98966247473176) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 7527055302971760164908) (lf 1728595) (lf 1728595)) (node (lf 7584211049) (lf 134149948997646) (lf 7584211049) (lf 7584211049))) (node (node (lf 117110136348821) (lf 15033720928) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407757334) (lf 8855446045267516456984) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972287513) (lf 8265042160611307880494) (lf 48933972287513) (lf 48933972287513)) (node (lf 134155989614776) (lf 101166210285606) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 7969822186296669536392) (lf 963877535526600768) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362592311) (lf 8855446047466539712540) (lf 4362592311) (lf 4362592311)) (node (lf 1827031) (lf 7896107289032050409536) (lf 1827031) (lf 1827031)) (node (lf 3162419) (lf 135253084520516) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110511187370119) (lf 3416479) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304007577771) (lf 9371729694952907980816) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906183) (lf 123156980039726) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 107761266884616) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222791) (lf 954852741669879836) (lf 11745222791) (lf 11745222791)) (node (lf 3691421747) (lf 7895981166252251250712) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400518164) (lf 8855256905078282829868) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662547) (lf 101165002326036) (lf 16443662547) (lf 16443662547))) (node (node (lf 118207768879251) (lf 810743601377476654) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 116558702215196) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272265) (lf 7084369478396991160372) (lf 15101272265) (lf 15101272265)) (node (lf 8523620417) (lf 118760409858116) (lf 8523620417) (lf 8523620417))) (node (node (lf 1288063580368977934) (lf 1080973874818842696) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 17114325175) (lf 7527046288075924013086) (lf 17114325175) (lf 17114325175)) (node (lf 876645) (lf 8855446067257749012544) (lf 876645) (lf 876645)) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 10773348927598900822020) (lf 1080987066810892384) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 680003) (lf 7896026205547059920926) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 8855446073854818779212) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957921293) (lf 702645107102547992) (lf 24740957921293) (lf 24740957921293)) (node (lf 25841409253391) (lf 9371954874934276915216) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 109964048269376) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218402152652) (lf 1146892) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 96766755192972) (lf 878307491057238046) (lf 96766755192972) (lf 96766755192972)) (node (lf 64325255864341) (lf 7084369463003828371480) (lf 64325255864341) (lf 64325255864341)) (node (lf 103366625961301253300994070) (lf 8855392013067104190508) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114783987) (lf 96767089967126) (lf 17114783987) (lf 17114783987))) (node (node (lf 1253401) (lf 1080971125033140276) (lf 1253401) (lf 1253401)) (node (lf 417835) (lf 8264952078723155656732) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 9371909858729212428340) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 129753513033766) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 85771570872336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747289221) (lf 8265060166213724373022) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041038983332) (lf 78074452492296) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552868493) (lf 954852741401444376) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715618958) (lf 6420178589958019465240) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062970472097415308) (lf 139651667968076) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735727) (lf 129751768203276) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516071190675) (lf 12080930868) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772796967) (lf 9371846792941266337816) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076770979996205891734) (lf 8264961095818015064110) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577798361) (lf 118757322850326) (lf 16577798361) (lf 16577798361))) (node (node (lf 84122774184073) (lf 1144014369366499382) (lf 84122774184073) (lf 84122774184073)) (node (lf 499765) (lf 7822338307344378200092) (lf 499765) (lf 499765)) (node (lf 1008927826794610844) (lf 8855355989767643299894) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3260709) (lf 9002902921859335503928) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3342703) (lf 11208351879) (lf 11208351879)) (node (lf 26941055082509) (lf 123154966773776) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166964805) (lf 109962706092076) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621353597059760200) (lf 107761266884616) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96216999387275) (lf 13087506460) (lf 96216999387275) (lf 96216999387275)) (node (lf 132504104607919) (lf 112160387203096) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916691) (lf 9371729710346070769708) (lf 14295916691) (lf 14295916691)) (node (lf 7584161841) (lf 7969786151448175050766) (lf 7584161841) (lf 7584161841))) (node (node (lf 7822230218758660702340) (lf 16107724912) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669463) (lf 6715326497336932417564) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441764505) (lf 8265060175009817395246) (lf 119311441764505) (lf 119311441764505)) (node (lf 2089087) (lf 1441840) (lf 2089087) (lf 2089087))) (node (node (lf 1279055281468375052) (lf 1080969474624847936) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4228309039) (lf 95668115193886) (lf 4228309039) (lf 4228309039)) (node (lf 1826975) (lf 7822338327135587500096) (lf 1826975) (lf 1826975)) (node (lf 3522869) (lf 127556637229126) (lf 3522869) (lf 3522869)))) (node (node (node (lf 684626317392527492) (lf 3539325) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130304007577765) (lf 8855247882485865283600) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502109321) (lf 105565196386356) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 8707754990291166740488) (lf 16040943787) (lf 16040943787))) (node (node (lf 9346855575561) (lf 963856087936163868) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282405043) (lf 6641611576436974796824) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 7822284272944942678060) (lf 117112149942421) (lf 117112149942421)) (node (lf 1108019665060905138) (lf 127553281785876) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 100615582834823) (lf 1008901984982138926) (lf 100615582834823) (lf 100615582834823)) (node (lf 1405158271937314840) (lf 139648446742556) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 8265118743802991411352) (lf 7527136372163099492404) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1729451533659799616) (lf 118760544075846) (lf 1729451533659799616) (lf 1729451533659799616))) (node (node (lf 10551960982613777367054) (lf 963882476215304259) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9371810785588483047582) (lf 8855211861385427648542) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892581) (lf 8265060189303468556360) (lf 1892581) (lf 1892581)) (lf 3506497)))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 810742502000967812) (lf 1144037459110920259) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1728707) (lf 7379562407478526738462) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 8855401042256591503444) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217805837) (lf 711652308504789016) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169894) (lf 6346382606463792283672) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124504285601153036) (lf 123158187999296) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1080994217999302828) (lf 134149814779916) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12013707411) (lf 954849988058832926) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 9371765728147973521432) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038389123694614) (lf 9371909854331165917228) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783959) (lf 127553416003606) (lf 17114783959) (lf 17114783959))) (node (node (lf 31337759301641) (lf 864791188510081078) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548459) (lf 8264961085922410414108) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 7379562420672666271798) (lf 6241820749) (lf 6241820749)) (node (lf 3473693) (lf 107763951239216) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 3154485291) (lf 9371648630159615164432) (lf 3154485291) (lf 3154485291)) (node (lf 8412670170696942895236) (lf 8265096195010743402526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 81372987424776) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552966797) (lf 1008895936929988632) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695688749) (lf 7526983234382605828120) (lf 62125695688749) (lf 62125695688749)) (node (lf 14966907023) (lf 139652204838996) (lf 14966907023) (lf 14966907023)) (node (lf 16040943791) (lf 6493929531958414721038) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321931657349) (lf 13423370312) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508519) (lf 8855355973274968883224) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348821) (lf 7527136368864564609070) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443580601) (lf 134150485868566) (lf 16443580601) (lf 16443580601))) (node (node (lf 119307280507017) (lf 918839888039215168) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559221) (lf 9371864809538799108124) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 8265105215404137693238) (lf 6510338079) (lf 6510338079)) (node (lf 3375405) (lf 134152767569976) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13356032135) (lf 3228023) (lf 13356032135) (lf 13356032135)) (node (lf 90671650296583557193433100) (lf 6641602564839673528336) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745221) (lf 123156845821996) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404873) (lf 134149546344456) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96217938927759) (lf 819740898585133084) (lf 96217938927759) (lf 96217938927759)) (node (lf 132503030833297) (lf 131951596797976) (lf 132503030833297) (lf 132503030833297)) (node (lf 8929188018558074372242) (lf 8264952087519248678956) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057856689) (lf 6124994653782087483412) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 30238247673875) (lf 864785697394393132) (lf 30238247673875) (lf 30238247673875)) (node (lf 7010591510958326464662) (lf 8855148809891132719132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384969) (lf 8855392014166615818286) (lf 14564384969) (lf 14564384969)) (node (lf 140204243271870) (lf 134152230699056) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10478164998020038557708) (lf 1144019866924638272) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8523341871) (lf 109961766567966) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348696) (lf 9371864829330008408128) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506487) (lf 8707836089169320017990) (lf 3506487) (lf 3506487)))) (node (node (node (lf 900803498022609030) (lf 3506559) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130303739076749) (lf 8855256889685120040976) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 117659824472116) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584194605) (lf 135249057988616) (lf 7584194605) (lf 7584194605))) (node (node (lf 10035244958226898321416) (lf 1080953531236483100) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16308953267) (lf 7527055291976643887128) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 9371810775139363586092) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852433461) (lf 6789149498030877360148) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171532435) (lf 819754099167117364) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719513) (lf 8264916049926136627228) (lf 106115288719513) (lf 106115288719513)) (node (lf 778323) (lf 8855301945472603127860) (lf 778323) (lf 778323)) (node (lf 3350935) (lf 1900648) (lf 3350935) (lf 3350935))) (node (node (lf 122058542669966) (lf 1144026463994478659) (lf 122058542669966) (lf 122058542669966)) (node (lf 11806208975238779568176) (lf 8264925058224903012382) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876131) (lf 9371900862525073948744) (lf 1876131) (lf 1876131)) (lf 3162439))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 1144030864524427348) (lf 1351843) (lf 1351843)) (node (lf 106115624304824) (lf 7896017198347805163550) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 7896161338824648720460) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 819734301515366416) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 9371810759746200797200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 109963377180726) (lf 1679563) (lf 1679563)) (node (lf 132507057873101) (lf 7969633027961332547596) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 79724190736521) (lf 10940039198) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579221) (lf 9371729699350954491928) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834406036) (lf 9371846803936382615596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547829) (lf 7305793440084505690132) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782145159) (lf 954862087988478004) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416622745) (lf 8264925057125391384604) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 8265060178308352278580) (lf 1810643) (lf 1810643)) (node (lf 3375377) (lf 127557845188696) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 30239724199943) (lf 5756068777307456864272) (lf 30239724199943) (lf 30239724199943)) (node (lf 117111747322053) (lf 8855301933377975222302) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 8855446079352376918102) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093899) (lf 819744752580083736) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403384971407) (lf 7526974227183351070744) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793800333) (lf 123158724870216) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735787) (lf 7969786150348663422988) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1220629) (lf 1008913529518686238) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 8265006119719660945432) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 7379508373079091216430) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310421687) (lf 91269531746326) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 48932092846101) (lf 954863182198366262) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 7896071240443822080028) (lf 1548349) (lf 1548349)) (node (lf 761885) (lf 8855301946572114755638) (lf 761885) (lf 761885)) (node (lf 3440927) (lf 8781713125362212110384) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 94567664025616) (lf 15772000427) (lf 15772000427)) (node (lf 13490512007) (lf 9371909846634584522782) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 7969669054559328321544) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980775231620) (lf 1080971123154092056) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 9371657641756916432920) (lf 62126769446957) (lf 62126769446957)) (node (lf 130856783528078) (lf 139653010145376) (lf 130856783528078) (lf 130856783528078)) (node (lf 9372026984762366017710) (lf 101164599672846) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136316053) (lf 14362632278) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855654) (lf 8265105198911463276568) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106505241) (lf 9371810776238875213870) (lf 48934106505241) (lf 48934106505241)) (node (lf 135256306548920) (lf 1343524) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 828746454143238280) (lf 954870336271843392) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12684992669) (lf 8265105201110486532124) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 9372026953419035902006) (lf 1843423) (lf 1843423)) (node (lf 3408175) (lf 127556503011396) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9740205143286557491204) (lf 3219847) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90673421238059478307602444) (lf 7084333429808762830864) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119310502125765) (lf 112161863598126) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080992019110461640) (lf 101164197019656) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745222795) (lf 900805692213452828) (lf 11745222795) (lf 11745222795)) (node (lf 1080969475564880016) (lf 7379472332187444281368) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 102762974726248130400632852) (lf 7822239236948668891180) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132506990739632) (lf 90169885884436) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 47832447049751) (lf 1008900880973979692) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 105563585773596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 8855446057362144362542) (lf 14564368585) (lf 14564368585)) (node (lf 1040481) (lf 130854232637496) (lf 1040481) (lf 1040481))) (node (node (lf 120958896808076) (lf 954873085252239432) (lf 120958896808076) (lf 120958896808076)) (node (lf 17114341567) (lf 131951999451166) (lf 17114341567) (lf 17114341567)) (node (lf 15101313240) (lf 8265105220901695832128) (lf 15101313240) (lf 15101313240)) (node (lf 3473723) (lf 130857722298476) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3539277) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 1008923977362178134) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 7084369466302363254814) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 8265105227498765598796) (lf 1990819) (lf 1990819))) (node (node (lf 15944059559947) (lf 1008895936393117712) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941189316623) (lf 9371864802941729341456) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663115) (lf 123157516910646) (lf 1663115) (lf 1663115)) (node (lf 132507057823917) (lf 91268860657676) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 792713258540826760) (lf 819741998096760862) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64324987412501) (lf 8264952076524132401176) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 9371864818334892130348) (lf 1761367) (lf 1761367)) (node (lf 69826975162423) (lf 127553281785876) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 7896026202252887867526) (lf 1008905279020367907) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499755) (lf 7379508363183486566428) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 8265096207105371308084) (lf 1728715) (lf 1728715)) (node (lf 3522833) (lf 9002983975657512042532) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 7526956208386795044880) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111478853765) (lf 8855337962174994251806) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 76974940848136) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787525) (lf 878307490654584856) (lf 112709673787525) (lf 112709673787525)) (node (lf 8781505959783715651750) (lf 9371648634557661675544) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062962225558880396) (lf 117661435084876) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194343) (lf 8707754992490189996044) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801155093) (lf 11544059948) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 7896107267041817853976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 7084369475098456277038) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896681) (lf 107762206408726) (lf 16577896681) (lf 16577896681))) (node (node (lf 10330573028832560988180) (lf 1008906383028650038) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 532541) (lf 7822320292945868685340) (lf 532541) (lf 532541)) (node (lf 14832804045) (lf 9371846809433940754486) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 9002893914660080746552) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3162479) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 112159850332176) (lf 1417261) (lf 1417261)) (node (lf 14430036103) (lf 95669054717996) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 90169080578056) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750411) (lf 734173611149213724) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318524526737) (lf 100065759117336) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839167571) (lf 7895990184446622285868) (lf 5839167571) (lf 5839167571)) (node (lf 7584210993) (lf 135249460641806) (lf 7584210993) (lf 7584210993))) (node (node (lf 6641530511650192507012) (lf 15033172035) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730988573316399126) (lf 9371954879332323426328) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287234073) (lf 8855337970971087274030) (lf 53332287234073) (lf 53332287234073)) (node (lf 958573) (lf 1359910) (lf 958573) (lf 958573))) (node (node (lf 972878684850667656) (lf 1008911880586788928) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362592303) (lf 9371954881531346681884) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 8265042170506912530496) (lf 17114587351) (lf 17114587351)) (node (lf 3375413) (lf 8707836088069808390212) (lf 3375413) (lf 3375413)))) (node (node (node (lf 84122371432581) (lf 3441021) (lf 84122371432581) (lf 84122371432581)) (node (lf 95119232770189) (lf 7084360451406527102992) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125705) (lf 131953073193006) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726091) (lf 7969876220142187741192) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745353871) (lf 954848888547205148) (lf 11745353871) (lf 11745353871)) (node (lf 3691405331) (lf 8264916047727113371672) (lf 3691405331) (lf 3691405331)) (node (lf 119311307530437) (lf 9371765739143089799212) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880275) (lf 107762072190996) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301511) (lf 878301994572759086) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558553) (lf 117658213859356) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622395033) (lf 8264961099116549947444) (lf 123709622395033) (lf 123709622395033)) (node (lf 925793) (lf 129755526299716) (lf 925793) (lf 925793))) (node (node (lf 1288081172555022350) (lf 1144024264971190339) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12819226783) (lf 7822194193255813709854) (lf 12819226783) (lf 12819226783)) (node (lf 942181) (lf 9371954901322555981888) (lf 942181) (lf 942181)) (lf 3408193)))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 1080987063388209219) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 8264961087021922041886) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 9371954907919625748556) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143965709) (lf 734172511369134104) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049810471) (lf 9372026932528314974224) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124504285601153092) (lf 112163071557696) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1080994218402152620) (lf 127552744914956) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 96766755192968) (lf 900806791725080606) (lf 96766755192968) (lf 96766755192968)) (node (lf 64324987297813) (lf 7896026202248525037592) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 9371900847131911159852) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880279) (lf 101165136543766) (lf 16577880279) (lf 16577880279))) (node (node (lf 13745439023113) (lf 1144013272338382900) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371881738282) (lf 8855247889082935050268) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6510321741) (lf 8855446060660679245876) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 134151559610406) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 6420169578360718196752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172896167502018) (lf 8855355976573503766558) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274567) (lf 7969633025762309292040) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049477) (lf 954846689523949592) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 6641539518842936737816) (lf 1450033) (lf 1450033)) (node (lf 16040681671) (lf 117661971955796) (lf 16040681671) (lf 16040681671)) (node (lf 16175194287) (lf 8707908114877520871436) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108257235091) (lf 12215148598) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796951) (lf 7822338305145354944536) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061472918) (lf 8855256906177794457646) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577798329) (lf 127553416003606) (lf 16577798329) (lf 16577798329))) (node (node (lf 101715094462613) (lf 900825489529700416) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094009373) (lf 7896125283639350624284) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 9371864823832450269238) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 118759604551736) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416805) (lf 131951059927056) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259987013) (lf 112161729380396) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621357445551800392) (lf 1114120) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 9731956875) (lf 774704902311346204) (lf 9731956875) (lf 9731956875)) (node (lf 132503030849681) (lf 116558433779736) (lf 132503030849681) (lf 132503030849681)) (node (lf 16309215443) (lf 7084360466799689891884) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 107761669537806) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7822230220957683957892) (lf 17046986878) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 100617327796375) (lf 7084261378811794538524) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509769) (lf 9371864819434403758126) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800687) (lf 118759067680816) (lf 8523800687) (lf 8523800687))) (node (node (lf 1279072873654419468) (lf 1080969471201927232) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4228309023) (lf 98966650126366) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 7896125303430559924288) (lf 17114587295) (lf 17114587295)) (node (lf 3359031) (lf 129755660517446) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7379382255801213173892) (lf 3359103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915728511117) (lf 9371756716550672252944) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107668906121) (lf 109963242962996) (lf 128107668906121) (lf 128107668906121)) (node (lf 1071986469458493610) (lf 118756383326216) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 26939175854093) (lf 1008895937198424092) (lf 26939175854093) (lf 26939175854093)) (node (lf 12148170899) (lf 6715398552731947221016) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 7896071249239915102252) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007157) (lf 129752305074196) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879239) (lf 1008901980485607470) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719541) (lf 6420241642551826022428) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 7822284277342989189172) (lf 778333) (lf 778333)) (node (lf 3187075) (lf 129755660517446) (lf 3187075) (lf 3187075))) (node (node (lf 104464276177038) (lf 1008918477656555596) (lf 104464276177038) (lf 104464276177038)) (node (lf 1581121) (lf 9371720695450234617886) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 9371864833728054919240) (lf 1925349) (lf 1925349)) (lf 3522881)))) (node (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 1026919682631049378) (lf 1144037463741677664) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1613893) (lf 7527136360068471586846) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 9371909876321398472788) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321394720907) (lf 10939990040) (lf 86321394720907) (lf 86321394720907)) (node (lf 91277957943850287122169870) (lf 6420169582758764707864) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939107644646129676) (lf 131954281152576) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 135249326424076) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 963857187447791646) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 7379562404179991855128) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 8855446056262632734764) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783927) (lf 129752439291926) (lf 17114783927) (lf 17114783927))) (node (node (lf 48929945346057) (lf 878307492667850806) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564851) (lf 9371765730346996776988) (lf 1564851) (lf 1564851)) (node (lf 761941) (lf 7527136373262611120182) (lf 761941) (lf 761941)) (node (lf 3490077) (lf 108863462883376) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (node (lf 3154468875) (lf 86871082516496) (lf 3154468875) (lf 3154468875)) (node (lf 8412670172895966150788) (lf 8855392005370522796062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 9002677715489687502856) (lf 16040927463) (lf 16040927463))) (node (node (lf 6346382602072256233604) (lf 1008889885857701912) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622097) (lf 7822131139562495524888) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040648847) (lf 123159664394326) (lf 16040648847) (lf 16040648847)) (node (lf 17114718439) (lf 6789077437138304417806) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516339658901) (lf 13691543628) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508503) (lf 9371864807339775852568) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106603593) (lf 7822284274044454305838) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443449529) (lf 135249997512726) (lf 16443449529) (lf 16443449529))) (node (node (lf 101715094446217) (lf 918839882200670272) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 7896161312436369653788) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 8855401025763917086774) (lf 8523604055) (lf 8523604055)) (node (lf 3391789) (lf 8707836081472738623544) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 7084324422609508073488) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166948361) (lf 131952938975276) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257865) (lf 7969741112153366380552) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671497359) (lf 878301993364799516) (lf 10671497359) (lf 10671497359)) (node (lf 132504104607889) (lf 139648178307096) (lf 132504104607889) (lf 132504104607889)) (node (lf 1744981) (lf 8855247897879028072492) (lf 1744981) (lf 1744981)) (node (lf 132507124990184) (lf 6789077440436839301140) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 30238650343447) (lf 864785690951942188) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 9371657643955939688476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441666201) (lf 9371900848231422787630) (lf 119311441666201) (lf 119311441666201)) (node (lf 140204243140798) (lf 108863999754296) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 103914386137229) (lf 1144021520621748288) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341855) (lf 112160789856286) (lf 8523341855) (lf 8523341855)) (node (lf 123709958095064) (lf 7896161332227578953792) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522871) (lf 127557845188696) (lf 3522871) (lf 3522871)))) (node (node (node (lf 900803498022609028) (lf 3277185) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 6936768500368374268044) (lf 9371765723749927010320) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262138234951729288) (lf 123157382692916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722466349) (lf 8707836055084459556872) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1224988445433233416) (lf 1080949679992627228) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16308920467) (lf 7822203197156533583896) (lf 16308920467) (lf 16308920467)) (node (lf 121510330671253) (lf 7822320301741961707564) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724904574675183108148) (lf 7231916391796985692180) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118209782145171) (lf 819754092724666420) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526455) (lf 8855211860285916020764) (lf 12953526455) (lf 12953526455)) (node (lf 778315) (lf 9371810779537410097204) (lf 778315) (lf 778315)) (node (lf 3449251) (lf 1933420) (lf 3449251) (lf 3449251))) (node (node (lf 999903581552427150) (lf 1144026468625399884) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115691389105) (lf 8855220868584682405918) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925351) (lf 8855401035659521736776) (lf 1925351) (lf 1925351)) (lf 3375433))))) (node (node (node (node (node (lf 1106053) (lf 3440973) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 1144030862041055299) (lf 1368227) (lf 1368227)) (node (lf 106115624304816) (lf 8264952079822667284510) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925315) (lf 8265096220299510841420) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 864780748316999696) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 7822320286348798918672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772262603) (lf 112162400469046) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 81373255860236) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 97316511015053) (lf 774706001822973982) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325255864371) (lf 7084360455804573614104) (lf 64325255864371) (lf 64325255864371)) (node (lf 9002984002601856041108) (lf 7822338316140471222316) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443416757) (lf 107762072190996) (lf 16443416757) (lf 16443416757))) (node (node (lf 6715326495144419672198) (lf 954862082686738484) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526425) (lf 8855220867485170778140) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 8855355988668131672116) (lf 1810635) (lf 1810635)) (node (lf 3408145) (lf 129757942218856) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 83572547584016) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840344261) (lf 9371810767442782191646) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 9371954913417183887446) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835723) (lf 819738699561877528) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 7895909108658213191704) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 131954818023496) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194347) (lf 101164465455116) (lf 16175194347) (lf 16175194347))) (node (node (lf 29139004465171) (lf 1080950779504255006) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 8855301930079440338968) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164807) (lf 8264952088618760306734) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323383) (lf 8781397859094644441110) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 48932092846089) (lf 954870335600754742) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575925) (lf 8265006121918684200988) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 9371810780636921724982) (lf 15101305045) (lf 15101305045)) (node (lf 3473695) (lf 7305793459875714990136) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3260777) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 95667175669776) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 8855446048566051340318) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 8559964864919107715080) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980976582788) (lf 1144003925751349272) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 62125695672337) (lf 94568200896536) (lf 62125695672337) (lf 62125695672337)) (node (lf 130856783495310) (lf 139654083887216) (lf 130856783495310) (lf 130856783495310)) (node (lf 1974385) (lf 1163278) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626117) (lf 14362001475) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 8855401009271242670104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332425) (lf 7822320302841473335342) (lf 53332287332425) (lf 53332287332425)) (node (lf 1108019664322756792) (lf 118758262374436) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 972861642219094152) (lf 963875884313002048) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 864795044384964764) (lf 8855401011470265925660) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114603743) (lf 7527172407557188288576) (lf 17114603743) (lf 17114603743)) (node (lf 3457327) (lf 129755526299716) (lf 3457327) (lf 3457327)))) (node (node (node (lf 84122371432583) (lf 3375485) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318390292645) (lf 8264925050528321617936) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147973) (lf 116559910174766) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 8707691939896383438856) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911367) (lf 900827138327379996) (lf 96217938911367) (lf 96217938911367)) (node (lf 1080969475564863632) (lf 7527046284777389129752) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 102762974708232082422267924) (lf 7896026213243641315372) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852679219) (lf 91269397528596) (lf 7852679219) (lf 7852679219))) (node (node (lf 87421443301523) (lf 1080971124496269356) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515577) (lf 109961632350236) (lf 1515577) (lf 1515577)) (node (lf 119311307448473) (lf 9371954891426951331886) (lf 119311307448473) (lf 119311307448473)) (node (lf 1040449) (lf 108864805060676) (lf 1040449) (lf 1040449))) (node (node (lf 990895282651824268) (lf 963880284506996808) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12819292335) (lf 139648580960286) (lf 12819292335) (lf 12819292335)) (node (lf 15101296856) (lf 8855401031261475225664) (lf 15101296856) (lf 15101296856)) (node (lf 3506491) (lf 9003074076237361938520) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 1080981565829988419) (lf 55528894341157) (lf 55528894341157)) (node (lf 581699) (lf 7379517371482252951582) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 8855401037858544992332) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944059559941) (lf 1008885487811190800) (lf 15944059559941) (lf 15944059559941)) (node (lf 61026184060967) (lf 9371900831738748370960) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 131953610063926) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 96766418878476) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 79724123619464) (lf 864780749256523806) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638464533) (lf 8855247886883911794712) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 7896161321232462676012) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 9002983966861419020308) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7896026205551489900678) (lf 1008905279020490804) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516147) (lf 7527082315773431414812) (lf 516147) (lf 516147)) (node (lf 122060556353738) (lf 8265105214304626065460) (lf 122060556353738) (lf 122060556353738)) (node (lf 3375385) (lf 7231952430489609371686) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 8855121781696298680336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907571875973) (lf 9371846796239801221150) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 76974940848136) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293082253) (lf 900803493190197272) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781442908838841073806) (lf 86871619387416) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062970472097464460) (lf 123158993305676) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192058031) (lf 118756651761676) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801187861) (lf 13087637548) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 8265042148516679974936) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 7379517380278345973806) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577896665) (lf 8707745990788493377558) (lf 16577896665) (lf 16577896665))) (node (node (lf 10330573028832560988168) (lf 1008906378532118582) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4094074925) (lf 8265042150715703230492) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 7896125297933001785398) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 9076680890955053170744) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3244399) (lf 13355786375) (lf 13355786375)) (node (lf 26941055131661) (lf 116557896908816) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486466154191170060422) (lf 100067101294636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 96766150443016) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603750407) (lf 711654507528044572) (lf 25840603750407) (lf 25840603750407)) (node (lf 132503030849709) (lf 105563317338136) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 8264925065921484406828) (lf 14430150867) (lf 14430150867)) (node (lf 7584194665) (lf 6789149494732342476814) (lf 7584194665) (lf 7584194665))) (node (node (lf 7822122132367603810436) (lf 15033983072) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107859607) (lf 9372026936926361485336) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509781) (lf 9371846805035894243374) (lf 123709622509781) (lf 123709622509781)) (node (lf 892989) (lf 118758396592166) (lf 892989) (lf 892989))) (node (node (lf 972878684850651272) (lf 1008911876090257472) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592287) (lf 9372026939125384740892) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 8855337980866691924032) (lf 14967038111) (lf 14967038111)) (node (lf 3424565) (lf 9002983993249698086980) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110511187370117) (lf 3473789) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125925) (lf 7527082309176361648144) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 139649654702126) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 8707745983091911983112) (lf 15906726059) (lf 15906726059))) (node (node (lf 6420178585566483398790) (lf 954870333855924252) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7717969971) (lf 8855211858086892765208) (lf 7717969971) (lf 7717969971)) (node (lf 134704738771155) (lf 7379562415175108132908) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880243) (lf 1212436) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985504407) (lf 864786796906020910) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953542169) (lf 123155772080156) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272217) (lf 9371765743541136310324) (lf 15101272217) (lf 15101272217)) (node (lf 925761) (lf 134153572876356) (lf 925761) (lf 925761))) (node (node (lf 1288081174635470870) (lf 1144024269602144328) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 17114325167) (lf 7895981169550786134046) (lf 17114325167) (lf 17114325167)) (node (lf 942187) (lf 9372026958916594040896) (lf 942187) (lf 942187)) (lf 3440961)))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 1080987068958376032) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 8855256897381701435422) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 9372026965513663807564) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217707533) (lf 702645109250031640) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049777679) (lf 5829873772398985314328) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052438445024641036) (lf 116561118134336) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1080994218401956012) (lf 129751768203276) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 96766755176584) (lf 918821190502998046) (lf 96766755176584) (lf 96766755176584)) (node (lf 93089501971846011145191444) (lf 8264961083723387158552) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511405016791359471638) (lf 8265105209906579554348) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577880247) (lf 1228822) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301653) (lf 1144013269854871604) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564861) (lf 7084369465202851627036) (lf 1564861) (lf 1564861)) (node (lf 794717) (lf 9371954894725486215220) (lf 794717) (lf 794717)) (node (lf 3391773) (lf 8707836071577133973542) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 6641530507245635469328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7822338331541218279556) (lf 9371864810638310735902) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 5534689829625983565832) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093893) (lf 963859940656201752) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416622125) (lf 7084261376612771282968) (lf 35737416622125) (lf 35737416622125)) (node (lf 13624729743) (lf 123159530176596) (lf 13624729743) (lf 13624729743)) (node (lf 17114718443) (lf 82472901722126) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516339626131) (lf 12886237248) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638441930775) (lf 7896125281440327368728) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798001593970114710) (lf 9371765740242601426990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577667257) (lf 129752439291926) (lf 16577667257) (lf 16577667257))) (node (node (lf 119307280507029) (lf 900825483422752832) (lf 119307280507029) (lf 119307280507029)) (node (lf 499757) (lf 8265060165114212745244) (lf 499757) (lf 499757)) (node (lf 6510338135) (lf 7896161326730020814902) (lf 6510338135) (lf 6510338135)) (node (lf 3326245) (lf 127555697705016) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3178869) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416781) (lf 139647641436176) (lf 59926672416781) (lf 59926672416781)) (node (lf 40136939708425) (lf 116559775957036) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621357445551784008) (lf 118756383326216) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 87420906365063) (lf 810737553593761820) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751766673) (lf 117657945423896) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 7379508371979579588652) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107185) (lf 118756785979406) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822230220957885309060) (lf 17046683715) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968418967) (lf 7895918118056491204636) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101272279) (lf 7896161322331974303790) (lf 15101272279) (lf 15101272279)) (node (lf 14093884494345342271550) (lf 127555160834096) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1279072875734867988) (lf 1080971125838446656) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 8523341879) (lf 100066161770526) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 8265060184905422045248) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 134153707094086) (lf 3408183) (lf 3408183)))) (node (node (node (lf 900799099506311300) (lf 3383707) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577741) (lf 7084369458605781860368) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044953874296258756) (lf 112162266251316) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941613) (lf 127552476479496) (lf 1941613) (lf 1941613))) (node (node (lf 26939175854089) (lf 1008892084880957468) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308936883) (lf 7084333434206809341976) (lf 16308936883) (lf 16308936883)) (node (lf 119311307415701) (lf 8265006130714777223212) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852679221) (lf 130851816718356) (lf 7852679221) (lf 7852679221))) (node (node (lf 118209782161559) (lf 1008913530592428078) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974297) (lf 7527046286976412385308) (lf 101717107974297) (lf 101717107974297)) (node (lf 761939) (lf 7896071253637961613364) (lf 761939) (lf 761939)) (node (lf 3293443) (lf 134153707094086) (lf 3293443) (lf 3293443))) (node (node (lf 122056462221454) (lf 1008918473160097859) (lf 122056462221454) (lf 122056462221454)) (node (lf 4362592313) (lf 7084333437505344225310) (lf 4362592313) (lf 4362592313)) (node (lf 1990885) (lf 7896161336625625464904) (lf 1990885) (lf 1990885)) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 1144046257687216240) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 7822284265248361283614) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 8855446078252865290324) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743115) (lf 783715955561054232) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943850287122137102) (lf 6715317487938654404632) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249124504285601103884) (lf 139650862661696) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 69826438324271) (lf 8707601870102859120652) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013723795) (lf 963877533244899358) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 7527136356769936703512) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748119) (lf 9371954890327439704108) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 130851950936086) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846103) (lf 900819985864613942) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564843) (lf 7379562406379015110684) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 7822284278442500816950) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 118759067680816) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 7181033515) (lf 6715326490739862650896) (lf 7181033515) (lf 7181033515)) (node (lf 1630279) (lf 9371900839435329765406) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 82472499068936) (lf 16577798375) (lf 16577798375))) (node (node (lf 7526974222789667537028) (lf 1008913529116033048) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446959) (lf 7895918115857467949080) (lf 62126769446959) (lf 62126769446959)) (node (lf 130856783528134) (lf 131955757547606) (lf 130856783528134) (lf 130856783528134)) (node (lf 140203773452463) (lf 8781325797102559870990) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525703317) (lf 13691805772) (lf 117108525703317) (lf 117108525703317)) (node (lf 30239992635415) (lf 8265096191712208519192) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603545) (lf 7896071250339426730030) (lf 48934106603545) (lf 48934106603545)) (node (lf 15638143161) (lf 8707836062781040951318) (lf 15638143161) (lf 15638143161))) (node (node (lf 119307280490633) (lf 918841539252813888) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559197) (lf 8265096193911231774748) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 9371909859828724056118) (lf 6376054815) (lf 6376054815)) (node (lf 3457325) (lf 9002983986652628320312) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13745036271623) (lf 3277175) (lf 13745036271623) (lf 13745036271623)) (node (lf 90673421184014633310388236) (lf 8264916043329066860560) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259970569) (lf 139649520484396) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145189) (lf 8707610875103090622472) (lf 16175145189) (lf 16175145189))) (node (node (lf 11745239183) (lf 864780749122306076) (lf 11745239183) (lf 11745239183)) (node (lf 864788446912544912) (lf 6420241640352802766872) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 64327403610181) (lf 9371756731943835041836) (lf 64327403610181) (lf 64327403610181)) (node (lf 1085498367919587504) (lf 82473304375316) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 47830836387863) (lf 900827139401121836) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 94568469331996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384921) (lf 8265105211006091182126) (lf 14564384921) (lf 14564384921)) (node (lf 140203706269886) (lf 1507384) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 103364630315148) (lf 918844280247222339) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953575607) (lf 116558836432926) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095064) (lf 8265096213702441074752) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211577) (lf 129756868477016) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9597722763) (lf 734170311808974864) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 7379562399781945344016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044953874296258696) (lf 131953475846196) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7315693613) (lf 9002983960264349253640) (lf 7315693613) (lf 7315693613))) (node (node (lf 1225005488064806924) (lf 1144003926019784732) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 8929043885775664726162) (lf 7895990173451506008088) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 7896107278036934131756) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662549) (lf 101165002326036) (lf 16443662549) (lf 16443662549))) (node (node (lf 100615985488007) (lf 864790095440904244) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639129) (lf 9371720694350722990108) (lf 12416639129) (lf 12416639129)) (node (lf 680011) (lf 7822320306140008218676) (lf 680011) (lf 680011)) (node (lf 3514795) (lf 1949806) (lf 3514795) (lf 3514795))) (node (node (lf 303139) (lf 963886874261880899) (lf 303139) (lf 303139)) (node (lf 106115557171377) (lf 9371729702649489375262) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990887) (lf 9371909869724328706120) (lf 1990887) (lf 1990887)) (lf 3424585))))) (node (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 1144030866671910996) (lf 1400995) (lf 1400995)) (node (lf 106115624272048) (lf 8855247890182446678046) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925283) (lf 8855392030659290234956) (lf 1925283) (lf 1925283))) (node (node (lf 909820592747806859) (lf 878307490117713936) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1433647) (lf 8855337954478412857360) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 116560447045686) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 82472767504396) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 97316511015049) (lf 810737553727979550) (lf 97316511015049) (lf 97316511015049)) (node (lf 29140480991253) (lf 7379508360984463310872) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 7896125292435443646508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1103514964915290292) (lf 9076680871163843870740) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7895918115861830975622) (lf 963869282075697204) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864792845495992472) (lf 9371729701549977747484) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827027) (lf 9371864822732938641460) (lf 1827027) (lf 1827027)) (node (lf 3457297) (lf 8707745998485074772004) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 6346364587667236257808) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713432342661) (lf 7822320294045380313118) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 9372026971011221946454) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321394720901) (lf 864780748853870616) (lf 86321394720901) (lf 86321394720901)) (node (lf 131404458745999) (lf 8264843990133075312664) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970472097464516) (lf 139651399532616) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192090799) (lf 8707745985290935238668) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 29139004497941) (lf 1080971123556745246) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 9371810764144247308312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 8855247898978539700270) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310192311) (lf 8781442895090918227990) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10330428896601853558792) (lf 963870381587324982) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362575917) (lf 8855301932278463594524) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 7896107283534492270646) (lf 15101305037) (lf 15101305037)) (node (lf 3490079) (lf 107764488110136) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 98965710602256) (lf 15772016811) (lf 15772016811)) (node (lf 118210990497927) (lf 9371954882630858309662) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 8707538817509052563464) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 1143997876692082712) (lf 1171471) (lf 1171471)) (node (lf 62126769446929) (lf 95667712540696) (lf 62126769446929) (lf 62126769446929)) (node (lf 1071978770662473870) (lf 7084333445201925619756) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584211053) (lf 118756785979406) (lf 7584211053) (lf 7584211053))) (node (node (lf 117108525670533) (lf 15033172003) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104703966975552176150) (lf 9371909843336049639448) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287332377) (lf 7896107279136445759534) (lf 53332287332377) (lf 53332287332377)) (node (lf 135255501242552) (lf 129753378816036) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 972878684850667668) (lf 963875879145463872) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564735) (lf 9371909845535072895004) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 7822320312737077985344) (lf 15101321375) (lf 15101321375)) (node (lf 3506479) (lf 134153572876356) (lf 3506479) (lf 3506479)))) (node (node (node (lf 110510650499207) (lf 3391869) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318390292621) (lf 8855220860888101011472) (lf 97318390292621) (lf 97318390292621)) (node (lf 110514274869385) (lf 117659421818926) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742795) (lf 9002839845076273135624) (lf 7315742795) (lf 7315742795))) (node (node (lf 10671480967) (lf 918820090991370268) (lf 10671480967) (lf 10671480967)) (node (lf 1466419) (lf 7822194189957278826520) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 8264961094718503436332) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896691) (lf 96766955749396) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615582834835) (lf 1144008871808360492) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558581) (lf 112160655638556) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564368537) (lf 9372026949020989390894) (lf 14564368537) (lf 14564368537)) (node (lf 8523751489) (lf 1605700) (lf 8523751489) (lf 8523751489))) (node (node (lf 1302559) (lf 1008916280780783688) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 7084324430306089467934) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 9371909865326282195008) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 8781713156148537688168) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 10773348923200854310916) (lf 1144031961552699459) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 614467) (lf 7527091324072197799966) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 9371909871923351961676) (lf 1876069) (lf 1876069))) (node (node (lf 24740152582149) (lf 1143993478645571600) (lf 24740152582149) (lf 24740152582149)) (node (lf 61026184060943) (lf 8855446040869469945872) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710789) (lf 139650191573046) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307497500845) (lf 101164465455116) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 792713258540826760) (lf 864777994370547742) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64325255864357) (lf 9371756720948718764056) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151174) (lf 8265096202707324796972) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13798732086116386390070) (lf 91269531746326) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7896026205551422750854) (lf 1080962874132160564) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516139) (lf 7896017197248293535772) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 8855401024664405458996) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 118758396592166) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652258) (lf 9371630615761105649680) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125908377247941) (lf 7896125284738862252062) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 7969624018563054534664) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479126669) (lf 918817891968114712) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959783715651726) (lf 6346391613663047041048) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 131955086458956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 127552744914956) (lf 17114734831) (lf 17114734831))) (node (node (lf 86321931657363) (lf 11678277678) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 8855337958876459368472) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 7896026214343152943150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896633) (lf 108861718052886) (lf 16577896633) (lf 16577896633))) (node (node (lf 10330573028832560971784) (lf 1080963973643788342) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094074909) (lf 9371846795140289593372) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 8265060179407863906358) (lf 14832738461) (lf 14832738461)) (node (lf 3227941) (lf 108863999754296) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964965) (lf 117657408552976) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 105564659515436) (lf 1646665) (lf 1646665)) (node (lf 1621357445551800420) (lf 101164197019656) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 87420906365067) (lf 10940022812) (lf 87420906365067) (lf 87420906365067)) (node (lf 106114751783057) (lf 109961363914776) (lf 106114751783057) (lf 106114751783057)) (node (lf 16309199059) (lf 8855220876281263800364) (lf 16309199059) (lf 16309199059)) (node (lf 7584194609) (lf 96766553096206) (lf 7584194609) (lf 7584194609))) (node (node (lf 7822230220957885309074) (lf 16107462768) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802102669479) (lf 86871887822876) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384981) (lf 7896125293534955274286) (lf 14564384981) (lf 14564384981)) (node (lf 1711431637323710524) (lf 101166881374256) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1286173) (lf 1008913531800387648) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 94568603549726) (lf 8523358271) (lf 8523358271)) (node (lf 2089183) (lf 9371846814931498893376) (lf 2089183) (lf 2089183)) (node (lf 3506485) (lf 9003074065242245660740) (lf 3506485) (lf 3506485)))) (node (node (node (lf 110511187435657) (lf 3506557) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390243469) (lf 8264952072126085890064) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906181) (lf 100067638165556) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 108860778528776) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 963859940924637212) (lf 1187857) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 9371720692151699734552) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470319301) (lf 7527136367765052981292) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 118757188632596) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171548823) (lf 963877534318641198) (lf 118208171548823) (lf 118208171548823)) (node (lf 1405154423445291032) (lf 131951865233436) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14564270233) (lf 7379562419573154644020) (lf 14564270233) (lf 14564270233)) (node (lf 794689) (lf 1622086) (lf 794689) (lf 794689))) (node (node (lf 1288081174635470862) (lf 954875276826345539) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 17114325151) (lf 8264916051025648255006) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 7822338331533634011208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473729)))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 1144037461594194016) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663171) (lf 9371765731446508404766) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 8265105231896812109908) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217674757) (lf 734173610880778264) (lf 42334217674757) (lf 42334217674757)) (node (lf 91276186993368266130636814) (lf 85772107743256) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249124496039062568972) (lf 117660629778496) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1067481769849749676) (lf 130851279847436) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10134659219) (lf 954852741804097566) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 8855256894083166552088) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215052822) (lf 8855401020266358947884) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783975) (lf 118757322850326) (lf 17114783975) (lf 17114783975))) (node (node (lf 48929945346069) (lf 864791194952532022) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548467) (lf 7896026204447548293148) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 9372026952319524274228) (lf 6510321693) (lf 6510321693)) (node (lf 3440925) (lf 101166881374256) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 8855139796094808195088) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 7896161313535881281566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 81372987424776) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552835717) (lf 963853888912908312) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941189365777) (lf 7379409281792660979736) (lf 26941189365777) (lf 26941189365777)) (node (lf 16040681615) (lf 131955623329876) (lf 16040681615) (lf 16040681615)) (node (lf 140203773485231) (lf 6124994650483552600078) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670547) (lf 13423108168) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772698647) (lf 8265060162915189489688) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 7379562416274619760686) (lf 1777753) (lf 1777753)) (node (lf 16443580633) (lf 130851950936086) (lf 16443580633) (lf 16443580633))) (node (node (lf 101715094462601) (lf 900827140743299136) (lf 101715094462601) (lf 101715094462601)) (node (lf 499741) (lf 8855355975473992138780) (lf 499741) (lf 499741)) (node (lf 8523620447) (lf 8265096208204882935862) (lf 8523620447) (lf 8523620447)) (node (lf 3162407) (lf 129754720993336) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3277173) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 6420241635954756255760) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 117659287601196) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145191) (lf 129751499767816) (lf 16175145191) (lf 16175145191))) (node (node (lf 9731956871) (lf 810733699330375708) (lf 9731956871) (lf 9731956871)) (node (lf 132504104607917) (lf 123155503644696) (lf 132504104607917) (lf 132504104607917)) (node (lf 16309182611) (lf 7527082324569524437036) (lf 16309182611) (lf 16309182611)) (node (lf 132507192074417) (lf 82473304375316) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 17047249022) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 8264852999531353325596) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509721) (lf 8265096203806836424750) (lf 123709622509721) (lf 123709622509721)) (node (lf 140204243271902) (lf 129754184122416) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1279072875734867980) (lf 1144019869408149568) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 4228243487) (lf 105563719991326) (lf 4228243487) (lf 4228243487)) (node (lf 6510338137) (lf 8855355995265201438784) (lf 6510338137) (lf 6510338137)) (node (lf 3424567) (lf 135253218738246) (lf 3424567) (lf 3424567)))) (node (node (node (lf 900803497552822404) (lf 3441023) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304812884133) (lf 8264961079325340647440) (lf 130304812884133) (lf 130304812884133)) (node (lf 972888033719779464) (lf 116560312827956) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584194637) (lf 134149546344456) (lf 7584194637) (lf 7584194637))) (node (node (lf 26939175837705) (lf 1008913529384468508) (lf 26939175837705) (lf 26939175837705)) (node (lf 12282388627) (lf 7379481339386699038744) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771093) (lf 8855301941074556616748) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852564533) (lf 134150351650836) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615985488019) (lf 1144009971319988270) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 7895981168451274506268) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 8265006135112823734324) (lf 761931) (lf 761931)) (node (lf 3326211) (lf 1769560) (lf 3326211) (lf 3326211))) (node (node (lf 122058542669974) (lf 1080976073842098252) (lf 122058542669974) (lf 122058542669974)) (node (lf 4362543153) (lf 7895990176750040891422) (lf 4362543153) (lf 4362543153)) (node (lf 1876163) (lf 8855392028460266979400) (lf 1876163) (lf 1876163)) (lf 3293509)))) (node (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 1026919682161262724) (lf 1144046255204073539) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734143692805) (lf 7896071241543333707806) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443580645) (lf 9371954912317672259668) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787531) (lf 810737553325326360) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403519221903) (lf 7084252369413516525592) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 116561655005256) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291503) (lf 6789149493632830849036) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161207443) (lf 1008895937332641822) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 7822284261949826400280) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881991) (lf 9372026947921477763116) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781943) (lf 6494001593950499291158) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 918834384642531382) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466539) (lf 7527136358968959959068) (lf 1466539) (lf 1466539)) (node (lf 761933) (lf 7896071254737473241142) (lf 761933) (lf 761933)) (node (lf 3359007) (lf 8707908134668730171440) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3342691) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 8264852992934283558928) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 8265105202209998159902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 6789077433839769534472) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046280383705464964) (lf 1080953530968047640) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695688721) (lf 8264852997332330070040) (lf 62125695688721) (lf 62125695688721)) (node (lf 122059348295822) (lf 139652339056726) (lf 122059348295822) (lf 122059348295822)) (node (lf 16040911023) (lf 91268994875406) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190661) (lf 14228414548) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 8855392002071987912728) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 8265006131814288850990) (lf 53332287348809) (lf 53332287348809)) (node (lf 135256306680024) (lf 9076770944255903072278) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 119309428007061) (lf 954868685058244672) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685058221) (lf 8855392004271011168284) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 8855446061760190873654) (lf 8523603999) (lf 8523603999)) (node (lf 3506477) (lf 108864805060676) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13745036271621) (lf 3449251) (lf 13745036271621) (lf 13745036271621)) (node (lf 90673421238059478307651596) (lf 8855211853688846254096) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333745161) (lf 100067235512366) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241481) (lf 96766150443016) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938911371) (lf 864776894858919964) (lf 96217938911371) (lf 96217938911371)) (node (lf 1080961229026328720) (lf 6641602569237720039448) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726248130400632900) (lf 7084369473998944649260) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507124990128) (lf 8707538824106122330132) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 30238247673863) (lf 918841537910636588) (lf 30238247673863) (lf 30238247673863)) (node (lf 9076626847213796245654) (lf 98966515908636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622493385) (lf 8855401021365870575662) (lf 123709622493385) (lf 123709622493385)) (node (lf 1148553160883421374) (lf 118759604551736) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 120956816359564) (lf 918844288233209928) (lf 120956816359564) (lf 120956816359564)) (node (lf 12953575599) (lf 117658348077086) (lf 12953575599) (lf 12953575599)) (node (lf 123709958095064) (lf 8855392024062220468288) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359035) (lf 134154915053656) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11476770955) (lf 10939924496) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 8265006115321614434320) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044953874296242312) (lf 139650057355316) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7315497005) (lf 78074720927756) (lf 7315497005) (lf 7315497005))) (node (node (lf 1225005488064806920) (lf 1144000075715338268) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1482805) (lf 8264925054926368129048) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 8265042159511796252716) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662517) (lf 9002839851673342902292) (lf 16443662517) (lf 16443662517))) (node (node (lf 118208171532423) (lf 864790088998453300) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703129) (lf 7084333436405832597532) (lf 106115288703129) (lf 106115288703129)) (node (lf 1558297154291384394) (lf 9371846808334429126708) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3547567) (lf 1998964) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 1008922871206674499) (lf 319523) (lf 319523)) (node (lf 869299194305118384) (lf 7084360459103108497438) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 9371954905720602493000) (lf 1892547) (lf 1892547)) (lf 3457353))))))
set_option maxRecDepth 524288 in
private def p30707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd5c83151398b1614d289bc5c90a5d0d3e102834f0c9608ba89ac48309791a562d78694a2170814885480f90d2203a27dc79507f113c627d84f08843102c210513383fe089a11ac055040a0d5c11a513181c6008240ec57f103a217c413512f81021632885c64b221544b63348690a2371b04841510f8376446a293c527221d11a602b8468a25712e42c6485b882a015c294844c887300f421c843709f61316241858c898313042c484c4909b216c4265129837a446a882c6212209449e2e285e0a20b13d488247df90ea1f7c1c9512587c61012891c1bd224300bc0395041840a410288fc55d038d4476390835e8a1306c403b45058a0a160c284511b805e01da88cc7210a61445e2098438a22b16b40ef51138b16162429544a38b1614aa18ec4130072128a18cc31d06320e82888c483098543b63a986a088d318fc20a846921d9128e2528436893f128c24f858ca21f14942c6510d8e221832232c4650cc508ce1028232a2170d3c119506f836641ba882c413220944263c487a0a20f091c1d05105807a11bc21c5103838201e2880c3ef0ba607da87fc8470ca113ce00280150c5613cc21c427384e6099c1d050fd8b12129a852c27303b64352299c41508ce4292298c5310b0e14ca87dc55121f3133429750f78dce18ac306500b8826402a3c0c82d0f0143d60dc90f3809201da1b0c649009a11321afc35f07360d82878c18b0312002406d8072a1df18242fe90ed8a461132875c009000a0612874c005030d0cb638c871b03110ca619683970651439e2e484410a5543962d285c10bb9410602c9040a1c704f42d68502a1c3170c2f050df8b9e1abc3ab504d87da413286ec3ab076a334a7afc76f0eca330a0c6c00f017d06260c68011031113e638d84f89cb338dc72c83131c95086610180370431068e24184be832f065c7778f5f032a3c5a0cbc1971dd2067476b41978346065c7895013822e052a34cc5690bc51a5600b80a3202517ce34c85f30d29436e43687bd90a61ef286cc6330ca1435e11c829a89e313c42c650d580fa02ea869c0e1004143461f28358a19f045c0c350cd8be217cc361480b8f16125c3fa880aa067189c81950cb822e0542864c07d01d9431e2e4858ca18b01f405f5025a04a163285ec1372179430e10282358c9608d224ec3df093943062c085850979179620985a50b4e10ea2f1c5e50b02178a43bc34510ee1f5e42f87d6a17f104c315843b0b5a13f40f050bd8b5a0782827c3eb209d42ee1ef86c2a17301f405e50b7899e1bc285ac20704820082859c3df07fd42c606b811290af004c30647b18f62213c42b508b8372422a857c03d0299147610286470c19047e08f851d09b142b62e184be9083402442050ab90d6204642f8810a1531b0407684bea14f104c23890a5806610e2107c1fd041d428e2e185dca1431ba42c6509f847e020c076509d822e0532062c5d307de1d72060c0c1000e0312806c3e72019426e2d58423095142662e587270eb5425e1e9815b03d9425633086e28aef0f8c388875a893b08fc16482ae892f125c2bb849ca1270f8c3ae50918a26423e3bd87a2a11b311c3b08c44881310246f587611bd110263b687651c51101e5a4876d1645055624485cf0d6a1d741ce8672829f053c004815480f710241ca840680f301ec0028078a117012403c5089807a10d2843c7110eb6161c3785085859240ba3c8c85f0f21420e1f6875e84630814118507f840a41fa840c2050c9a08c283fc34d046541f61be874689f30fa43ac44ef89de13e42c6507b840a190411850798b5612b283bc7050e8941d6178835aa0e700f40a847dd8f5a1f72838c861108141be08b818a845b0814116506d8c4e1284219506b8b561632425c84110c2212a431c62f007e10da3d6c8630f5941a61b38ac88f6b04641d047798ef21ed281ec08700411e7e81e879ea0cf169c832c4830951415e82b879ea0c7192c1195061840a08d282fc11d0309417608b8184a0b703ac157505987863fb282bc875105d41560a381370041414e099814100413fb62d68feca0a316ac280504f8ba203ac0fc504d8b9e1b043ae504b840a193411a5049877a1012823c3bb0805411633a825aa0870e1456d484990b621223e8c5a709511dfe3bf87d0a0831934119481990ea206281fc78910611eee43487baa07b21d4432481f906e207a3bdc77b10391f6640f88370fb140ee2d79039877a078a3fbc7f7105a1eca81bc3bb20513fe62d78ff8a06b1f3442f8796a06719a43495031847e0aaa437cff510dd40be1dd83fea05b02d40f1502b840e08241d05029847e0a02813c3990555403e1e4900e8f2b1fac3c4c8690f291df63be8788a04b047c0fb5023882e10642c650218996144a80fc0b704260a0a80ec67904bd406e1789019847e0efc1d050178b46075280ac3c102760782809c1e303be0f040a84d2d87960f24696501185360e441a2500f85d20d12806c16d03ed402e3158438a01321843db483b81923b023f9c77f0fe51dce3b9883b0bdd1f1642987c48f8321d43e05007822e0082802c4cd0a05219e4348866a0071fa4800c8750f3d3ffe43c87a7906e1e9a439c87510e53ff61dc83fe9ff70efc13e4ff981723fde1e181e29feb1df43cd4ff38122075c7f8c0fd1fdf1e5443487849fdb04f40f04feb890a129a7f4c4890979) (ReplayFast.packedGroup 6 0x4966057903aa4af0f7c16884048f970c5c3ef87caa4ab08e415c825ea4a719fc2cf874ea4a3120c253524f8d6213e2926c38d062d492e40884e2a477122c91d482580062092924c68b0d0a1832923c56d0bc549162d292438ac2428a910c3c3015a0774097813923b616140328021216a48840838086a4831abc36f523d815248f291fc23f0596037436083ed055d48f604e8020a477034c043523985e20c9a91bc589095948d63139116a467050c28152318fae1e8a917c647045d48b635883ed0556014415752278786489a2eec5c50bb948ae2688120a4531e7440b52278b52476a912c38507fd488605681dd24420a02911c281243e09ea910c27b0272487e314821ea43b04ec19351f187760b248f8521b899a14b290cc4490c19485e16b9215870a01ea909c5c10aae177a908c143064d483e0918326a41b16a42b690a2a41716a487052098d1a02c41405207870201ea902c5c72019480e1ee837b0805480633a8280a3ff049c0ea51fd899a13fa8fdc57b093147e60a481e0a3ef204426f51f58b8215542ef51f3859e47c61ef8404a3df16a48ae51ed85d21f7a184c30904c147ae8dc8492a3d30eb42cc809923cf04b40ec51e58ac216942ef51e3a3be0762320c641045d47863c781a6a3bf201c3cc51dd806201da40fc81f10f1476e05681e28f1f1e243c74ffd87ba0dcc7fe51d98b5240e28ebc5a903c547561ee83790805474e04a80c9056e07bc8e8c0fd239f1e1c3d251b58362433a8a6c62300620872236c46d22990dbe8da830f06dd401e0279006a39b046417e48478b8a1d6a152c05105491e063c088470ca318d432851cb8fbe1ee412f51c9806e0872232c62108c9147e317851ea38f17340fc51c5806e043a8e1c81b0a1d470601c8434a37f18bc01f843aa37b09241d046718ce20922013c02700c5147e01f91168a37147c28d858ca1ff1e0487f514f807a453a8ddc4992373201c3f2512b896a44aa8dac30f236946de438874ea36b18640fe4485890a19ca3eec2f106b90dbe3ee836ea3672b643b08ada805300a418681fca36311cc01890f4a337204441147ad8056114c3d681fc9087466c4215181a30201d28d7c2f107ca0d728d6c3bf205143660b481208f5b1eb442190d8a18f13348635137899a44da8d5c5ab227946a62c385dc86e30dc40fe51a7809201c28d2c1b100e11fde024807486e31f741b844218c36083c3fb8420a34718bc10f51a1873a0a028cfc62f043946762e49110a3371eb40fe51998ba207da8cbc04700e1465609d83c10b5e0782258c7d5068912ae25585850961464e83284830b0212f2830c64720c10a961528868a3230f9c1ae518f87ba10023e4c7bd0f9146363f08830a317045c839518985e20c8a8c3c2470c1946162c3858b0985460e0908020a25b187489651818ade01c28bfc5fb0d2145f6338807f049145ee1f08404a2f316bc8ae51778b4a29328bac5a70bb545ce1f483a0a2e309d436a82dea2df0e640f1516d8c4e10ea8b5c3df080545a62e981f8a2cf169c25351658b9e458e38d8da787d21d6a606cc0d1852056c6d34c0d82c20574606516187ce07ea8afc5890bc145761de81e0a2b70f840f9515987ce07ca8abc2f302414556280903d8b1612a232ac7a90afd194e0fa85872079179e32a85e70ca5454e2e381f4a2a3189c89e514f89fa402a8a6c04d109d40f60f981f507360e742c481212079452e2e981faa293121c04351418ba207d287bc645089943c63a486e70e8d42962c3858b097d40b604d8020a03b171c0fc500f8b520f040f14ff38b52077a43dc5870a0521d685185c3228521a6323823090c3170c0d1485f8ba20fbc0fc485d87ce214e2e881f88c9b1934226484f8c7e113221cc413087120fe02790f0907b0ecc7f94837876a4072416c047228120ae08290a4902b104c87b42118b5e40b20fec1fd04211fd61b3900e8fb71fd43ed47a98fea1ea23cec7f50f391e2e3fa878a901320dc40a47e7906e20223bbc7e70eed000e4168002900f214c40347ff90a61ffa3c3c8530f0d1ff642f87fc8f9b217c3e647e190d21f823bac8690ee9200e43488028fc721d43f147d390ea1f4a414c84f10f5209e427885c85df218417745ef907e17ba412c83d0bdd15fe415857e9047209c2bf47e5905215fa3f1c8230afd1f86412857e87271f941c947c98fc60e4a3bac7e107250bbe3e482ee80071dd400147778eee000a872c54d21c943be02b90ee86c310541b0411f8832047a844c413211142161ef9084a0db104c836507f80aa41fa124c207049108be102822e843f080c10f421b8406086a10ec203043910d620984348877104c21d444d882a113217ec20905f9136620c84d8886f104c21b4433882610ca1abc05506ad446e2e7911a90b7192442d509987d24262825c0592095218e2098862a28f0e7c1ce835aa28b05940104285809206dc03b42278c6a07fc420822684ff09fc1cc8284a287161426146dd8d661b728a0c10700e117a62f4864ea0e3052c80dc01701751fe623584150a420d82319c5810b0a12fa21fc633087e41c486c431d8c4e0c723dbc3e520351e6e3cd8393106e1f9221fc1ff081a1edc3fc8227087e0cbc285818aa27f06f40179062a27b120c2564471806611c487a513b8cd23fa2841c5cb2105418e0258076908321043284357840a)) (q (ReplayFast.packedGroup 6 0x4f7e2cd88670e9d4f762d781e48e4b1e249bd47238e4a1c8a9edc2c118b126ae6618c7b274226ac9ecd04d27af1abc16e93c0a7ab162c25e53d385564f3415753cb83c24f2c0f15187a056461c1d053d1879a0f2460953cf85760b0466653bf87964efa9e6c05104654f2e01a80bea793078c0f0803521894f1e88690de935732641b283ab27621a1434593c305661b5416680c50b9e437c533875d078e0fa41fc87e920020e0c88688b9123e25c49c389aaa78b4ca4388910d10ae006407653c38d5e4f0633086e0a77f0f2469853bd85ea0e829ddc413082a11d29dcc0c903dd4ede0b181e8a76b4ddc1954a67882e299a9d9ccad262e2db29d8c66127254ebe9d38c6915ae322c5f083cb270e4eb680183f8a75700e421d53a9802e062a9d3c2bb18d14e96063815703e54e8e29e8f16a74332649cfc76d19814e7621184a68493020c124539b811244f29ccc5d307de1d7a9cbc14903c91af635e860ca72b0b1c66047238e4618329aac5ad26a94e4e35786daa6e719fc9b953918e36437a9c7c24309094de62b19378a2371c6c88d52a18aca4a829c6c5bd03dd4e2e1e681eea7131e2498b53878192056c0f453858d6e12129c1c7e907f147e61e091f8a703058c2de81eca6ff162c253537d828614129bdc5a325794de62118504845718349ba822b06b54dde1cf8282a6eb1c5438f860ca6e7025412f53718fce1efa9b7c25b0eea082c1738324a6db1a94355860ca3230bc48c8536b878207829b4c5c909854d9e1df82cd042a08fc13e52c5888214c2356c6a70d5a1832910c5af2589474e1eb91d28f5b4d24910461b8c361eb234ac0070d2945462419150a6cb0f8499d53338b6a4cca15ec2bb0579298e1d88a62a57f133495f41eb8b7a07aa90ec3c1243947fe1d791fea4130b64904442180561082177c20105dd4d8e1d992dea6c3170c888535f8b8645d2995c3b726554ca62e79328a6bb169c89e44658c7e11928dac0492369494e1da9252a3b70f0c8ed51f98b5a47e2415c03510554d6e1f0901ca6970ef47f6519f8ba24d2a326c03f233d016602c864ca6b30f8496552df8b424b7a9abc5a109f64b7a9aac1e103c601f482a53538b3604a41db81d4a6a31c5438f92dc9b4f17146d3534f874e0b041fc52c38b5e4b0a9a6c59d25794c5e2d09316a6970fac07581fa8a4b1924292844ca2a345442545349815a49f29a3c0af255d4d1638d835ca6871ac4062515983024562848d09103d9473e0f791cf01fd4d0626185850bb54cfe2de815d03d94cf606d810ca6770b542025339818e07ba99bc5d1266b036c0fc53338a724082998c5d307de1d6a919c70524654cbe0b683e706b14cb635780c4a657168c0eb53298d761c5c3ab53278d1a0a02992cb9d01263712991c7190e854c862e2931f8e321d5a98ec05121854c5698a84c289e300f42789234a63716bc0f153198d6a183298bc09303ad4c56864805309794c4e1f18c90a6230fb43588758a21b1c5c886530f87de174c062875b0d5244328a5c3ef22954c361c883c906920fe2985c3c9056a08e41fc839306930cc414b434786920e341a353098b56120c86341b18092045c0d8818aa60f013c0c75305889e198a981c02b0c36083a42bc01510ad00a630d8028a6030ddc1c1818884f300dc13c52ff82ea071a13cc62904f20872536c14d0655296652c809914d94bf635982aea5f716fc0f752f98c92113297bc09501262d7297acf5f19314bce52a8a490ed22942840c05921014bc61458a44a56b1c642954a67882a12f2531c12b2569295e390835c85870b0c15e8a5b05722a0215ec2b5057a297a161ca5714ce0b0c53152ef8132295a976c6030d2d4bae01e9012a5d3084c13d52e78c7618fc25e52e58bf61a5a971c67719b54b8637f832683d705740f552df8132075a96ec6830d12183296dc6270c4a13fa96cc5cd0e42060429752d78fae1fb2337c66f0b194b562d680850b194b4e2cb91fea5a305e40bf8020848b091415752cf87ce17340c081f6a59b0f9c0b681f282df17340b781f4a59717340b781f6a5930f9c0be81f2a58f165c95e483989064b0c253478b8f1620e2962c1e5229e12aa961c62b229e445c960c0b503c9098e2c585890a5d0976131838b04b94afe2a892a0a273172489c84c6a57b0ecc04881d6a57716dc2dc8c24a5733f0c73a84551fa14ade06b844b09814ad62cd86f90e9e42ac959c4cb0a7a138a958c5cf0eb54a961d382b525490ac638c85cb0eb50ab6158839d05594abe09e9114a4fb0f0493e52ad81ba1acc16982aea5571c6486f52a98e32446a953c05308994a9611c825ea5471ac494e52a1827a140294fc17303954a761f6875ca53716a480a5299815e077a94bc3e325094a56191870323914a4e325822ea5231be418b528f87c60ffa946c4d502414a2e1ef9289870a4972943c2b324293ffe2df83db0e1a3ffa942c3b906fe100a941c05104594a0682084c0a497492c435527f8112096293ec13b03b949ee314821ca4f30ecc8f486f90f3a21c492951cb8472472a93bc6ed239949d61dc84029fff058c3aa8fff03e149ce3ef87b904b549c61ef926f8702100a936c5cf2125086e314821aa4d71e9c3e35269877a480a933c3b923a9499616d807aa4c71d8c6165261a4a621bc0ec525f8b4e449a92ec3bd0805496e3df8ff503b1) (ReplayFast.packedGroup 6 0xfa41d0824306ee13e49ee86a9210e18329d7c765275d519e9179466a8e316fc84b434f869e48bc825822d250651be02a9138a8db02e4a07546ba14a14b29d7c79f07565194661932d275d51a60308ca2a8cf412c94184c0a7e31db49f8546595ae0dac64554638f621beaa30c2f3022e0c8aa2fcaa706d62e62a2ec2f3064940462e980c5266207dc0fc869b0e12055c0639010a8b71abc3af54598f7a1e92a2bc55d0e91416e359905aa8ab0e6c17980e703f1514e88493b8890b1a0c24254518e0a050c1945377877e4ddc191544f8cc211f2a26c16501cd512e346827ea61f0314351930e90a307f43bc8850a7ab4f542965449888211daa15d42b18d1511e27d9316a88b1c2486f54298d5e50a2a21c5cf22215106064930ca87f0fe49a783a916f150f61d493168f3f0e0c3cf539b8d1a16ac9cd543b88821302a1cc41d092d50de35986e0a86717443599432a86b082c194543381d64442a18c20927d150be166823f285d1e7e3cf8765280d50be1f686b126224f4c3259030a46f160491b542780a208c24bac9750645508e3b28d64a827157488cc35f210244629f1c24307414f761df82150e060c92986d0010f824f8c3ef43319a3a08e41d593dd17961e4c3c48ff528421f043f58393261a19fc1fc80c70192384c1988c4709060a642e8869b09854ee62df93b8a7db0e6c1ca8326a7bb34749bd8bca8f3f1e7c7af531d8cc24fb28a2c16b22894c361d587930f123fd43e087eb26151e7e3cf939ea2d319e411c825aa08b1db4a098d629ec702e49ee4a0b8eda358a3cfc6af0f3d20f61f780c722d11fde10a870306511e7e27c83ab277e1fdc9e780c5107a031c2e7911114163d8c6668d3117f235442cf867f21be1d7438c839b1aba48740b185bd0de607b43cf874e9ec70eac0648bef186208e49b987bd0eba21b41cd92530de64872505c0ef018225c46668b8301223a424b8c0c917de2d5c618867f284120f607787510d0a1fdc06293cf277e0eac41e813b12e234c46738c130472282c3d0938d255636e2505c3c10f761dd49b982e71b5e0c8c2d78975841649fc0f2477d81fa1df43df4971a1be03149df931d0e2e1c643888a0b12e225d46668bf91aba058c0f487a110ce173c3ae839b243a1bcc3819253221a354496e815494171c649e783ab0e1204ec1e085cf0eba0e6c90e83230de61c143818203041641147b1886514161e943d187a70f8a1dec9858cff1a2a343c0b185bd0a764082505c71914153d8e1d590010f824c349c68f630fbd41164918c39208a44342cd87bd02aa21b433a874ea63b03149df87e920021c6498e8bf9276e357298ec7190fd6219c3dd87e9200204ec1e080c5279e4efc1d585cf0eba0e6c90e83230de61c0c101820b208a282e0f7938d0ae6282c3a7910d0cea0552822c92317de443411c904502a920f63fb80ef107a34c46738b99284219d47a4c2dd0dbd20f63fb80c521be4f3c7a48ccd1706168c41e4f49a79e4efc1d58f490e324c743c994230f4a1e9c3e2930b18b1508ea179427271a4dec68a531d875640043e0930d0fbe08e45f7938d1a293d269e793bf07561fa43f590010f821e24a1781e9271a3d2419b82970e323d8e11c8d149e931f4c3848ec31ec64c74a118f49067a1f7aa17cbef26f62d5aa16cccd26f62e0a75fcebf19cd434e0b2922a81cf039c86947f78fee437aa08cc6901922f823fbc7110e2e1fdc09d894d077e252492485cf02aa1d74306839b28211fde07787510d0a1fdc6345003a0060fe23fbc0c50e320eac0778b6d2856173c2d187a10eba1e241cd81d502461fdaa15cbe1271a32eaa14c5cf0eb9509e5ab938d17851fde1df8323064e084c39681cd0fee071a871c551099a438aa12c2e70fbd508e1c8829306854f661eb81eea26303a4898501985e640621a5c55b0395039614b83910695037e07280dea583051496053d7a7ae4f64661538d81920f5c9c653d78d0a272c4e78cc30d5e198486f93290db61c44924468599864e7ca03868527ad5086048937b278b4a94765c7bd0f311a169cf8cc30d5e173c53386610db6437c342868b1292443275fd37b173108bea038cc318f626ac9cf851d28421abc9e082dd21be1c4435786610db64ca42e78a670d0a1a2c92493c5123e25c40648ec3045e3b2c3a3855903123ad419d8c8a845f1c5c196822f1d6a3afc19b8c8aa843330c996939ea83f16b4811541d877e1a2c10a8282a837174c806451d87d20bc4330908709f21c6c9f3874721321a8c354933106b60d742b788570a3a007c0c3434782ae0d1a801d00303d14e762d5939ca833108c25553fb966e36bc705836b27f54e8e0ae93a2a82f0f2c1e68bf8a82b4b440fb541381923112a08c21506454b162ac92c4a81f16bc89e540d8c8e502e02a8230a8131db45085407a09a330a0cec71b065a3d3c7a98f11033a2c54a02cb4302c62afaa01c39f07320c9206fc0df004150060988020a7ff07dc812818aa7fb2c546dc815d18254fee0b08f12a7f3166c3a753f785ea1bc29fac325064e00ec10e53f399ce0dac57553f19b7e0dac5a44a119422285430653ef8cf23422843c2f50dfe421a9f6c56f0e894fae2cf85a31769420e38c90828ce7122433953e985e600829f3c7030e814f961df901920560bd4306537fa6fe13fa9f1c297067a07a29f0c6610db5))) (q (q (ReplayFast.packedGroup 6 0x612479c3b30f261ee40e888f304b125c61d98325064e082c0918e9690a331a41dc8331068e214476082f1064a0c9c105812329c60edc4b890170f321ef48a594e5012208e412c4ec198d221441dc833111ee08e404883b3068e538c9bd87930f321ef412c8837041636fc19283d128493a6e2a7900492e34d9c846485198d20ee4198885107c21004159897105e20c94193820b024623dc1d9809104723a5ea7081d092e30ee4634885107c210041598331076e23dc048823926f61e4c3cc87bd04b2082c19282e70fbe50a4a7448f7868e3162479c123286921461dc834708060f8ca29448586620d1c2428d3f19ea0ed49bd8091056e08e43c987990f7a09641058329027e1eac192839504720adc9bd87931396273c428944d1841214680080c907ae4ee4a3c8dea8f570b9c17887df07a23682242d29709091dce2b786398cc21d22242c3b906620d1c8ea840307360c949fa85f50be2188c9f394570e510cc6a6a8331174a121430ac76d1791121619894d5068e2e949e78b83080e1bcc5bc823921b62ed4381942911ee23cc1ce8485278d101e5d2876517950cc6a6a86f3068e03bca7983310c2a0b84a6f94e31e9e18e4760877301223a3486a8035005a3b9c726819f080d1dce67a86a18eda346a31cc0c70192217c8228c208c2b5354a7983310c2a0d1c34e822f068e1a7417f86388d3f1a6c27c467da8ee2c8a332d0c9000a435231cc239056e02441d986c50ea24deca4187930f3250a43e087bd078e0a6c14b825f04b2199431c867d004a2144350422f8ea20d1c17f80ef19ea2bac9e7822f19fe0184a4180931a121a7c1f785d303ee174c35784832732216c25e469f95d633fc03080ef0b9e1abc2419111097a014c076800700e6393c27c93f28d3b031c064885f1842173c357911112e11856a7986f3068e50b42d1879710221c1495594bc866353541a394f729f2185419884088c2b330c04883b305fe4dec100c3d904720adc3c987990f123fd43e087df0f0e1ef43f5829b052e080407c825f04b21a7c34e80430c2a00940fe87ab201244cc176930b139a1dca198d4d5068e53dca7c80c929f6031c15b85d103f20f1c1f38e971bd60cc46e04e97818e5354a7994f9019253ec2e881f9072a0e6c8a087051d2e080c005909d06453a5e06380ef068e53dca7c80c929f617448a080911d2e1744a76841503453a5e38280c10b62408ca758e97052a1d4c74582351d3553ee6108765188d53e6a118d3ea9ef33d4a7ac7651a3953ce1a3879f1a7e33d41da937b056e08e404887990f7a20dc12f8de90cea272c4e780ef0e061bfc9b68f48a9e30f840fc54ef8b56129aa76c5d1222253ae38186ff26d9436e1da925321b64dcaa6ad4d507c249d2a6ac3b926ce53541a39452a9ab0ee41a3840307c65044a6a54e987a20f646e0500d8ba24032a3cc3d720021f040f7829b0b6651e2a73c3e328514236a7294dd29c64234a738bcb0ec22f22a73c23901224dec3c9879920021ef49dc88371c51539668e87611a35538e15f82b71a355386765825886931e843d287750f8a0d22a6fcb83199a358ca1685a3076e19e48dbc79d236d509e178949f284e0d72a6acd6517f20f6ca6a5453a9ba31645b68cc317c2514c9bd54dd87ae0f6462354db87a21e6aa6cc62b094d535e3548758890b1a8c24254d59aca2fe4a16910925f5534e19987dea9a31e643de825ca99f1e4c1ec9001277153360e681c30aba063aa65cc69056e3162222c4450a6153262e990228c97192c3a054c7899616f4848478f8f1e06ba35fc59d0d7d5316864800521714e569ca8c98a9870e741039087263153060b59140a97f16741d486bf82520752119c6bf04660aa29d3d3a7193152f657f8d5717063574a5dc12925654e7e1df8213273d52e6006801f029952de1f08402a96b0e6c20154a98142021a997c3b7262d0d1e1a3932f29520f8c64c54b382ba38f28c0d181038d52c61db9016a9530d1ca548c98a95f195c3a354a9870252a2993ccc328a64c9aa56c68d0dbd4fde26987130dfe4fdaa55d2490ce61832993cb6d076e4cac9d98089264d52a603d94a785ae51fa724c70d02c23922a52c4cb2121528e2ae8530a943114c737549f85e20d6271ac12902c238d2a4ec5d1293707dc02781f8a9330efc0a280b303b9525e0248184a13f427c8648280a92b0b9c3ba5493888252462e484bca91f00b403953d58b924f52997d32f068e0e0464c54278c96509aa46c047291201c2a45c04700ea522600380eca90f43ac8d3548589b21632a41d32b1fde03e298cc5cf26524c643ae547fa8fe33028f0c3b723c2405aa40c31b07414cbe99783bf080551fe3b08cc2a65f0d1c64c405182da0144997544d8ba207dca2681f880a30d74325823100a207caa3ec2f10e360d6aa3dc55d039551e634d875ca8ef01846e553af8092062a9cfc02d04f54d9e1f184029da300240c5404b809608ca751cea31cc203c47685061809641821a3c3f3068d452e38d9330a0b7055c8a54347868e4e7a14ec2cd047e0a72810c68b26cd0d1e3b29407275d0a761f5905a853314f481041fb853a0e4414b8299018e1d4c1a381fa853b0d041a181570ea607ec063829ca8eb056c1a254738d5e1b82a2dc15703ed4e5e2d693968e4f17241f4872728b54ebe9d787651292253417883bf1986) (ReplayFast.packedGroup 6 0xf4c64c934f0fd21fb4800879110a6056ca3886711356387c0d685491bfd4e5e0ce8347209a53da94ac38324413afe9b7922106ca0d1c94a8ce71b423afc9e88795269d4a56910936f07060d940ce834721aa41340ce834729ee53ec42983b507a64a540ad9471212e07a45e58deb0b66031c9ab86b32222384a9b7c38124414b0e3c9937aa5831db462252958f4240043c487e926f62a9c5d2836b269d4886910904d03394a063b28c20a443488497a527fa8ca3262910c19d22d70ee48b5521987be4a120c6c1c7038615bc016818d00e9472635991109c2319fc708519f8c46187c194513188821724a3550d5a7b63262867c16102b630fa848d281055942363c887a2a0a3108c8285045890212ba325c6570c9540264e787651435285e4e58765142d4016103820505553b068988ec09eb3122486342018646080410e4ecf8ade513a764c70d0ea908ae17887030dfe08aa0bec17d02ee008202ac0eb233e08cc02a82a89d830ab4122822900413a862d58e9a99ff00d401b8328846708cc157419d99fe03bc1a382dd19fe35247508751068e0674a6582ff01de19c472689ab00f119c607789ab28d22b5a041c0830ce13a8667f92f49a931e7c64c4cff87020672666ce5f1d9e03c47504b378b5e0f049604a0ba0021f040f4829702ae25c611083589247132c0ae9090923f1e8c342c791035518b626184c1091248620a4c7050b5a052212ec20123920c8a0cec34704ba1214491891f0f3e067407782e11e9e173c8b193f0833b248c996819c84030c8c3168326833b248c10083c101de25c4100825d1246247c5058347090a505c59b823901de1e7c8fc87510d0a33fca1490df25560fa41968571033a4fec36c8ccd21b533fe07786af1e9133363798748966f1e7c3a8834701de2fbc5758685019233fc03091cf0b7a437c38c8d14941703bc3cf91f90ea20d1c24283c1199a355c57f86851a9201845058d5112e316bc4b881e29417025433f841d101604024b8c5cf0d5e120c98a492399861d9448fc25d193123de2e8945491e70f040a28329006e077245cc69d277112169e784851a7d214e59187651695214680081ea907316f429e94a48293052474d425d80f603bc1a382df04020f049b3825c8d3b1e9c1c9425d90a208041e094b70d3a1a8447b825d0cea20e445c8347117a0b9c1788c690472537442987a1076a1dd245ec3250c524fd245cc20107822bfc5a583b5047253749dc87a10f764dba12ec25d10a308041e094b717c1097610083c1080631a410083c1296e537447b82390d3a1a841a394cb10a20e6c1ee832510a6082c3d083b50f76097412c8cad011240ea12ec0950cfe0972428c20107822bfc5a58abf076a08e4a6e93b90f421eec3ba937305ce2cdc19285af041649fc89e46a1a43a0e6c942469da9ce1a7433a834704021a8463486f3078252dc47b82b70472214445c891f12460ed486d8c310b5e22f4435886d10221ef412f808909064e5c0f290651872048c961859b256630fca759492917b1bcc3a7859b0e0a30e245cc201078252dc3798c690d3a19d447b83470d42214445c8089272e02540648239056e537431288bd05e20f7420086d511e61e943d187c50ef60a5c110835b293e1c2437381570e421c7c4b885af0d06079442b90ce92e3384c7028e0b0b7e0a62479c0c927724e340f48e131c4a055c241942726d122f6a6e88530f420ed4433874f0b3632d245cc0c904720adca6e83b504be1ee43de900110da07bc2b9874e90a353743798b4b157e0ed49dc87050f424f7c59e48258a92107426f857d09251a76a73820107821a7404494b711ee0254412940f1861209634e88f7012a31a411c88390402209404480c9078252dca6e88b905e20f7442887a50f8a0a5c14d82210d360d6c39586da90a34ee470985af10a122e606488530f4a1f1414d869b195a4f849104853a7724e1c6e04839868e532a412c3470d421bcc41285af10711a7603d82b3068e08043508c690de60f04a5b94e70d3a16bc65687ab18b11a76379834729ba20e462c823921b632b4429891f12461a72429c0c910a21e943c387c501f20a6ca34869b27c121469dc8a1714361a7241cc6f3068e22f445c869d104b2bac59b82b70f5708e486d46a1878204ec93e928507364a5234ec705078253ac36d866110711856017814c890b0aec15b8cf4880f030474a43319d96097a100c20129aa2e9430a94d504022e943cf834706624cb45c18ba516f20ed45ab939107962de411c82b71732517ca2087e9287d0cc6a6a8201080d08be110835a83f70f643e087d303f50806100848501de0fcc1a393cf066208bc1708f590d3a1d2ca10469d84020d1c350822f840212141e583f3068e4f3c1d48331045e024411c937b284223cc3ef87990eca1d2c17387bd1eb23a644b88259072a082c194882b1d92032434e8853188d08be100848507e61e7c1a387651a3a1a74117467d8cea46aa242c3f30f3e0d1c9e78ccd285a02443c9879920021e1c50587651aca2bfc1f980ef090a4f5c42f8d49018e018407c448595fe505c5fc933f0eca35749558d6484030cc41a382ff090a214469f8cf5076e024415b823926f623cc3d58971072a080406380c910a63082100c239056e1e643de88371bd21e1c077820101f24f5c33e4223844a088c4124e97809e)) (q (ReplayFast.packedGroup 6 0x1e8c3eb918ea64f08e41d68774a5230ef48bd518f85d20da4a3a4e1187621d3a68dc369062d0a5e390854f0e8508be3d087a50eea1f14173822f052d05c60b8867727dd05c67088d1a804705c48268022871f0d9c9d64171a31e4e848c79327193231a41e58b6d033a31ec1d793a700460e3c9cb87a120021e243f493b307f21a340b89290a72f4aaca154171929a25241b2836706da322c56b83e922c61c6c27c81710b02162435486a30dae0be430694d90e814c9e01193310e12174c1f7918f193231a41e58b6d033a31ec1d793a72296322ca2d87f4a5eb06e40fb47f586ce1fd2948c6af295907ee1d781fb279d4896884938c9d93006400980ec92e30fa42e78ec90d6a1d7a1c8c39105ce25c414b41598e3205628c7c38f23e2463a910c3bb24050d161b48344a31f463c5b685a3071e0eec011819d18f60f8c158840328560e143d0922115ad463e634918f19160f440ce8c7b1916008c5b685a3071e0eec1f185d303ee055c17493310e12100c1b28385068a2b5c3ea92218f1247fa8c7d14b0045450e1e891eca06b40d48ff502f87a20ba43cd4ec98b9e183439186bb0ebd251e01a814a8ef30ebc9e7903525211bbe37784d505f9008e011838f23e24bd23bbc58122851c2e00b80090179008e0118cc325ea0e3c1dd8be128220d1c3d08789033a31ec5b685a30ec247fc6608ad705ae0e148c793268bdf0afc07e43438b763b22011c02325e90c56220847c84770aeca23422582562ef2107c37b0801008e6618c6907c20e3c1dd82251916083c011834315ad008e0ce8c7b05d22db42d183d9075e251c4a5838f049603bc09391ff06d21e4c3cb87d30fbe1f3411b823b047a0c5c18a86f70dea082c3b0827d04f6330434680890ba2008a1a1c3e1244908961f0820f06f640bc1c7420fa94e0e3a0fdc12d2441057e2f886c282b3153c87c405f87c20eec202402380be0a241a0834302ae057c0ac870b03e617bc85c80230eed017e11e81fb05220894a4185ef00be1de410752df87920f3c6e047c982ae1f220d5c15d03554a060968e848f93159c0e3429f818a0a7c42f4303872e0d7212cc30d06061f2412c505b875a416a92ad2551d964b7a154c30704b108861e987d320020d040f48221018e0aa2342c6850f2d43561b38dc0a0e300d483842a387de174c42f80c5056207dca4d818b023a0e84041c2a30105416e3c987990fbe1ef4180c3910602096241bc72d039920ae2b18748871f06745b68c5918f6168c1d792bd0f121fac1c7836510562f8441b90d519320f341fc483790560e3c5b685a318b24af43c99001106e2b5c82d8c6928564a0484c9452a0b72f845b685a3257a1e4c800905b06f6322a82dd471280d20de1c2838e90570e3c1b28b6d0b46316495e87890fd6067463d83af1056435464c83f91ebe1db41e580c519821ac4634482b871e0dec8279280871f2db42d18c59257a1e243f587932002067463d83af071e2f8441590d519321d941e68cc307f20d9c8268c8b213250aa415c38f16da168c62c92bd0f264004077807b105631a4a15928105be1c9ca29482b85a2504c660438f833a31ec077838f21aa3264a108f4f0eca0d9c1b68cc31916506c56b438f96da168c62c92bd0f3a21c43cc87bd0f261f4c048819d18f60ebc03d82b310560b4466093fb0ec220dc33c8c8b19860e3c1c8874f272e0c3c82d482b98b201ec15983e108060e5c5b685a3257a1e643de8ff50122067463d83af01de31a494082df04720964415805115ad20ae03d83e10806067463d83af024e4cb466183d907260c042e88e8f1dd220ac0fc542185ba326417287652686330a9fdd3fb1981504e3b09406a7f71d848a58cc2a31f0eec8c753f386a60aa29f8c2f9216f1bf485b51e1824e47829f0c72102ea504a9efd0510b16426a505c3d7141505c638d84f906b60d74323817104614f6e0ba85c921f54b5e34691aaa0b74cc40628709053e416c1a247f5a5ae1fd2948c12d25211af638086fd0d794f5e35986dea5af4b5c1fc53d18e021d229e7c3af0b3a04b40ea538187a64e02993cbe1191631a41e8928108020e741f1932728fd4f1e3b28d94a72f0244a68937aa34700fc8d1536f8f2e1f3418a52fb805e00440a5523182c616f41a2923103d94a5616890b2a503067463d8c5918d2322c5b682e904720ed4a6d937aa44340d418b520f8012004403851b78e021832804c5a3076e46dc9954ed18032002c05e4037806e00d41914ebf825238da12dc3a704b51af635b86bc9b7326ac76880be9a930e9c12f4a57800a053250bc32700760c924d5c00f000a02fa491c5bf07b607b21a3c3db25f506760ce904f068d214e2b7847e8fdb080401883228ce31c149074347833a19c488d83470fda10221a3c67106ee0674338924f13561fb40ce867107ca0bc41a38cc314ae4a040ce82f107ca0f0488391f919860d1c1ed85bf07ca0bc44298a1720121d941158ddd064a4fd431193e70e921c2439085371246378a52bd28129ee214c3b285bf07b62e949bd879320024cfc0f68de302ae295a4d5cd490fdb067433883e507720dcc201479f8276097493e46718ce24dbc9d04671a6de48841b2819d068e19c46738c131b421e7c9e8934f162a1fa4800933f1b724aa43b28dc08ce30674826922126de3afc94a939729f647e41b282ff01de) (ReplayFast.packedGroup 6 0x546aa8ed03f0bb143f62d390fd0bb5546e8d484fea3fb16ac8fe505b87c2416aa8cc5a903c9545e1c28772aa2b52c4a89d10903d954468ff9109267d4846178837524211d661f68758a9830ebc0ea41f187b607c2a3ed4c109814fae1bb947c8d430dfc350451d86ee1472950c5ad25414ede1e993b6a70b0ef4a5b50d38266434a9b2c24727094c2e2ca93eaa5a70eec9b247c7875e4b4a21fc7c726150116022843ea6af0ecc9ab550f81b6044a251c5c909452b3e567854b0a8e327a567cad30a8a2b3aa86c325229e0c8aa85c3b303ad16de2db85b917c954261ca835caa0f15bc2ae844ca8a30e0ca285505801e001406150d982624362a81c5b70b7216d46215501945e425c53d54ff8b6e16e452054fd879a4cfa9ecc0c927b1520e2e4852c898f161c2634ea380ae113273fc00f000a02ea666cccd290638c407b8e7e9d072bbc2a58d0281e73a8c0798e3301ee3a0aa60d36908994eae25293aa86af0d5c295484ba9823b12327c84b0c9d53ee38194fa807f00fc21a54fb842a18c2a55c60d048652aa717c5f1089903ce07980f51c5d53e62c585850a0553de15b8cf8a9e7373c2a28de0a9db0e6c1ca8324846348bc9648230a9d704ec0e654e5802e002405f449189223a42a71c56508f942ce1dc90b2a9c30f6c6364fc188ba3f02a6fc51f04de12aaa6ec5930b223742862c51f095533fe67f90c4a1b3135486c54d18a3e5342a6dc863086642243158328a9b3187c3118324a76b521421a403f807e4ed2a6ac3d71a6952161e0814500720772a3bd4771ea10bce1799484a5db17d4976548585ea5212a68c5af094d08d611a852a90a3214441754cb81560082a61c3d718c1436617990d8a5cb17c4972432190c60c82a60cf5101ea394a190c501064213fa003c007000a03b2a5ec5cf27320fbc42d81f6a94f059c0e144a3894612f2a52c62708654eae31393aaa93f0e6c1ca832aa80300bca008076a91300bc1955405a80a2f5a020c13f0081520e07a80f31c5503c67628e9101e2394aa3fd05703d945ce1789172a76b0efc01c803d276951de74880f71ca551b6179813102414cee23a86270d2d312e625933aa8a70f049f4d02b27d20e8299dcc6128a6313a625cc4b26752f46346946c947728ec5eb82bb17a151d6057931aa8bf415c0f742498782180c12493bca8a70adc524540597a20ad45e744c78b16131a9fec2bb158d4cee99d8a4498970b0415d8c4aa753152c0308460a72f16d42875395801e4ea299dc2b514854cd62c186f0a60f4f3c95fd109270105be06d816e85230f5c14851b78dfa46da93bc483016241e2939c3e7266d49561e783cd188d45c606d885ea1270e543ad4fe1813219ec92a431382e231ea10dc3e31fc105c6a3f821b07c6514c189925920920b542f9817107c60a8c1589289031248c479a4313a8fe0f8c10d8fe128fe4134a298cc116da322c62c831318d1405e1eb933e9fc30eec99d421b8046294201dc2810076487a10cc64d043608642554f1986f601ea432c76115210c4e15c8239075e0f4417485a30cf21f7c939879310ca3844189901686a30d4494842a38ba20f8499a4291a0021f4c3ef81e905220d0214fca910ec22a3a134c2e9264d008e9d0802328fe0ef41f1926f28fe0f8c01183bd080a51fc1f1904d28a6008c1de85cf0eb6424c07782df1fc209a41c2947f0e120a7c1588733065a48c41518f190d9a3c6a134d17104d2077493b83a0a4631bb49fe50cf87a64e5a837c5ad257d3f8e2d681e29fc351fc01183bd26cd215e76488570c193a5e023948900e52d267f186c91fc10d561aa83a0942b516c9834837a8b63a5a376d0cf28090a8e5a48d931b7e311471182e906d248c214fd47f0046174c14f9291142a0fbc0fb885f26620a8c37683c1027649f41c1902b00fa451467f802d106d1fd66458c7b06ce3262376c02328fe4cc406283ef10be174c14f9291142a0a8c0fb816506aa1bb41d1914b02ae1c249ca8c990eda1fd2376d02b074251d404142a3a8fe0fbc8a580230ba60a7c9489395142a07dca4d9465023a045c37683c105460e840ee94c304d61c0c19546eda4fe0e1c7a7429fa0de51fc1f785d3004603bc376829f10be07dc1e1945f20562854a3ac0e728d702cca34c13903b9285650a876d139d1bb6a3f83ef0ba6008c376949b03ee517ca32c3ef22960ac40c5545f8786047408b827303b91bb6837947f01de0a7a1aac3550dd91fd66df8de91b260f243fa506fa8fe008c1de94b707020d4699883bd296e0fbc2e981f706a2526c42f80c50dda0e84041827303ba0ac48374e3b8df204b471d545b802e0044076485790ae006c0765457897611d21b1c209003a004c0c38362a8ab18ac383429f853e0b82376c11d0dd9514e8b2947e8ddb1bb417e544785d248c61e99230a3cf0ebc2ce91e6a8831894383541b8b5e04e4a0d543f8ba2516aa1ac705242150560b980470395416e2e6941484bb0dfc09d927d250a0e6c12e4259a0b609640ec4f6387863d8a110c15b044142360d3908d03d150b6948904f05bd50ae1f0919886870f541a153b987b24ee2112c1270449509e2e690f8841f0f74107542585d207eaa10c3a5062d506e05a81dea80f1c4ca0354138e26134c29554118e261c7492454078e3a4b729fdc28906814fbe07394c100414ece09592b2a72f)))) (q (q (q (ReplayFast.packedGroup 6 0x10542098fbf1fa63f428c6d18d0bb11e3e35f81290f1d10662ae8418a9a7201c41a4faba8ca3eaa8e6c3ed239952861f782b0a7e740049c053eb87ae25aa284c12b0a114eee2ec903f0f8d415e82b85d8a6ff0fa41bd871b06070c0c107537d87ae54429b3c1611c8d19b620a84170b9e19b29a2d00127b14c0e382856726f948a6996802289c74f3c91484e2a56b493ca175299883a3baa93ac6f91ded49be16d9206a41f18142fb8417082616bc05784af23b61a4a8fec15b1dad473635882ae9f130e6c7c451c78b5e02bc0f249e78772279a8d6c3ef259541ae2d792989f970bc41f4934484030ee41bf928500f60e6c16a820093cf0bc41b9832693bf0bc41b983dd06b1273e1f0926e92bb0e0493a48e591ca277c04c895c88a341ac4e785e3129a11441f189518ed650a44a8445188a2178c7e5860888a3178c22889e70ec61dac4f694e713d146961dc919f87024d9a835c5e30ede253281ec3e927d5273e81e89d50bc61dac4e7503d88a23f2c4db44dd8b52137281bc2c9206d25963b089ec92bf257c4fb867f12c9257e33b867912bd3f961f091c69fc70e741ff4a2185b6485250dc5a90bbd11467bb8a1b082a11447b74a1b88263d9a508c5cf0f61182630285ff0bee18245108a110ec2286a510c76b0ec6288220cc5cb08313f7e0ae8ed694cf170c5334fd98b8616327e9c45d29413f3e16691ac9cdb0ee47364fcb8cc24eea20cc41508324ad27d9c415082e17447d94fb78f2e20442704fb381b612fa7d4c3b9080919b635784bc89bb171481143718cd219b4157402b8c3200ac1b884dc96d304ac0938b689f2b31dc5af812915913e4e1de92569f23171c2ef40f59ea6395407a8ec69f170ef49aa415f8cd2057c3484f898e0a0c9a7c3c04923493dd63b18cb89edb3d7c73d4f39a41e054273dcc9d0ec63262013c45d004d13de27b87409ce31c742954e6d87024a5230bc3bd03b9137626e86170df50c6e18d91cc8a0f16ac81e850685230f341d282e907f20a443f44e5d873e4fca723c1290d0a1afa703c5a721c132961dd82d708091ec61f1875a8c1f171c1f081f68a13056c84b8369123d0cde241906a866b012401785088097207428c40298052391c3078ca50c421cac7b684510e963dd2014ce47034a0cd4014865f0e5618f442d846d0e421c640258e070f621d2c79c83371f25391e310861d1f8a183c652861d08a23f4c0d283350052187432f87330c7a216c23687210e32012c3d88fb71f220cdc79a47b199021d9c647460f8e623dda0d2c6210c3a1cac39881a51f961cc4399865f0c3a32940d28fb30c461cac7ef8f891cf63f9401284551fb2216c79e819906de0cbc19b90411f29069665283350052188430e86230cbe183c399872b0e6206921b8c7b103f906967f181a51cca39b43b0876d08a23274738871b10b632048208e47066e39720d2c45b1f523e1c7e781a50eda00947c583709fc719dc3b5876d19264d7c64c4fb1883a13827d5c3ef03ed329619a80290cbe1db464843358cba197c65283350e621cac311865d0c3a18840148fab1f623f2a7eec7651c4d3ec664d8fdd197a14ec29f8fb119813f7638c8fba9f633ec4a904fbd8b4e47d27dcc5a70bb93eae7d5841d0e6219740148c9b195e1dbc9af8cc09f57188c32e83351f563ec6a288cb69f5719740148e0719363eac7de8c8c9f570dac56c4e078e561ccc7d58fb88f2b1e54a5843358cba31f432f865d194a381c19a4f8b9f160c3c3a58f869f571ccc30e874b1f6d381e398872b0c4219740148c9b0ede546c66043358e561ccc32e86210052381c64d8cb70df23ef464683671f561cc439587330c3a0cd4228845b1f613ef638d8fbb8eca33127d8c7310e561ccc32e80291f62399c3b7846d0e324d7c2044fa99f163eaa703c7310e561ccc32e861d0c4200a47038cb69f171d2c7d44335866a3eea703c6f9193632bc20e8fcb1f5614ec1b38cbd0e42323252bc3bd1fc521262c5858509fd1ebe688867f1c0d1d36a5b807b07760b7a340c7631c4110061dc94ed0801199e59c8aed01322aa220fc5ab09fd0cd63a58fbc8053188430e865d0c46197c399872b0e623f749af8028849f004452b4171aa3e3292014c7330cba00a43b581710ec21daca9440298e621cac399865f0c46197430e86211fba33049bf8cb70e621cac30e86210cba1ccc32f86231fba32948fe8fcb083e12343848763198a0f8c38d8719191a32f401486f924ea31f2014c4cb0b6a165430e86230c1e3f947c58fbd0e9a00a43d78849233e138c40687e3066a199c1278680a33f048c186919f18f90cd640c9333066a534a014c4cb005207f498184e305d2093c40688190fbe0cd4999537f8b564dfa8fec5450a7e32dc8fe8cbc9fbb178ca918ca519823f7429f8cbd0e3254963b18cc49fbb3f747efc74b1fbd548ea9195250cee549c7f28f891f761d843b5830f2a53330c63d83e324e9549e3b0876b1946330c65a87191976150c56b945106255496a9286f92a4e3f3463a5527aa4e54a43b58ca2aa5310747e587610a8a14ec661871919755496a9195252a4f3294660841d0a8a3f2aa92c6771f9e1dac20e8ca2aa4732bc3b58cac9edb1d2c7b64fcd877253b42014fcb9f9a1d2c7e5552195b232dc2a185a509fe133465e551f95b201845294e7d9cf61d2c73e551b8b4a) (ReplayFast.packedGroup 6 0x14ba85ac5c30a5e160c2ed50a98c1e00d49ad50a181220cc49635023a566408c99f507d8882520a83ac383038d416e2e287b0a0ab140c97584fea0a7172c3ab491f923e07b2818c5a923e940b62aa85e2a04b16a42ee44e38b3a04b4271483982ba20e2811c8110f4509de35d86b500c509b6136827707413eee3b0876d1939222e7dd8c9a8f03008c445407d8b9e15da034c06d00d20082021c6910d2609d483240278c22010c3c08026806b01f401a800ca00f07e47f7c39503c53f869d08fd18ede1dac64d4da78e36369a7d9d0a109de1c1a7cac0f91fde075a7c5c5690cc21cfa7c2c71b20f93b061f79024884f109c05a84a89d67132c2da85109d57169c2f0487ba3ca158443d4e9d8b7251fc2ec4e358b9e122435a84c2801b00348034a67801a3e2a503c00d20b527ee00694aa93ef0034a1849ed801a4fa24f4c00d28a52796006940093c700348db417d801a05f24edc00d27dd2756006914493930034a0349c3801a50424b8c00d12e126f60068ec08457003411546bd801a1af2316c00d0c5926de006936c9353003498c49a5801a513247bc00d11ed039e00680e681bf003406f499b801a4f924c8c00d230d2626006930e8e470034391496b801a4d524afc00d2219255e006935092a3003492446ad801a1ab24a6c00d26e9210e00692d09083003482947ad801a4b72329c00d20a91946006923c8c6b00343d64613801a194a306c00d2169018e006860c8043003401040258c6a010c3098025108244cc4a6806306d2210c328494d8c2643fa420c6350c2621024a0c5cb263d24f627a81b5231524e608281e2925b003423880332305244648892e319ad244633f86791b09240699387ea91c3046c812839503c11536266854d09fd236e09481d289e312b4278906491a3112489c48c9876e026493048b9873e0e6419141a58c7a069433148ab801a027ca654887801a029c81647dd96d23e523c5c00921d11d76689854715dd1b5e0db87468c370364966460990222012302c5c3218217822ffc3e90eb910561ee841486e70dcc83a45f787be0b24818451387c2329226ec0ad04f510663c585d8882f0ecc35f441586e61f72209c3db267d08760308100803f19843a3400d803e003426e894c81db0f6c45c401f801a236a00dc0dd0559003653385ff129a482c006401587ce07da006c5ff129a381c00f85ff129a106420a80150826006c10e91f1194a0f8420b80ed001a040c2fb84790a2624e22fbc4190bfe253400f861b0bc5003600f8ca505ae0e7403d83bb0bee0034304421d8bfe253444385a5003e106430285f70d2e22ac36b895f0bee181434b821c9157007c2ff894d0bc6186c37148878bfe43844a6461b8dae1cf403d4419801a006c20c89bd11c2186c05e888701263a4230dc01f0d5e10647d9891113b6186c2ff894d0f2640041a380c7082d186e47085ff129a178ca58856d0ac222ac09489c2882f105420b90ac8833186c46885ff129a255c2f184130ac252e43b289fb1202281c4f68419119123462ff89508c371abc00f421d801a006c06185f7043a1054209893d11a22504496927901323acc7538e9d0c363aaa4afc93d0cfe24b24abc5ff248e25324a8c699129923b61bf92648cdb4eb4a7e460984f60e0410f45ff803e19b426ec76312ad10660949298803f007c30484190c0a17dc34985c52046169c4af8f7a803f182400f84dd11b5007e30488db003e25ac476841312a218142ff85f70d223dec36685690cc63de200fc96b0c1223b420c801f0b9e0f8c3ad83bb12df1cd4201401f803e1db4470401f8b9e007c00a800d12de1db48b1856d0ad215842aa899b031622aca5c8073136e270c4e480611c6925be3b6888692d725ac20cc94d083218224b5c60911da171430285f7082a003420b8413097e25ac7d994c90b4e42e44b789f692d7171420b8415097e104c4f2895112d627dc30285f7082625be34884919ece12447bd496b8206546c2b489e892a302c483346098bfe181436188ed082a105c30485c3097e03744b58015001a15b42b480731fa225424b5c5ff0bee4c142b4895092cb0ecc7f048ed8bc623b4304495d877a47ca4a8c96513d1249e1de83fe91db178c46dc94d083310641f789509187165c9dd4513882a104c7b38f6f08a63de220cc4190cda23b220cc66d124e413433691650832230c28983d327d5230e3b588c28a2716e42e787b10e120f8c158866d12d61e8c3eb877b12ba25bc2a0815d0a264ccc2ba88db0ed6264246dd511231e236ca0f89a492df26a48c7898892d7425c99f89a8923b056c0648eb488a354749e7441988321142472c163298d106620c866d13c615bc30285ff0bee1054006841300361a4448e88ed242a198c16a80c312be3a547b98f6b1f0a114c472491d8cda1b04476c76b0ede2752360c3e32511106633689e3241e45c42b388ed0a6e10643368415082e173c25e84bf0d82031c48e85b50bb220bc8008927270207bc1eb916312d5247648e896f0b720f5ca2f85d893c7278c4f248ed8b2e164447649e58b9e105400a8417003642a425e49278ed6249a4f1c56f2a3e173c1f792f51fa210644f285b50ace278ca64858f0a6e07dc0ab93310e124ccc3bd88330bb13f4620a84131fa24ae4229952188ae39a2a8fc7312661546e20a84131ede3d9c22a8e529fa3)) (q (ReplayFast.packedGroup 6 0x1762e2856d050e424c02e428780160074101856d1135076e14383f3113a076a44dc561029a226a02ec05d0016007410482030ac21cec536489da48e1714005801d0412080c8f285e3029a226c3ad839506561cec191489b8e6a1cb419445538996138a12ac5530bc5023e12a8e95011e3a241298e8c912f16e484b4893856a0fe243ec735266120ee1e095188eab0fbc815414ba40e052c1f18953032e1d8c4a4455f8b724f621fec79b23d10dbe2af90a2829740ac1de83b90016004c00e88cf126201ec0cb838506f625240a5889b12661d8c09389530562062c4a181611dad065e9059247248a226c00e800b029617e43058707127e24c45b492748177065c05d43598c0e17e410382031da21a4414141dba48e076c92288a712fa17e4005801d0c161c1c0a88755137d076e90581da84af16a492141dba48e17e4005801d0c16052c922870704ae0d6446a89830252076c1fe836e86b30d64095812711d10d66009801d1dee1be41ac8da707fa06144d091fd122d1d56095927489fb16a48514257a48e095c45843fd802600742e38faa86c727443b089d6817702ec45143598eca280a187c70d06890c3629e9366860f0ba43bc42898eca1db450e41db84ae0074005814b03b6235446e88cb079a166c37c90230eca1db447788fd255623e20edc20500260074144897d120e0ea4a5f83cd0f261e2480087eb060e25e40c2815b03b651c476c81e907f2264c145904d12d10c1e6d3836e85131be42fc860b09b61c1c009801d05120614770830702b647d44864307932e0db41c38efe851316749e7879710224acc3c990010016004c6d38287138a24344eb87610aaa1c8449189d11e1a066c7c580771c75095e44f8893114e1be48fa87651146369c46242279c723c2422a8f04841b15243c740ed883a26ca05dd02b017603b402e822712fa0fbc1b740bb80ba03b444f80bb003a004c106422780ba03b444f80bb003a081c009820907420f84106c185120e056c78940ed919e03b4093801d001601740a580bb1dd103b681580ed114e0f2444983af05d202ec00e800b00ba052c1028013041a23141f783ed030a225c44e82271162056445a816327020a443d0877505123c820acc5cb02b1089e102812d260e3be476d88b5067e1c64780420d81da1d9445340ed91260ebc17480bb003a004c81583c707c20f7c1f18185118a03b43b09265117d03b644b85bf113a081443e8ec901da4f6406487a71d9a3aec43c8293067e1d520edc1db06d20d9c45341db913e0dac4be40bb81760da444d40bb92620176005801d0412080c19283230e0a0532012c92b004a17e4103860b0412080c02e80bb1d123a3c0ed893507ba49241d088cf077224c42d1830f061a3a6480488c91d0a1c1c33a893b09fa12aa0edc02500ba02ec077820504120fcc16082271d1902ee02e80ef040a002c10480190176076c1069249044e24d2106cf4f058224d41ee892683b703bc00580190176017430085f9040e004c30582090406083449a82c104ae3d041ac8363060e0f944c889e903b624c41868ee686c7002c103801300320f9c0b689e911360db44984307925e03bc183435981de0814104835921a20f9c49783079d9220ec48142578016006405d820d126a0814104822785ba0f941ad871b050d08361ee925c83431714951405d86ee081401281a11d16080c74480ef0016004c1978931041a0dec1be893500e2226c1608e2b1d1a018402e82e5126e089c3308e928343095c077800b003202ec1bd8307072a076c1e08935125e24c416083fd041a0df4498893501de002c009820300e206847268e5905ca1cbc98882868343226c49a80ef040a0cbc030805d126e0d8c72581a11dca3b9c11382e50cc23bc2725cf531e9a0b9411386611f050d8e10285590e6a15a41b193311ebd0ff649880ef0016004c1018ee306fa01c444d8e4b025601840d0893f126e158c7a2436f8eca264a183c2570c0217e43058209125e0f944c842878eca254a12bc37b01de002c00c8025050e0adc12b80bb04720d94103820905ba24d41d383cb269e1fa480087df060e0e841f483e712a64ee4481430784063d040ed83c11dce0c1c49842579d1a0ff416e402581de002c0098089004a24ac04a8257247a0dbc49783bd056e0b747a7837d00e251da12bc92b22360254044923d1276254c81d87651269009649580251e8e095c7bd4f4784063d0a12ac08f1e8e09447ab408f84ae09547a04025811e0224102820324c2394c94c94771e963d0c36c8f791136018401252998c0e17e4349526181de002c009807086df022491e931b1275023e91e92610322023c101832f06de3d0a930c08924fa17e430592af0e0e3dfa924c3dd077a40aa1fec3dd07fa40aa91ec92b0122233a1a2c2e90689483e1b39446a3eb0d9ca1251f3812a024c5be51d7809e015c31951b7a36e3b767208f29033e3b728dbd1b71c72066477e51b7832a064c7314233801e08ca05ec2af200a037a007c00f000a02f28c5c5c90882068a8c3c6852961460e981886328a145162dc85970a964eea8a0c2f106ea0c9a46dc59b0fc115f62d0812911b610743cc8797100e204424a857d09c144e62e38eaaa267036c8a040d987d603640f948258b322092854c3bd0b52475c85481e0a21b174487fc1f9293625aa874c4d502f2) (ReplayFast.packedGroup 6 0x18b21abc00b136d0d4e00589a8869b002c4d240e78016039a06fc00b01bd0b960058988854b002c39142a1801625aa144c00b12bd0a1e00589568413002c4a8420780161ab20edc00b1299065e005884282a7002c420414b80161eb2076c00b0ca5038e00586508177002c31a40638016184a02ec00b00c50086005802080874e742c59050804b07740ef8395003b16040fb400b801600744a4876f029624d200ec00b054224d4071807a80330fc44f64013874a0e3a005c0250c0e17e400580130d260b5402e401380161b5401282db05b2006430385f90d2e1284252801321c2228a009c4830026007430585cf21be01cc25e912b0a4e0b94292400b803200942fc800b008603b416d81530176228c88b8073020a46aa0a9c02501da0b6c02180190bf2002c05d843681db010c103834d07720a2205dd3b11145010e00c85f9001617948704019804a002c00c8043032e0b6416d835301761754870920b0b4a030c0ed82a5137e2564143867f1d4e1a6407640bb804a065c16d82d9008618042fc800b0026007410488a30d5e173ca1490df265a4aac8b286db072a063c39587310e6619849fa844d2182130425e8107020a21240e581e302a602ea1a9c025032e0b6c02184ab1c0e041403988a2832f01741a683b9032e0a26189876b129d017614482070bc6482c02e434d910a232a103c6070c0217e430582072812272a021c025069a0b6416a86070c0217e430580430d220a2410385a728122312021c6070bf2010a1a6c6070bf21a5c01286070bf2381c34982db12921dbc49a434981324f149b142e5a1361362156c0af0b5e174406d9006855702bca0742a59372076c4f9428792b2237404c89b8848f174488842078ede1dac4e8420382b60dac80140738d5e510a012c20300e60b4443f86070c0217e4305820710ae0b5c168892f120624ac11c83b501920acc01289330fe21e4c9bd88cf077a091c815895307f64ee41a48ec2840f01cc1038203265a0a1a103c207129101ce039820310fe181c30085f90026007430582ab0ed24cb4486904d255645944b68857138a063c152899685571dbc039c07312910a9606481631d6901ce03982a1a416076a039d24710fe178c150890d114e002c009801d0d32155403989b3138a061c03094b285430a84047c5a9011d0a86923887f11ba229c0058013003a1a642f1807313661584030814d1d7e26fa101c203129d091e1de8884840f250c0cb4203848e080c0058207002600643b6876b05121e040cb83bf209a0a8494d875513d10a860cb83bf06b201747dc424785ca080e10183b90ed6065c3c0420390fe1d843b5802301c6100c1f1895281c70e040cb408f8b8e178203ac07505a2153c296808e80eb1acc10285c900ea038c266854f055a080c82083572435080e156854f0e420f9487c82af20fe0a941cc8202840b13342a785c9089239c2101c247216e26444f1865d0e89038e15582a10b92153c101872121f20d4c1a684cd0a5611241f280e901c601d4102807b102a1b741d04815a16e0e8432e89791d760f1236ec6dd0e8a41dc31286fd12f20f12155c54f04061c841f2852d0d664aa4155914706f63db2101c54f040614b62d290a284071acc2e48203011e0f7c8139256840b13342a785c90b5a3b2432990c722561404244852b1ce22052101c4cd0a9e410473893cc811f4aa47b64075a09e1acc266854f0b92080c00e8013040e002c10285f90c0e40144be82ad072a037498493c100ea3b340c290f90a5a12d429385ad1da209eca3b88810d2e023a766c5f90016004c03a843720de3b44a3b887e9d9316b43298e9a9d831d945484357a0820d5a19ac6e10cd21b8a08dc02f066a008408d852e8bcf15bc0e6444f889e179a75dc7050e853ace38a82f906b93a6626783369d2700a49e84e8b8b96133424f906e9d130b348144e5d83ea07cc2c08fee9cb30024002818a9c9700c48314e3b84fe36e68d184aa96d31db45f14a6d8d5213e250ec72127b5280e2b384f906fa1c6c35186a913c61d0a4bec3e512f908ae1bb822a80bb01740cb49fb8a723aca4e7c5d31d81109e2d784269193168446449438772273a152c39b1cb908c6152823085730ae44a149d78b72474a46ac2d911a90dbe2d2836e937b00bc7c349a18b9a43a21b9c3dd06e515362d2854c88e711cc89f499386ee3f2a0f8c5bf03e1260e343938e84b30f448084223876609620ffc1ff04450d261e883488fe30f44986443fa9364ffa1c8c7f1087d0e361c6839081cb0f44072497da00a26f2323d3951b7108ae1f2822a8c5b1724316403fa94a00fa118c647046125e64db89fa871309c4a6f405587d60152180c389060125a61da937292870ed48b4493f8ace48ca49dd1f9276924de1c1943492630f4c8c748f7841223da493c2f90de124762e491c8922f04f47b1490787c60ac247ec2b7113d23e63848a1091df5144326930291d30f34a6148d58162512a442c20704120f8c1d04755910a229c4b68013003a0fa43aa8997030a3b2448e890c89bb0f0c26e48cb929e1d844a9436387c642ea144c28906c523164e8876b1396065c2f1922700b915ae2b585e2871f0f341c79380917f1c2490748b586ce0ba4a1048b1875e4c5a451c9490ed324d43b48952913f157c06491d0913b0df49f0489b824e461a143c76312a5))) (q (q (ReplayFast.packedGroup 6 0x1964494905b0e12381ca738915124a19dc249894d10021be440c89090a2a4a5c0b088988cb3095c2ba822707c21fec32c8e0705464a144fc888f132a024c4b691df23cd1fee34c8957081a3dba2efc2270a76095c2ba84db0d32102c20685df0ff626c44ab8e0729ce0a8c4cf89af110643847df8677012641b48e08eb08ff7095c902914b0cb3089c46788c68bbf095c4948da71215095e2ba82270816104444485bb0bbe167441f880d0ff6196429d897904ae138426f81570e1a048c09686f30c1e242c4f389088cb316ec32c881b0aea089c34c89130c1e055c4bc88a30a7a267490288ac8ff722242dd82270bbe167432c87a1107e1e4c2ba869907b64cfc3fd88ad27024f3c4ce926713011fee2ef83db111216ec113859d0cb21e8499f883f101a1fec0e7857508161044206853b08c225e412b84e100b6055c0b18709024622841c281c28bbf381c2ef8889044e1a6446989dd11ce14ec2d488a491a7177c44485bb0aea102c207883f12be200424984950cea19fc04491d911f6234c1dd88af85ae468465245df911216ec2ba82270b1e16642e18e070bbe239c328891507b625242b688ae911315d4113902d111223c44c8890d0b3223aa486d02d0aea4764044840b0822103c3f28807092a23ae70389f0911323ac113859d081e10443f288070aea40b434c840b1c0e27c44af896b092a124c50688890112026433a82db144204540888961008e477413f48eba05a0edc113859d0aea16fc48d82a31286381c444898713e2024c09691e312d922962ba8227081610448ae812309c220fc40648a18aea089c44a88a5025a105445048858e12095a2bac90d0aea491c4544575921a40b44e3857511be089c34c89b50a76233a41fc411081e16ec3f14575844e40b448689c70d3226d429d840b082222142ba881b101e166c2704575a05a24344e3883f13b216ec1138699136a14ec208840d0aea1444487815702c2171c4be483f910a089c816890d138e1a644da853b08161044206883f121e44040ab859b09c2203440c85150e124cc2442c5a9044e2434091812b26d625fa41fc227205a243444089c6844f24344c49245044d1f6670389f884af10442068958844f491c459902d0d32278449a87d9140a095c47585a313fa369c4d1816111ba16f448c935b0c1e250c4ab8e07107e39644c2814f086a049c11342578fb20ef412b8a0520b60f8c4b790248fb324344c488850fb2171c32891e511d51f664cb888513221a64208840d134a244c48c88cd23f20ef49a5890924062264485854302c20f5418787d90a21269692383db132e22144c885c3129222cc4d28894929340b434c815d03da1e8c3bd85750a6e286c4a449a58ac2286a4cbc885205a23c412b89fc932340b42dd85bf11e2194448d4885a48e26448168699248a27f44f088b3126a16ec44289190c1e055c2d188dc910b16ec1ed8885267d26464868989a48a27024bec015133125e62dd88dc92e3166424a860909c125b6205840f0126168424a495f88161044207859f12bd25ae2058411081e024c453495f8cee47aa46ec411081a23724abc85f097652f24a7c0cf01da41aa4a4c8f10a86238a496c1632702423c288490d925a178c29b8e070ada158445789ef121a482c4734935926a15242a189fc926b22cc29d88b6926742248e095188bb7171435790df2682176c8608649254d24b649685e290eb1acc43a492d8a6e1d942aa892d141e24cc4948949126924ce49687651266023c47f49338ac21d94499892d8ada482c2aa85370ac2167c49689fd116e2434478492d8ac217148b1894f241614dc4ab932d1259256632c91c2925b2334496889892af0f342de89491116058c452494fa41614dc3b6856d0ac2253c47d4953886a10cc0028e2e92a3466c270494f91822434500494d8816104420785990a76124c30484de929316f42ba908f29f924d62b688c69267281429b856d121a231a497c3a906da13ec8ff492d921a2462495c03503c124362058411120716740948fb7297d238633a86da91bb196440d8510919f168c20584110252232e7db9352918b1e2499748ab891611d423e8033032d229e8dc8494910316f4208840f0a7a236c44048a388221034386851891171044207857f0f5207b2443d113292522163d1877b0ae9220640d857490ff1c64873485780de04320e4c06f0391212624381528fc347dc4114575882210340ae851089d3173490d44e589ca15d427440bf84d602fa32cc40f08221f82267c4230aca16ac09e92a10086455426884cf0296028c034865908fd210e330847e9083014c42748158c5a45bc04347ad87560f341b587f127051e062d491268efb174424185af01ce23842c64769812a08e415b877d12d11d563b0876b1bfd1d162b68f908e47170c89a46dd8dba1c8c550812d16511c8e093812b17551b765c58b07025235f235ecfbb111519aea3181fc82371894335805c8017002c08d46ad80164432349c00b140500d6005803480d3002c0344277801609da329c00b21fd194600590a88c6b002c496462d8016221a309c00b11550036005800c8c17002c53346078016281a300c00b12f117e600589e48bcb002c4f1417d801605f22c5c00b13b514b600589d48a4f002c4e445258016270a250c00b12e108ae005822a871f002c35e43598016) (ReplayFast.packedGroup 6 0x284c3b28a190d5e089c27c932d135a24842de88a2827b04f432982270816103c30b808901b227d424a8227269627fc2058411100a204426f86f30df21a844c6413d8ca6102c208840f024604f43ec81b301121f842da87fd114e27ba3fec8010fc3089c4ff87fd13e91f6609d813d044e1f8444689cd0eca28643ec89210b7a220a3f0c13d027622b20d9c13d0246089c3f081b313ea27bc400c5b510291f86113888d0d8222520d9c3bd027604f40918653044e102c20880d913fe263427086f9102221ac01192531c22258c33a88ae81b3194c208840f0b6a4632012c50f06f200949a590591fda4abc1cb8395014e026c06c81b30ca7089c2ca865283670224113840b0822103c0d989f51242258c2de867f0fc6200424d41b38112104420785b50ede1f8c40088a081b3434c45d852d03e500961bc850f0fc200942c785730b2a40544414025804a04bc09c812308161044207881b09c2203440988171032201c3bf81b3011202b406c89151112241206cc0ad0136022411388bb0a5a456c46b88a101b227d20d9c13b025e04e40918227119e24844c688cd11321be44d681b3116a4e144e648cf825e04e420689fb02ae22643b78763121e1b0449448999176397240dc22713fe246445d885f11310096113802513fe246440d8617114b1dbc4e0481b814e026c46788d6804b089c01289f51242206c053809b01b2233c4e6481b844e102c208927d03ba26341e186f912c6137c855925281b3089c205840f0112029c04d80ad0a5a258c06c867f12e6126c9b892a4804b234c2da8411081a235c93e88d9103614440ab8025114923662058411101e137c37c876f12fd235e053809b114a14b489948d388161044206840f22ba185c2c08089014e026c05688cf120a245433f849b100220649cb87630e121ec449448cf8a5a15d23f0c3790a1e16f4113840b0822103c3f09015027649f49a4858f0112029c3f18801040222843b78963111227d2450c40b081e256c44489ba8fc316f44418595114223741de8163119e1f84901897a919f0ef48ea89a29107089c467450f86f2089c2d7850f268e496480a88ad1106233e4ff87e1131922ee06a88ba919b4b3428a88bb819e0082456c5b511431dbc450450f86f2143c2da840f082216548c644cf93a6133c4da48a58ede243a451c411081a24b2450c9c10fc225fa287c2270a1e223206fc3eb01be07ca441c5af044e16ec2de8a191242217c241941b139e039a287c2270a1e16ec2de8a190fb22482287c227004616bc28789cd0eca28643ec8921033a26343f089ff122e1a4c4b189ad103b0b0400947e188161044207859b0df21f82287c2270816104420683bd269640548ea81e113fe26344d6812307621be417484e5101a205c40c877f0a22143c19d8316902b102c208840f0b2225421bcc22706f222ec2ca8227117616d4208840d081e2054384881d272d205611388bb0ec61dac46390df1181162628a83e70b5a07cc0fc81770b1218b440a883e8a2b03549644379910605741bc88cd02c223641f3943e86f32204441837902ba058428a876f02ae243c4cc860b87ce466228ac15702ba102c206851507c207cc88081f70b02457444c860b00a63d9427a8f7091331d8c50248958ec6223a28ac7630ed61454494488391062202444c67f093522162e9846a910716d42ca88dc9103089c4a5483f81da44523ecc2272451194e2cf89f48c1303544a7446b877a0f843294379844e22041bc888311ea248423586090fb22232304c227110a27d42cd86090b0220fc4c68a630cfe1d944b192d3139920fe26d91bf081610441e09485217e20fc40684e102460cac0ee839b073e026ca4d89e88c13166c113840b0822103c8ed89630cfe298c4c683c126d6078c091808909c2182424d4885844e1f6444692590eca27323ecc59b044e102c208819d107e2634406812b09c111ae3ec850b09b6089c205840d1ed23d94728846b0ae11f661bc859b0b76102c208883f11ba20343ec48838ec60de23ecc19309c114ce0268e2f0a65196602690f68bbf174406d91608aeb0f8400e915c8a2b539c492435192860d421bcc88106f223fc44088cd044e23d43b5932d11f50de64aa8379044e24843b5876f124a539c487446185b641221bcc59b0816104420693310e120de43b5876f272e206c40784e102564cb44e98943131d0de6113932d14260de43b6835113990de6113819d22e2223212bc1572201089e2ba902d04ae0de41138a0f11e2177c82d83e30a29089e32c837904ae15d4113846111fe16a48ec915d0112048c3ec87fd88161044207897088c315d482d83e30bc6118428ac73524b911862ba865920b61c241bc82270d32102c208840d081e238c2cd8e0729ce239c47d86770926253440088050df220643fe881111ae145423084e1252e064c44a465986f2095c11386990a6e177c29d89eb204a238a2efc37904ae40b4507902511e10de61bc902d12890de612b85df0b7a1964441888906f2057446343798aea095c2ef8659110616f4444816313620f740ab82270b3a0de48ea8397110a0d72444c2270b3a2372441c5bd044e16742ba888520b519662ba82270d3214ec29e89eb115a4a5c6d38981260e26722efc6990bbe244c32c87fb8a6e178a2efc2270b3a095c2ba840b08221034207853b0bbe)) (q (ReplayFast.packedGroup 6 0x383c15f859f0cee03f245ac7611bf522ce62187611881228e7698e971cd103f606480fd0f061e14800880323f64f62421c4230ac6210a442c5a323fd208e4518823149e22140118de30eca4cb471246ad87861ab2457c36d18f122b6436932d110122a643692b51101122e24594a89147208c4518880914f1dbc6f248a39046228c44248a58576319a451d32d10d922869bd932f1a0d22566c787c71789223e1ec8268911b1a6c470488b85ae3ea2442ca4f104622146f1888b111a41346ae488d968606746c6836d075630fc1e680c905760fe43f4900103d248c49c880229117378c3b28e24910b208c44248898582315a440c76f110122163b78c9691071dbc60f48818ed63792436c7630ede379a411ccbb0fee206e3b58cbc902b0eec8cf48138ec620123fbc7630fed20363b18cbe900b1dac71348018ed631023ffc6f921b51ff634690948fef539c65f47e5a77251c469747e197da0adc5fb458b8b5215b42ee401da932405493e813b0b060284296801d073604842c547d98f421e8c3ba87d727f51a8633f834886a7173c1a94655a19e425a1a9c75b0e220d4a317c3830fed175e330884e8a1f437c35787112652082430084cf8cba1b6a24ac01f0cc21b8c87886e10c860822208c13720a110361cc820e86f30b241c090b284af0b5c10741df8c5a51a20e4c56503910096012837912a90096440876b004901f62e7807d06a63a4c3ad4025804a133c24a932d2556539c86f89c7121e1c240ef4025899e125444089d3120e28342da850f0e12077c49282570049077e44085b5082210340ef450f892a28444e944cfa2ca133a280c7410cba249c02e44e98bca1d0432e93f100b9133e24a899929ce26ba24ac76f1101111e2b3838326065144382862f0e861dcc14491830d46260c326442b8e3a1c4c02e442786ca0fe2207c7210829012e45d81f8804b00942d18411081a103c025440b8882120ca4842638b5e120c2e4918b084e163406980d709aa0082012c0251101089e1f085cd044e3f9206cc15b2119009601280d883bf058c9c0908f0a3102d613193688103028c05a8020804b00943b181df0102102c21585470a82281448389fc8857231c45989070a7222da205c08108161dbc454440b8a8e2292040c5950ede1dac2eb8081115227644e985412556271a040c3bd2406102c29b8411081e152c2a08081088e241c48d842b134d111e208840f125226c4215c655212d020644289eb0102283a205c8c729ce23020efc0250ec6077c21584cf0de6111c2ca840b081e41649a592af011213a44368807092913a63b7925312b5133e215848d0b2a1044207844720b24d2c95790e301121dbc4e388a10b6a46e2223ca050d8222920efc0250ec6136c2a2876f03be111c26789d913d6545c3b58a1e888f00943b184db0ede077c29b84470b2a133c4ec9359070a24a40e392ff0b72055c4d883d31115133e360850e888f1bcc2ca840b0822103c09184e7101a175c3f1442b88561dbc0ef8447235a133c2dc8907121d133e2e58595081610442078907138226ec2d7919512fe1f8c38c86f9101a139c091909303c1111e0ef853713f2276450285af283640ec2a2915d014627ac0978069070a4a7c01041df83be1b045078539140910ae9a592af0ede27644dd8e8b138e14fc3b584ce83bf271c29c89c0828f04ec86c927d0c5a05cc03281c4810317348fc84cd0b5a051c74d81e10a02077c380839508563ecc0fb8081032d051e2e684cd026e051c2bf92d5032e008422384e88aff173426685ad03ea401c8978196884b504c23a842506ad009601283798ec62202113c03503ed06ce1f18460804b009411381b306f215fc5048907139915fe2bf89c729ce1dac506457f920e143e3b592ab13a5126e38c90df00450de611383790ede28221bcc76d044e1dbc9558a128367009406c8a0f036627e41138a190936223c2ca840b0822103c2878089092a2014408876f13b20ef41bc8a0509c2137c09186f30df226541c094b5064d143e1138a190afe048c30b850e8aff089c50c849b111e16542058411081e1a842498805102213842bf8a048d43089c50c85950816104433a86770cfe287c4b383c31fee3a242d68977140a138440690010abe24a4287865385ae4a4224dc227143216542058411081e194c4ec82a3125216e43f28823100e204424d90390c2e16b409184e11409126e1138a190b2a102c2078089015a126c33f8966836700945078227143203640d9888f24b2143a0d9c1b3044e28642bfc3790a1f1dbc4ec4379877a4d2c4638379125217342354379844e28642ca8411081e16e42bf87a90ed6157c84b8a1f12ee26c41bd9294836728141bc86f9132a194c4ec82271432165428781b3143d1a5626a8179026a455a329c2270ede2862287c227143210442079259070239b4447938512ee24a42dc86550abd0de6502822714321654205841109be2034409881120021ffc435876f13b20ef492c888f0366287c7fc8967076a1d3c33a837905a225dc2af892926b21a54108860686f3496444782271432102c2069215212a231c9d489ea8367089c3b58a18827b1aa44a040d9844e23d43b787630ed604f446f4025804a036446f822711ea1d8c3b5813d91fe539c47d40d9804a089c3b788f4804b0de4287802501b204f411389cd0eda) (q (ReplayFast.packedGroup 6 0x1c1c3254139949e34f46f1834d183e157c3d287c50f421eec3c480c907ae04e4014838b19e60ed411c92c705361dd45d1869b05ce16bc43684f91b3e0ba46ba813b07060f044ba438b9bc60c6c287886c86370c6c38f80290e9a0e2c3f887611c451fc638f80290e9a204a257d1a3095d1d361c28a4f07c61b04011874d208e20043b585b91abe345c3dcd3d90f3f4424963474d8ed62f1238fc0290c930e143a64139805204e43248c968d6f16049e44649949e0e1432486b70f3e1c7c6ae8e0b178634544508ecb11b91c7ea73871f1a9e2ecc617855f221222823cfca4f07760b5c947879f1aba382c5e18c3f1c4a1eb6a67932e8f3f1c7c3b18e0e8e3f1d8c6218bc71ac2024c06488c68d6f0e149a583bd0d824a2490a839b05ae1e7c35b8d5d1c16363468a8e170df21eaa35bc7631886358470789d71a3119261c28a4f0a264e140608e910c9202540498b768c93341c0488bb2869b22b46f141398052293c3248e231bca357c70681391882227c0498bc50ec61b047134139949e388c6af834d1a2e04e45e28093118e031c42f87631c4d04e61f0813900510d363b4883d102504e609c834c8c93293c237c76b00450e2e4028e24827304e40598616863722046f1420388de1b6a029c7830f0a51e43c4838b262d00a64118a4f057200a40298b350eca497c5a340538756014c55e87650eda2d1c5a28da703422c4c57e82bb0192143c57488dd04721fc43dc40538eca1db45a3932d168900a64118e070052014c15c8a4f10461d948268e0f1a320b0433f8095149e491434c8e1b101637f2014c0530572208c1018029041b1d9465f4029847e293c1d583f30b8a06841f6876d108e4a742ee8da70c861c4435b8dfb1b760174030836b00521a3c18d8bc5041a38642b0838f085e1d24a7d838686370f0c05c8f6307420c6c141420380a60ae45278823209a1d947078203178e1a646fe83eb248a386a101c3c31c1e293c92286991266386c6fe8079083a01847344121824200820ffc2c71979014e0298e071045014e15c8a4f1046080c38f87ad11421e643de81ff0d5e437c87087772182014c3248699089907fe46c88c511ba1d9468c4025804a07fa001c02500051eb641182b904061c7c52788b30d32228c6a78d07185e0aec11c876501921eb47078da71b59228e46092451146332c6a38d55058219fc04a880b883a202c10e48a38b3e0aec3b288f511463464621867f012a03f2451cda7114523d615d83ab06d60fe43f487eb20021eec46e938717d9228e6088ce501921da238fc8a3149e143c38f48f1848205f238fc71f11b31d94707471f8e3e23163b28d608e3f50f43c487eb0f321e1c04985a307560f2c15d892f043a0fe43b28d911bfa0d941b585690cc218e43a390f11b7a1c0c38f86009147228c3b2850f1c1d228e4598765149e491428786991c3635846218bc71bfa107406483c31266018445148b38eca4cb40478bc684070ae452788231166080a460c3cd07962fda459c76d075638346af943d07960aec3c487650fd6389c1fc8da706d636ea101c8b30eda0eac6208d5f07ae03243b282bb1c4e369c1018c8c916f1db47ee48b3811e1db45e242b995aa230415c8c96902b1a349eb47fda036061a3f2c8410dc113ae27583368fc30b5c3fe463180c2473a15cc8231c0e0ae216fd35d246a419a15cc2b910462dac16f82d1149e101c06085c30d664f0437086df00f21974666869710823fa2203c2d107be08fc12b86b30dc20d4e32b93d285bf293c2d184071a9e0b7c61780c929ce383c1a387a10f1247fc9a994b11142360470181230776222c1c08f8885bf293c1f08353194a0b7a203ca4f265e024c3c987990f3a40043de887106a6539c31887e106f6095c20392530de6237431c8d47248a0fac6aa46398ad218e212bc3bb04ad1f863f28dbd1ac20f4c9c34631a65e1e7443887990f7a0edc2d18bf7248a30dc1f58c290ad218c45f687e111b118c633082d70dc6125433a83810e9e1be4601440799964ee468c43538b8e0f844a18ca523ca03040a788eb1d090ae615c8b6b06a6101c8268630880f32f4527904d265e1e6440387932002024c2d186770ec223d4621857b212e36f41bd90850be6101a1a9c823149e171c9ad860f128647948f8835301260b7e0488d068573293c5b5882305720b7c3188093116622dc3b088c51abd0b7e6558a4f265e1e6440387930fa64004049905b0e1217148b183e30b46205416f88f117ee31044b28bec85bf0b7c7d44815a0b61c242e29163149e20545ef88f191e215ec47a8d8f126236ea47ac677093123c69ec90971a5d0ae65278b6b1046171c9ad860f128647941a98093057218c21a9c14f06a617cc0608e951d0a049c48843538776480c72c90b906a518c670687611c1d0d4e0a787dd1d090ae641185c723ca183c9ad83e1149e416c8b183531cb200a434c85e3217210d439a872d08060eec2f988a10c621e6410587bd092238346a782b91a0d23169dc87610f42231470648eb824e04a46c448e78b361be470848e384720adc12f48df85ae4a3a46ec2b711b308e44b4457d8dfe1c0c1ab43eb812615242be40bd87d61a341df823f059a40847e793bd016e081c80c80bc91af056c469c1292a2917762d385690bb9233e3b08de6918f3fc499548c1a416208a45bce271ac2) (ReplayFast.packedGroup 6 0x57c027804582be11042ac90a50089057e2ea80791ca601840af404f888215642e4804f106e520c90d8914809f11042ac85c907760f8407081f708d6181c490817905fa185a013c00f0592241c1dd80270166028413392030c0e05c4864804f008e11dc2a7855d12c2228c7768e5303263c5223bc04f089617241dd948324361bbc48a83fb282905c600782c90776480c01380a10166181c48384770a6e15740b84477804e099c00780a10166181c23b82c91d8a122c9a588fb118a032445989311255122e0078027014202cc30382c9120e228c4a4804488ef003c16483bb2406241c1fd83850dde228c022853702e316544b440458b9205c42208965098239c402241718baa3ddc03c8e530a96057e3aa8170808b19bc3614027801e0b2448383bb0916480c0f1861728ce160c2c285ad008a4e144b081910aba187c38e80270882524c2ad8477237e057a013cf77291642240d28f4b1ca63d9c22d80271ef1011600782c90b920fec1c28961113e046407081f70c0e05e401e89130e7a148c7bc89331ede3d2c7b386110089244ea248acf1eed187e3a187470c3e258a245c00f0776078c30b80f1091616b43198119005e112c2ae8385122525a68d985b711ea17644179001212e157c62f496782ae103a4b2c583088241f487386330e4220da4b1c5c90e8e14ac87384490cc52586a2d800702a12546140862904f5252626689148ddf1bbc1d0448b8482122a498cf770a8a1dac6a5492b8ed6356243fc6ef0a5614bc225905e8ab7156c83e44518b2e151422845798c462ea42d189491bc253cc3c486f909c620c42bc85d88e030ba40938d1a801f003c36bc5d51ed9188e3b18d7a8c3b1d8c6ec445f88be1164734447b8a963a72171c4410ab2513a007d2ab001e1dbc3b58a80842b1dbc4a8400f801e1dbc4a894a125520854984859508f5003e3b7800f0a9e25449548719056225041cd8395073a42dc13b87010e7e187431182e304f9003e3b789510dae4fdc3b794dd209a528438c82b112820e6c13b893127ba4c4c1c192c51256003a36bc9610ede53744a8847b92821ad41588719209a42642e48931262611042ac92c5282621fc32d84d508f61b5ca4b49518ec62542498c76b1bbe308c49885450b72415a4b0c76f0ec652844a8c76b1bd924c66a0855f184512866ef8547164911f63b18dce885b36746cd841d1b31061623a803308f9003e38c93f70942156443f84d50e324b1422093f712a210b40c2800f009224c240ac2cd102924b637086df0cae0822139c3bf203d08562e493f70e32414c3ad839d07360efc99482770d0e085449682731ff518ae381865d0e911286178837727ba128201fc4330c5600fa4afc44127a9256e266852b00ae43e24acc2050c01255e1638be292ab0b1c15d8c6a92a311042ac871910be0fbc95492c513424b2c216494f899a153c96c494d8a9e509c20fc54f0e3a107a4a5c431016e12aa4a4cde11af64f3c5d449459b8e2e749e78d6e927f031c1a346d78aba1b5ca5144258ab217242208661084a102a49ac0b71c7524ce7b78f7908a6115c7b380331ca5039e0bf80e68c1b12cc28d40e781ce183223dc73f28aa11ea183c367060d183630680a5004110b641b939901ce1ad413b842d0cb611d2141c51f246a0a0a498c2e3199924ae38c83c30ab2439c2c18ff7122a24ac2ac85cb0882504c38c911326d21ad413b865b0e061cfa32fd0a50a6909ce13983ed05c511de4de847685fb504c32f82fd126105ee0c1817b00411a3e517854715191a1e347868700b91836306802092634f8c32d44afa43e12ba243c48701d914c63998530925b0e7410a941d05c609ea121d2b91fa654847df415f8d86057c121492181422482494d12b2905085e10b827e8cbf41cc017847a8cb7196c32f805c924f152c2a38df88e0f1a2c292852f09a6082438386570e7d2496269852e883f13342f2842b085e107a306c60d229124860598196810f1614043424384860a0a48dc4d30de12466220944e898f131ca41490582e6241218dc0a10635245e10486010cba53ea48ac3c30b0613547fb81e101660542489c8c5004124462ac8f76921f13342d5893e921b1d8c612490b889614c2484c6b1210524160b4802091ff1d8c56148fb920e23d63b188cf8ed63122462c169025e071a45bc2d7240d22a6a4c88a89167156c0108069253d22b63b58c22915304ec86c927d014200840b9855d20e922963b1876b1525228e3b1876b169922863b787631505227e008800502a104660178f38802f005c08c91bc91130d5c36d484980221132423c5930a8a10742ec94d3092d20f6a0c939d008639fc424441185121d62154c7bb074a0f2c11c82a9264d0c6e059802083ff1344208413986ee46ba014c139056600a490a813905660c6c41e81ff005215b42e186b321464f049a086e11082430218dc02902724a1c09c8a4f0636222464b431b99761dbc18d883c83ff04e452781ff192d20f609c8a4f114a325a409c3e12511202e1d781d6827304e49238028900b1db465e47f7916e233c6f241418282071a09cccbb0ede04e2325c3c328d50e2e040903a827300a409c838b0e9a192a3f8c6b327811d3616892148e3f0ef41c292948c97293c011904d10250e2e6f18139209a21b218dc8a91bc504e618d81390fee32ea1a6c5fd0be2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9c1c8430f82c20c3a2bcc5a510f514ae1d990a08a0b06443ee45018b2e176226fc63721d9128e355871d0892128a264c3cb079e0f345fe44bf8ab21104330944f085202d423a8185105a1c1c250c6270dc5124e093951482b3172432f40b58b9a11042ac8661097e22ac898402b8ede00ac3b1876b1a864aac6a0402b8ede00ac361859502b2085495d861d121a02d429b854b0a8e119423e8429899a1724220866121ce504c23a842908560d5c7f444658ec6378205ac3d71d3a03cc2ec815702b6228441788312002200c407886703de031c2e480b50a9e43e439087631b4902d60ab8763042a17246d28de10e424b146e7841d08ca02d424986230df204ac27244938e424fdc1bb83570cba1d0205ac72126d2461446880b50902122428084930e7a2382232c41d0de6494c41284df19f219d426482d90a5e1cdc37141598b2a00ac361869505620f1c4a087192132172c282815b1d3a14dc35793290d6a1284266815912b61794295905d08ca1cfa250c76b094114163b586af19190bb69b18cf885c32c7484b8d9a846b2d4c8ff8bfe8137044c7be90611e9500aea50802b05c22282015c76f294220dca50861d0b2a036c8ac809b0ec633e45938da504720f440158ba9010e188c2bf836905d21f2c6f0402b9b4a0f4467c867f076a08e49b180990f261e643c490090a0a1f7c3de880710620bfc17682610932125c2bd802b0bb1026e2ca94a1042a036c8ac82d9093a22643118763164e36946e7854b046a37842bc80ad013508d6266854f046a3e7476a828b1f1d226616c85cd27ee22644ac854f0cba03d244cc0db27ee22cc260943b08922262459d3f705b21aac1ab82090cba1b8a454d3f7113300fc48b43fd87b208e41fe45059b4a33e46bd83d104720ecc8f6446588ca1412435cadd26c62a6a3e5c3b102561be43e548378ec6350a41ac1291ae51e160cb81f68d871d8c3b58b2725562c9234ac76b2556308a2bfc5ad0b9a15fc053900681370ec4174836907a21be40958145062e08dc11c87cd19f221ac1e182d924021d3a043c5cd0d2a021c053809b1176065c0fa41458df20da4174812b0f95021e2e68695028a22640cb88bb010d0ff61d982e907f905161e0814503b90b8e2a5821d0b261e143c38803106a12642bd85d885c31dbc170800f25560b8c3b186c285c71dbc17088370ec64aac6a18dd9164e025417187850f762372171d2ab0202087402d82e31b9d20de955800f0ec633e2170c00f106e1d541704837801e0af417048338cee347a170c2e11ea11d563aa8d41058a331a3aac2bf056e33da361d4f71a851a4630f94ec810f07e41ce8087200d187e9fb870300b90af616382bd0582333a21cd48d2261009e1d890dc801f003c8f88026846b172482582352905009e007861f242e003c30f82d7240e009a116c76314a9009e3488755001e187c16b83bb087210141ce93090d86187c00782d7093a1d541dd820f045a153c483802710663b1c7a992f11e9920ce3b188328873127410285c90a9e13342d68f590bca13fc28184390c4203d2419ca2f0a962a223aac61f0eaa485c00747558c3e003c16b9207001e187c65283dd07c21d54013868fa9fe1a3c3b18a2f14822a34539850914f51a3e3b1868e85f30be402e4755920e003a383c033087508d682582348d03425c69a466f96de4cbc657405f8092013490d4027801e47c4007805f004e1cf4306c66f00f5009e007890700be187c16b85d50aba009c2a7855900f21b84371868d0b625294306824305f9057e58b8b3f284a2c3202fc00f0d0201ec30f8681093a017a07ac4cd0dc203d43228e7080bf003c30f83bb0d02017c32e86570e661ce4300891b0736101202fc6810c3e017c10280f58dc60cd429285e50e7d017e007838500f20eec340820f0702187c02f815f159e03d2377c5d50eaa1d8c70046c3a98a001c911461f8c3e003a348c00f077645ec340c00f0cdf0b5c30fc9070bed18463b586808bef1daca9245b78be245fa1b8c3df047e0eec81b895106e21a422adc76317c914c63b18c6c81d31ccc3714027801e009c16b849d240e03a224ec5c90ab2198422086e10dc6504c355820881d3009c00782d701d201ea116d04b250648bc116929328dd122e3b18bfc81e716e482b855e81d3009c00782d7242a241c074854f01e50de63b18d4c81e701e40b882fd0a96018473940e9801e009c16b92150b92095c32983bb01e608fc1ef86b30dde12742fb80e92216410429a905f074103ce007802705ae485412b80f3120e194c1b285950a6e0de40b844778ec6356a1bcc5b705fa1764030882f106640043c881ad035e0de42af815b18bd0de65ee812b17a50d3e3b18b1884eb1d8c58140f3801e009c12b834f05ae485403c8bd10ca6241c1dd815f04ea2b3c07991c105fa01847308e331cb639ac1458c65083a318a17ec763194d057e2e4815e84eb241c0b8426f8ec62cc20b8c76315b5057e41b8707213e1b8c2258530804f3fe40134045a46a4192013c027001e0e0403d800f004e0e049c2814906f2241c1dd88a92932480c20188a307360e740af93dd0ab210ec0228837258a41f42158583207209bc13a8fcd02e219ca022c00f004e0e041bc89071152228c9c2804482e31caca2b404f8a4618ca013cff9001e241c01392152522228c8f883bb041e) (ReplayFast.packedGroup 6 0x51616783df01ba1acc1228111022600b4061410185b64a4201dc763147100ae54a8ab324f22aea00fc02b120e007c01d87631aa500ee00f803b00bf1d8c3b58d668077007c13a802b0076003c3b18a6919a2025433f8101170e017c245929108320acc1718d4c80bf00ac3b1801f04ea00ec0808b87077a29a40078cd1012a164c2dc81451a6a0f4c02f41458b26083c159821d105a0de2080c01f001e334433f8a69012a164c015932f0f321e244038831083212646a6857b0a96176202fc15b08f610641bc403b803e09d42c9802b05b61d8c02f8b87077a4a44230820f09160e741e392071a6a00ec0ad87cb08f6353202fc2db0b2604043e58d4d0a96017c151848a82030b6c2c992d304ae122c69a85b907a6056c23d951506f2049c2ac8d290702125202fc5b90bb2230c4178d2920023ff4340401f8b2a00ac483805f001e1d8c015801f1676342c22883b5047209a461a85cd02022ee4967846b1b66250c70483d1028a361a080c76300be007c2288a8b001e342c15b8b3b00564af404887990f0e106408080611be509a6545842901e5007e02f800f0ec600ac2ea801f114a09a446785cd069a0e7a338c2390cfe14aa1cfc46f1a3d09a64eb876b1a3d007e02f800f0ec600ac00f826911fe2bbc51785cd069b1ad43b442698ec6017c00f8269069a0e7c3388095056e1d8c02f802b0cfe1da417180c71fca10646164671847200ac51c8a4114f64e141da85cd07a20e042358a73028a2a321cfc00f18b90d36015876300be007c134800f039e172c99587990f7a0d3446e83b30472290453d867f07c20f44184809b05663ea4539434d8ec6017c007802b14c20d3468983eb0832340a1a6c02b003e017c007876317e60f841348ceb039e172c995878910621e5c3e68799100e0d343398500869b15ec24c874b073e15fc66e4269a59e2f9200fc05f001e1d8c00f8aef13ae28ba00fc76300be003c01585b9069a16cc1eb801f0ce2425c0ad87a11d3a151c1348149151a275c3ae4269801e00ac134867388323a0a134c3d713ae09a4539467194f6275c675401f86f61c841ee800f07ae19c43398537003e1c1a339c3d70b7203cc74e85d914c2055c4188239076a52541ae46718a9e007c3aa815708f6329a2d9cb7d13ae28e21a6c1cf0b964cac3c9900127b21724a80880306990e4e1ab86de80bf1d8c015805f0726241c228c76b1c290e4e02f87630056539c658433188c20e74903803a80bf00ac483805f0bed0c269b180990661026e1da867f26c602643c9879920121f7c3de830880bf00ac483805f01360a8c47f409b80be00ac16d876301361f2c903890705b60e4c3bc845107a219c4967871d18122d6c93c88c3187a16cc4124451920e0b6c1c987790472114433886730e011de69488be48e03241c1518b5a8ce70ed49b187930fbe0ba41518c088ce30a8c60b4451920e0b6c1c983b50cfe0f74967872106f6083c230871d18120e5c5ad870106ba0264093879302ae40243ef8305230d0e4e1518bf281370b6c903809a81eb4d4ca5886711879026e12b92d305b6241c604809b0ce62d6a04dcc1705d20da43bc80f51879017e01582db120e1d8c2dc83d70136114457787cb076a21ec58c805f240e2c3a02fc90704720b6c1749327072620c47fa85d926c61c1c02f8aaa90f70b6c48383dd0e420dec1078461072e2aac1ae936302ae544a228c02b05b61d8c903890704ae16e40f382db161e127407a8b3116821144555867388c20e7401d409b87ae16e416d89070ce6092c04d909702b61e8423d87cb240e09a46bf409b87ae19cc43d824b0b720b6c48387cb1b56152c2ec882f2002026c0f7487b8b720b6c48383dd0e420dec1078461072e0d740ab81ed08f61e843c49363175e20b62ac801e8ce70f5c2dc82db120e19cc43d9207105921ee675815b08f61f2c681482d85b6241c43f839d007620b45b885b9212e1e843c483d702b611ec43d487f87ae16e416d890708c220b484b815b0f4211ec3c48b7110f71f1c24e8d7e905b35b45cd849d228a36aa339c2db120e0f7412b872106f6083c7fe8461072e33745be835d024e055ca8a44dd8772449221cc79b25790c0e1ee87210605105620a814e8833156400f84bf0871017e2e483bd0a9e295c85e862d01ae017c089403b877a02b426e803b0c2d08762a5841904390e7e102854f27ee0ee41c087051f5218ac9fa874906ae01741cf86d90ce50c0e1bd8302887311042ac944f290e10e21a6c3dd0e420dec901839707720d6c1ae834d2815200e2a783dd0e420dec4019202904b153c1ee872106f6083c401c74712b60e5c83d835a807f12749fb803f125a1aac48b40f58b92153c07a401f8e42007a214c54b0a8e37cc2148e088fbb18ac1ab401f86f6007a3e5c4410ab2198484a8335267503d607a865d12b24fdc38986fd10fe246a3aac72106f6446204dcf51051e026a38ecac30a9630b204dc0c71ea20a2c04d44c7a096131a383c927166215145a0470197e64d8c5ad46c3946e4d8c52f46b5818e53c234acbf126c62d6232fc65f012602545b9465fa5de28ca2e5d1f31472026453041df8012077a214c54f08510af63aa80ef057915fe1d78700863f0c7ca40430f87aa0c3a204c215081111be362846e8a67003c014446788ce14ca12cc3ef04b10a461b382908723)) (q (ReplayFast.packedGroup 6 0x46942d6951d0ed621fa2d6c5410b26057474e83d30d0116261f188010b1216b43b588028b5b1e4c80091650b591626400802905aa48847d485ad221216222d6c5b9212e1d722c4c76b1129147603385f688f7049c34243458772480a076c7631799019e076932d00cd03461db867f04720c22033c01f00ce034401480ed2722062428a8f14846b1cd486f40d1a9ce03b2033c01f01da019c06882350a8216d40d985d503d61454a1490df03a60f1c384843d0a2e20843d4933f17ad08d60d98c9681a3007c0768067036603449c881b30a2a15042da942921be0f1c38481d3087a145c41087a90fb64cfc5ff83451815074ea14839521be1abc2e784c11fd24304144865d12721b82068cc1f1aea16e49c88d9f288a1952033c0ed003e08d40c481d30a3a019c2a085151e2e50a435790df07360e5428787350e5a1cc4a768a1724f61b6a033c5931746307c6cf85b902b60f4c84b847b0f4237243c4936319e60b6406880671e2234f435790df21863c741468f0e8a3b0b6c26e41d3803e08d407694e703a514560b0815d1815074e28a904d0a8216d42c981d30bb114565d18c1f1aea367c150c5b9048908d69c880ec83d70bc41f4871b09f214741bb93110d461aa4274857106b9074e417883120021e2411a933f07ae2dfc8ff8d2081eb0584386829881db03d40e981eb0b5a1b5a053c5150b12033c150883f01da0e5c053862d02fa48aa2d6c01f07c20ef42308943240600a42d687630a8216d42c985d91062203c65c82c318fd16b61de83e10b5a295c9e4864703e510061eb902283d703d40e981eb0ec632720f5c01f101a540c3b181eb0a82164c41541eb877a0dec1ee929508c215042c985d9105e40040f58401012a156c47e8c6c8803290480b8a6883d72fcc5308cd1019207aa134c7351e2d074e07a81d30dae007c15180290b6a15043b185cb04d24cac5b842698b2654720e9c0f5003e074ca8185930d1e0d3443693630a8254720e9c01f0ec6074c2e58029018209a41dc920303121de4743426980521504a8182691d0e05745ad88c3181109a60c4878b06f6404c7478e85033e469c71541d3aa06164c16d840104d20ee473683811f523ff41cd83c70f9a2fcc5ad8bfd0cfe026411c90090de6074a3e6c59302ba214423d87a10f12219c3e69363175e494c84a86f311791f3668193c1212a15f445e426997ca164c3e688250f421e241348b70904b10a442847cd85b6083c1ee839902ba15042c985d91d3a20c41eb8789255a2092200c2db188634645e3809926561e4c800840d112e35846de83d704723ff404d8d9083a70ecc1dc8401064e082c09181d30f321ef413042c38df24eca07ac01f01ea0b0c36b431f877e0f9c1bb82f12472285c19293e327ba0c7c0ed87cc85874b4c32983e10052222c3b182c316e1101e0b0889a858715042da85930bb2230c41883b7271229ca157c7a710f20d0a07ac01f2a06164c2ea876301ea101c2a0887b083223141e383d71a8608fc16686b305860aba462c15d0a82164c74e487b8a82007ca81859304ae20ae2ec855b105e400484b8c8e880f379c411833185ae0cc207ac7632a06164c415854101ea101c1a6841902ba21ea07ad5030ec620ac2c980f5069a10646a1815d07ae4df423d95151af6373c094866108ca1c142b18f1526021d2207ac5410ec6540c2c980f50bb1226e1b4889a90f73a7446183d31af61edc6d240f584ae0eec417883120021e244288b5b10f6222c1c0839b01e9214684b94d5267d20aea8185931bce2f1c62182571b7a0f4c0ad847b2a2a37f409381290cc2364470d83810e0a20aa161c0c710a2176215ec2bd058522ee1e3942891734e0466f48b382c2057451e48ab91d62e3c0958bba84cb099445c40d185960fb480c823f077e473491680d101c64ba44f64899a9ce29c243fcb5923fe301a43dcb5b23fe3022412cd290f8e2e1a401cbc526c6345a3e6c8f123211f2e1b58c888d5b0f9c356477982c2057460b4769877a083a0d5c54103551d763b58dba8e3b1aac370406781ae019a228c2db1e310d763a3835d06b6195ca05401f8ede007c10e84510e391d561b58c848e3b4aa430e44518e3a0874483876308a1103616883df255a1034214471d803e08743b1890919611ad6a5084088ce714a4291873e89331d8c517421d803e413c10e406780ce044a10ec01f209a08740b842978ede2c9a10ec01f209a156c00f904d0baa19cc204821d0ce6126400f86b50ec61dbc04a85b9052e19fc2a388471222373a380c76f06991ad6007868f8ec61dbc67c46738ce617da340c76b19190e7e2ea8763073d19ce00f82d11f263c641ef8fa90b721d8c6478b71048a31fa24cc21d093222822bdc14f1d09126610e88a5003e0f7c10e82d11f523c6400f80750d1d12563b18a7289271d8c53d44898dc21b7c244865d0d2d10a635982d301ba424214bc90900ea378210ec21d052d10663b7890c852f007c14b92a904290d363b18ba8852f0a5c00f42ed85da2ea214bc2d301ba1acc0898111052e4adc171c02d00ed087600f83df059e412410e429781ba50ea13ac82f2002425c646421d803e0b3c1ef8907043a1d8c3b588cf1f52365c5e685b9024e1f1c3c99001212e370c1bd90851a3e49e44648e210de60a5a134d1ff26c63372122c15b07a6124a10ec01f23e2) (ReplayFast.packedGroup 6 0xc4437b8775068208f40124309a1aa3652120c24124750bae67a809917490b862eb86e0828b178489980db23ae1ddc87b8632812f369c17040958cba081a029c5cd0f0900ae0298ad7012e00ac16b85e303fa329403d873d0e6a1cec1cd86e121c24cd41ab402b812e2b5c0298ad105d60c247c9814501820b4404a802b1532289c1b883fd265d0e462e391e480570c241688f931cda0bac54b93630f2640048279245072224fc01542eb861239b47c981a11676491417543fd8f2640041a380c70723170c3598489098505161848f9302890c261fe830915ca2be4515920b01822a8ca7380910e4a2cec3d093b91572250c922814f16124a04599430987fa482c0608095072212dc1b8830915362ac433f85c7128640248f28af10df22bea1b8ca99155e171c4a191e5029e0dc2184c67f06122a5a25bc095096e2b744358a9b0cfe1e6480488070de6491457d927928722bc457b83810c7112de2df84b715321eb451344b7a3a6288c33f830887fb0b6c2f1920700f6158439a837b20b6482c5688ac7158a2b6c5658ac9152e0ff45694309876608e41848a248723539c5778b03145e2aac1d9867f04720c2615b8308869308e404d42eb95de2c3c555927916810abe8348aca84b70abc9c041fd8cba1a2c3714097812e2b32066c6f909c5025e02980970eca143c56d40cb86ae24b204bcad700a6025c566876503422b6a04bcad700a6025c0658b1d0eca2cea065c05315ae025c0658af50eca2c0a065c09701962b843b28aee81972b3433f83490eca482c5554097a65a2b443c08da7012e2b744358ab115362bcc33f87930132400480493810de62bf4990855505621c6409e86a307361cfc48d82a0812f2b346d38781158a19fc1a48891152a2a74001938125562a92001c2750cfe0ad411c83ab07961e843d387bb10ce1dd41c88d4904b6494c17580cd0196025c30c80030f6607f222dd3b928b2237213ac3cb06ce0ba44808274854b0a943af437195be4a045734233818e407210dc0db0221057e7e18fdb08b639d207eca9f163e04b4582405395ae2b4421f80530be603f4576867f0bc61a642b08b2f167e10747b5920b2382199c74a40fd8cee3dea04ac0fd012a024c54c40fd94460264513405395a2482c0af8053145a0eec554809301fa2b041f0935b018e101415988c681fb057c0298a2d15524cbc3c99001077603f45a693b9068e2c0406383df059208fc1b8820f046503f6516905b23e22c049c687191689014e2cf815f0cee1d8402991d90ca21e0404491f101fa2b0a029c05323e2086c5618b03145e2aac9ad82bf0126031c463421b87760f8c82d84030e6a178a029c6770b3e47c402980fd145e024c555405387c6289410d8053152d086e54d932f1b4e241c3c98af327e62bf207ecb03145e0afc07e415f85aa489c10d83bb00f610141b283dd096e178c55492070ac22c340af86f9167d12de03d87612085014e06482bf0126014c2f7443f959a1db456c42e1818a52842d482e087eb021411a858900ce0fd43618593087e469434a443f87ea0d4421f85b911f2195221fc76b186502162c4932d01090b862e983ef10be12dc21f40858d86007c033866f0d0a15042da82350b121aa434082e10f461dec28780848543197402e423580ce0a8411a83f58ede1dac6eb42358542019c11a876f173d08d62c4932d054216b400f81890b2e162403386850d5216d42a0868107ea1d7417087a1046a1e243b793531ba10b86a7e82e0846b1c143d08789046a52c4a14812327d908d611a8f1687eb1de4a88847b07ea366a3aec76f1ae11aa63b78c1a8d0b1dbc6e942a18d0a1d742ea801f0542208c2a085950b12019c8a5866f0d2a164c1b481610d511d762c491a50baa007c15088230a82165403386c30d021d7433787b685430a844a182a10b1244040ab83e30ba6526c2ca8067003e452ca3281171956150464287a90f6f1a541b486a988f61aa23d4d33105b601ec39a8eef16ce049c63a42a18b120f8c03382a11f520b6c3b58cae8b271dac6d842a1803e019c2c482a10a8216543ae81610f521dac2c947a98ef2539c34a477986d211ea3aec067190a1b0e8b285888d531dac5db46958ed6361223dc47b23fd0a861f18bb3185e1dac2dc8e0d05b63ea41508d8109f24dfc09386b102ae54541eb8d4e8d0b46942c4468182c2057460742a19b5a2ecc61782a11b0119bea7385888b5b4e442c44593a9ce2eda14cc2990f251626033851d8ec632c2033c76f00cd145e1b683a507f10216a1486af21be173c1ca87090a2e10f40e984bd0982430404293ca84eb0e9c1e5889280cf09d40338fd08533206414c427584d2019c13a83510bed09d63b5826900ce007c13a851d0a8216d42c985d910621e24151866f0d851476151802884eb175400f826925a6208c2a085b500ce164c2ec88310f1219bc529426980ce147413a8fd10ed62f8c3b583bd07c6007c65e854102ba49a40c485cf0f6209a420142758a3a019c00f8275110222b40ae85890be61dac67b867f1e3645940c445898ed6007c033851d04ea22040ae85410b262e9c2dc8e9d11860f5c1e98d791a821edc6d142758b5a007c2c485410b6a164c13a951d0ed61a5213ac2750b1118b627c903d281a264a13ac76b0a82164c2da85d922ca09d22d6c01f0b1215042da85932442))) (q (q (ReplayFast.packedGroup 6 0x21b42238ddb02862e8c0e4850f19e5072604c867f2012211c37987731b91050e1c18029269249f467980890cfe211c1b88dc8817f09a4590403f8292051c03f80c50ede072400f855d027a0e0c9fb92bb083218ac0a180bf007e0d341eb868f26c61e4c1ab900126720d620a1c00f1142275c347403f803e0b640a1803e83931dbc131414387061c148c181430cc201bc0e4931d0a52538a131c01f0aba04f430e4149828e0524014886d00e7120c03986af0b9e437c99480d7097a1c442eb82bc8293098c0a3807f018a1dbc0a441e58cba4f9c290862a829305242ca92ab069a4c2423292ab084a11f42e493f707ae16e42a280f311421d8c0f280c7233a068c24a857d06ae2c9c32e88d70ce636948408377223907963b183b725564fdc1eb85b903de1e843c486bf164e0e0c2ae889d0c560d5c0f241498ede052215ec14b0db505260a48b370b721654955842508ca011445093d9200220bc3d6847c808b16bc15580af0089098e0a380c511064aac20c41e58b920e0c86c9111256e034c0928703299904f69fb8719027a2504351861f00ba197439f414780fe03143b588a727ee051c3b782150fb616e4158894126120f1c84c93f71b46377c0f28ba711ae1e7459241e5842a1f6c38c826303ca2c92131c2150562250484c8da30d360f1c44b87a50f8a098c0078a81057a33dc06490d68fb71dbc4564147803e0e0c10a814712811e761c181479042051a0f2c55d03c91c0e035802083cb43641e085af166e04ec0f280a30102241448542638782098a304c0b104fd01fe03f876f104507ce0b18e9c83af02c4342407f83ae031403f81f30c12485c02f46098c1223bc23b46098c121d8c66846098ec6017c24586090b7228842ca8a6926f61e243ce883110e21eb438183788f5b15142ec4703876e1654a8b86610de61c0c37f874f0cea2222304c25d0a0f1d8c5c34495870615749fb87dd233909761dc825c83e7469403fc1d7018a1dbc3b5876317ea35046a1844703e634ec69e849517ea22ec29c807e892b055c0b189931a5507ce1c1813d028e2504351861e828f157499140bf8aba051a03fd445298d00de01b807f017d075e0eb87db03ae1dbc69041d783ae1d8c0f994e718d907ce8d2805e83af03140eb876f15e9075e0f984950ede17540f58bf50c1234ac2dc859502b6225c1e987a10f1220dc5bf83b72a2a4d4c0eb81231a76022438287ad26f206243f68f170a0e173c275483797ea17540f58d2b07a647e469d92ab1a7a511441c41eba13207aa411cd210fb71dac693876329ce34a2397d03f258d12563b784948c132bd40338d38892b1dac6a041f38ede20da062c1f322e203120f9c0c505461f6c3b78622826f029c304813703e64ebc08640c58fb61dbc0628a6b092a1dac44c40c5818a1f6c3b7886b0c92175443c45d38126024466b40c58fb6291c41187db0ede214456480c52662190c43f85d310f608d429985410baa15dc343872f08de31f2397c3bb11be1f84397873500f221dc73e487b8baa21ea43bc06118e5208e42887db10461dac9968a7090471dbc3ed88510baa208c58294e708de2c32411c7db0ede214443f83ef05621754435882310ee22042378cda9103165c2a085b52a3a4b1a43fc5d506a229ac43dd32d10f311bc6bc48778ed62e4a435d32d10a1215e3b18d968efb17441de82110efa53c2428c7db107d08c62e89081046244d241fc76318fd20ae38182770189208638182768fb71f6c8d28820904b16c417948218fb64cb47e8481f8ed62c92404c239056e436c3ddc6f30f75201e29c853f1b8d089e2d7915d044e078a3edc76f0ec6250c64e42478ba21f6c123452b856e14aa1e2c705063d091e06d824686ab0f141aa480381621a3486288d4900301bc76747ed8a82152c6a347db8d56120c74c8357029610bca7747cf87060c8a0b5c16f01b61744899816502d6068c309911110ae43da3e6c5392a391eee90e88f311ed14ae11c852a8e2b1c549f847b78706159c382893724221d0c3a482f50cae1ca23d9d19519fe49f23d6c7051d411c96058868d1b722352336c3cd0cd909361e993810f421e243ba824d26550d561f780c52662217c1aa910089630ba41e89327096106ee2d1892e824301ac0dd812088bf117c39247a9a2e210223d3d2771d321a1a3c2c4830b5641e481990648ebb0ec437c859b0eba132c29d924a8ebf48ec2cf810c84c716bc13147258e4a3f821c6c0c707191d7637c93f88e4b3db463d916519320b4c63482d918b209d464546f7a2ca1fd237ac4371ce50d56041835488bf0b6c18942899c6a0a2486f443788be057a0c3c03d086d015e02b81868d87045c85746a981ea207c1a146958c86017218bc317083a15243e7880909c914d62e489050a691a16037811481eb16ec07a466f8fda070a00dc2d30d66006a333c2b518d1179e63d82e9191510c61ed81630e1a21dc1a1426384c6471a154c431095107463c482a903a113c693590d684c71724057848304c613c22c9c53d1c8d0a460ad829089c7164c03584e2869701bc1a545ad87ce01422cfc0d70041164e99b9133073a05940b5852d01c648ea271d13301b605940b584b781c6042a244c1050eed0ff6032802086e301bc2b794ea8683413c6234311870608f603785e6824b04c409f8020804b0edc17481250dea) (ReplayFast.packedGroup 6 0x1dbc2ca85b50a1617545a98c1b183a2f9c04c84cb0cfe46ec24085cf0d5e50a486f8825097a0e5442d866e815f009c03494050ede2d4c60d8bf518162f9c04c82e907a219fc8e540698ede2ffa033c76f16a6306c60e927917cd00ee06280cf05fe0d5200dc5d500d2019c05792590812006c0b2803a803704dc034806724b202fc2ea84090036079428581490fb61dac2ca876f1a8235e46ef812b0df210020a4d101229641ac72c90ca80cf01a409b876b00ce0fd459c406780ce2b6209bc0690bee1b047e880698ede01a400d81e103ca078c92c86230e4a1a3c14b85410b6a142c0a48137083219240ae933f0f420aac33a88670c921d8c2ca8d431c224c9c1858305123d0526034801b03c207940f192590c460a5c232859502560ab420c86490291078e0f08069048205c20f0ca210dae01a60398068810b1c5ca6b40698ede01a40d98085159901a63b7806883bf16040f140698366142c357942903a64ca41ca8fed00d2113406b82890eee197480a81e10db6048c33a8c7119221d7464a40699fda01bc221866100d2077c8b686da803741344ae850b042a006c06e82d30d6610a411482e1098104dea3a839520d602bc09b41cb8b560b541dd838507fe0e6c097839d016209ec1318483001212ba0e3c1c7039601940a941658b9e07ac13491110d761e9a097c3bf126d035634692771005033e16c82e510be440406a80cf0d16059429680e3042d042e085812f0b3f02742cf4673920a19ca2c8c5910f5912fe21284be8d631674a5d4231a86608c221bc537086d086639282188587166c16141eb8b5607aa324c3cd0c91003e285800e844f0ef41134085832202121fac19107e9162603f8d2483cb0bfc0f2403f85fe00fa120c1910b11019e2468066813b02741204235832208d2335c3d10fb1002e894800a839b1864335403b8b9e120c2d581eb04d200ea03ec3e3070a159c03e4035806a0732355c2e9191919ce1c2947a8ce301bc034c66110a50116a3a839920d604bca0d80af268e48ec3af8069008919261ed83d71a8501ce95580728c630ba434e93808c3f1abc3bb91850ace0a2432e92db0db5087610e8cf1279e334a10ed363043a37440968d708c3701bc08945658aca20f2309c67719dd18462e58a8a81bf037c09981c680a3186c1be80508c1b0ba41e8843880a30f9c02845b3a07e202a17bd04f0c9101460b681cb00a201ac17b88cc8b0f00b48c0406d827e01b40e6437187060dc20f5c4d103d515163cf938c845704ec1e082f107ca08ac8a045299066342a280c8b919e5133e1608b5c831f49f48ca94e51356063a263c5870b02140a176c2ed1bb1131695a8f6c88230bfc0f2904d0821124e3b78ab48823124c208808505fe0794736829688cb1dbc232441189260bfc0f284111cda1b5a208c3ed0d624c44843871702964d94267841089870bfc73681e4892b2d6c52092bd17e5124e17f81e50926413410a4493877249c223ec4832739105e1a38c8e881f1dbc23e440b8e5e140214bc763052d0cf62a0833c8457441c11543fd8e6e0ca21cfc2c118b500c60189488869b53649fa433d8a7214fc59443338062471210ec3b30b2e07520f2c21d02e246940f242e78bea17c439442bd8dfe15f40a1421d83ca0af4937821c857b03140f2807f007e469415e822d0a8203ce2ca80f2857b46942ad42a98ec6305a134c5ab0906035c06986130552008210ed1a50bed07ae2e784c483cb1dbc10e8fd1007e142c06285d5156a1d8c59381eb1622058c0f2421d9fa200fc062876f17ae05742ea850b1eda07962ea81eb0357062478a4149a67e1e8c3c887a1101e20e4384850b0baa06ac95983650de61d043a186610ae102fe3b7881e8007000c9c0403f807e02fc007926f005102fe007881a80771e14261400f807e02fc0a4800f091a288410e400f818a01fc134800f29ce079401d82bd0ec6298215ec00f0b724f643d087890ec6172c99585b2807709a4a73800f091a08741bf855d0c564fdc06083d70b7208e44eb803b01324d8c1d98793200207bc0f680c702ae103c24987df06660cf41ab84c71d3d09a6246821d06fe23b430694e704ba1d8c5ad8a4117e60adc33841e5801e123412e821c829300fc05f848d04d2087205fc1e5017e00fc03f80c504d223b400782bd029209743b18bb90b722a2c3dc8d0a829323b4007837f232a15740a442bda9ce09a694283e30bed03b63b580ec83cb00fc00f80bf03ca09a416d829ba7ee050c1ab865d0d121b8a134c01f00fe4c244838611003e0f5c48388a324b216e43b5876301da235c0948dc312ce54520f2c03f00fe09a400f807f018a4c2400f848329ce003c1eb85b907720af41c093f7084a079406381ef0f421e243b18a8d14c228bc20b8239076a28e43ba85af05ce0a6c355857d02965344192429b8906172414d41e5a7ee17248ce81a303ca0d5a15ed4e70b2a007c21280f30ec61c1a14dd135262a11240a5913c84d3241c007801f07ae16e445188a527b203241cf87a504720adc3e2829b0d36102c31886ee84c70b5405881150482072603583fc829318ac48793f70b92109424a8357000e199489a91170892052c255414787364fd201ac035039502fe01f80c5017d050e36f86e10cae052a05fc763120e2f9201fc0c5028e052401f876f183e374c05f83830b72)) (q (ReplayFast.packedGroup 6 0x2242d9406780be00942458385035e1d8c2b385970036334496387930f1240044189381011634d41bc81f30ac900960d7805f004a165404681eb271a1e84800882f0116019c3f08763175d019e433805f0ec62df45e08baf11ce0adc0338661111902362ca805f011a017c3b182150a8a02bc61e4215815e344a012c05f019e06bc02f8597004a02361dd82d7194a1f84346839d0502022440587930f124004418855f24c6022e2da853f0bb100963b183af0b2e06bc02f801b045a2fcc9c683d70f421e8c3c488670fae202ca608089011a022c10a8ceb02c60094118c67d0e9d085602f8bf30b2e16d400d8214845b16d42a2852b0cea1594616853f0815087611c9142830306041bd8231223908662d58f59040a13342a7894d0bca415210ac5ab0ace0e1424183dd04ae07cc89e84a70112199473f842f10161e4c80081ed02ae3acc1ab84c10db618fc2b2947c83e71a0c14394af09d106be02f80ab803608b203ec01b0931017e02f80271fa1017e02f914b06a2009c00d85d500fa06bc29980ab08de009c02f8351229601f400d81af0a662b645b78229191906be826807d00be4cc4384914b06a2241c013801b0baa00a4055846f035e323411a822902c20da42588b7a835f2aa45768b01035e2c5a055c01b0ed628dc516822914f101f602f802700360bda02fc1f30baa11bc483801b00be00a4360802722ca32342da85cf0f621c245f1865515b1019e2af80c907ae13c202fc05f00360eec89282c90a66009c033922104c609a2033c05f0baa0eec89281f3004e4594033846f16dd019e0f985d508de006c299802700ce02bc03e8c3a80cf0b2400d853303e6009c03e82150abe1e843c493cf196d017e82685d503e611bc055801b120e00a40f980270b2a4594033805f16b1019e0338b7b04322e12033c06726fa151457640ab83e61754237904d0036241c01481f3004e16541d89165043a30545ac8bf101562fea128c2390871087603e821d043208545c2421d99d234449838b7a8433157c3d083d70d564c9a0f9c76b03e5085e2da87cd279d07ce00d802714a507962a085b5118506be1d792c7026f08e48174027a9ce009a055c2390c19009e9559165004d027e27c86a314da0df438d83e9249e3e141ae865d05f1009e00d8029004e413429f801b2852027c33094730a1e0b7204fc76f2625009e826801b00524cb42da80270b2a027c2ec882f20024e040d7402781560f4401340ab815603cc09b40278b2a07cc01341af8ede34aa09bc01b0ede29d2055c76f1815027e3b78bf4804f1dbc5eb401b803604dc2fb401b804e28842088137107e009c22880270036288400f813702e2104410c87251e86027c2a5854703ca31442108f7508463d9a04fc02705b601ec1b2801b1442007c92c8137019e05c43e387970f221e4c80081270b2a11ec0d7805b02260454063809f0156181c2ad815b082d079600d80271442007c92c8411043204dc0678171024e3d0c16d8eed1ea2053c1298251099a153c2d58f7b1d223ddc3418527094a02ac2a584ff20260bf422285e4803704dc00d880c826f006c01389071036539c013c0271fa103b69b794c0804f1b5c3b792ab192e006e013801b0bed017e56082291829006e826821d042e0794013801b0ed6215a00dc027003608740768597042e228c02f813726fa0a8c47a421da2ca087410b81e5004e0a263b58c7c843b085c013801b043a09a6134876b1a6509a63b58234843b087410b80270036098e3b58b6f0b2e2b649be8be2846b2c045c282298a82101a10bc76b042e009c2fb421d854604da10bc137004e006c5b783e3250a009c63e807d015e32da033c597160234cc03f854100cd08565fd8d3300fe4c1c6ac41e3872e542209bcfd1004f009c51084c3026d05260ae8161055104de013840d03c6052409b801b0ab6033c2cb883f2a224df4a7041eb8ec62d6a0f1c027144204dc0b841e18ec62e6a0a9c76315dd0526151802681a7052c0694137a9ce009a069c6df0dc61a8c15040cf8ec62dc2066c763155502fe07e806d106902be29c803a804f17540138f6c80db049c0958ba080d34e040b183a500260d9c174866a804f009c034801b0ede01cc11a8a9f00da413457a406d88222c1458e83d70692143c570406980e6006c0138235265a124a033c1610ef100ee26580cc804f01cc2878067088e159c01d85b50a16009c03683cd0b9e1abc994861f018e035c06981ef02a6400403487e9089a175c25a806f08fe4f0427782b3084e1dca036c067088e1a4c2b3803b0a16173c35790df2652187c38480d701a6054c034844d096a175c037847f09de1dcc1b28c71288e3202034cfe9097a1794a7c40678a1e1dbc01d801b00ce1984037856f08fe3e1403483830c5601b421d406996c631c40348c9280cf459440385952852437c1e3870900ce02bc6cd88e51ba102be2da80af02c6337c6ce8d99013219fc42340af900e3a72034c50b05fe08743c990012702140493c8d9c80cf2e844728b9480774134287801b007602bc09191650036165403388ef004e01a43b78b5318362fd46058be701320ba41e882390f360762033c01b00ce01a41c1876f0b2a2d4c60d8c1d17ce02641db88c90a72132c0ec86f30f2e1dcc4088fb1183102be00d803b017e459405740bf803600ec1c18447047a) (q (ReplayFast.packedGroup 6 0x41340398d091b5e09d46a841ffa2e207be9238f5e83db003c9e341e582c612c20d7c00f033a0074014876d151e4aac760419d833a039600e80e500510676007801d0052126c7b6418f801e53d20c6c00f0eca0c220afc00f1945050637a84371f82057a09dc13b001e121209dc00f14fe297415a8a6481cb16a49094023801e0324a11401d803a008c90c803f803a413c01f802324fa4654a7289ab07060074115813b0a16063c2c394cc807f003c011929b033a003c011929b14fe3b0400780232536007453f92b50281008e906800f003a00fc011871f1aee41349e34023801e00fc0118a6e807f0074945800f003a037c01f876501ca06340d7904d068106be826800f1b82207468e418d801e039401184c50039039600780df0eca00748268a90807f003c00e80df0eca1db401f8023019b493c7b6403f801e2a3c9278a90803b483400780cd003a16245328037801e067200ec0cd003a003c3608025007e06740d74025801e31ea00ec025006e0e0c8ca801d01ca4bcc0c687bb03c9063600791951baa202467a40e58706007442f83ef049220ac3d94037801e00940668d77278e003c9148a6e804b003c01b80cd01ca07b400780cd006e03940ce80cd006e03941c1813b0a16009493e9195031e0632012c00f14fe1db40128a8e81cb003c5378c051aee0eac3fa80c4806f49a400780cd01ca00dc0f6c19d25e500de1e0813b06fa0bc48c4917324fa465401b40e5801e35dc3b291651b29033607280cd0b521d120f5c7af0cf219dc68241e585761d940078e130f5634720f0d32d1d81033606680e51026052e9968f6c819b052c06641af801e0a7a072d20b01ca06060078be082e31db43b28c4882a7003c960414b801e02bc0a0c76d151d0396906800f01ca052ca1180e50282052c057800f22ca437c45f8d30829703947af80e502820ec406283f305fe003c37b4141a41a003c0a08ec101c9050600780e50b1629943b68141151d05261d882e90d3a4eda0a0c00f22ca437c53b870902c60d9c258850f14b90396905800f01be0ef490a86c124060acc02f8be1011602ac00780c901ca322a079c00f191503961eb83b102c60ba438693b71ffe1e843d287a30eea1f143eb829301c9037e0078c98819f19e430940cd801e008c0078a7f151e1b0443240c585760f2c9d6938c815f003c01140ab801e31a2045c00f14a1020637484d880ff003c189407d801e008c53f405f801e330a013c56706fa05b40a080de804b50a41cd90df07064ca438893dd0c01006e287904d0035003e0078fd1004e003c36b401b8d5e437c9948f490e22052a007c00f0bee4694007801b0511003ea73801b004a39b4062800f0ab500fe90b825c801f009402f84110772006c1bf9295001e539c3db807f007e03cc29c8f7480bf539c0554025a9ce006c41f401f86da1fcc3bf924d0a2d006e00d805f0bed006e02f85d51eda0094168801b010201f40458029003e16bc35980cf09a6050a045c081004a0b4403e9291077a083c3f8850b0312022c02f85d5067a15c40f281491e6101f60408025003601f401480af003d01f601283df194a01f2045c05f0dae00947c9876f00be03340a987010b2a017c00d88a10a66009416681710c3a22c43c4883101161fc42074171902a00920a9d1f10049033602f86d700fa0332067c91d0d66120c8959490819b009400d8075005101f601282d100be16d404080cf048201f40668153081614fc3f8826e819f0094057c2d107be1acc2028f1902860e642fe93d281031d3401240678cc2210c211856303fe11d402680812136121c9ef4025804a019a046c38d2599019e02f86d6804b017c298805f004a09040b8808d1026019a046c02500ce017c12081e103c9019e02f80250482019c16b921502e1019e02f80af035e017c012855b00be275c28e402580be00940338530804b3fe40124067804a1df402f801b00ce00a404680af8ec63172046c763047206bc15b83ad00be2f941eb855f01921e8499382e9191e0f741bd8721045d019e3b1805f18ba017c1d8823900ce2f9464783d70c61019e9348025819e009400d80af005214cc0d7808d0ec60ebc02f8c5d0302019a0f2c05f02e102be05780cf80be033a057c08d004a07840d780af04ae079402f822902e1079602f81e5069d02be3b180ae826f39fca4740af815e165c09b87891062022c02f8c5d00be14ac33a8f7508fa0bf20f0c1af00be0e1428994b7072e0e8c2d680cf011a017c3b18c5d00cf4b1c11c87932286323a012c1af003600940338533011a017c067805f026e1e4c800855f0ab504de2cb805f257a1f1c0a9406780ce023602f853080cf017c067805f0b2e019c9be817080cf017c2ad4025835e017c00d8025005214cc033848b0a0e1d8c2dc889d19a234d496383d30f261e24800883103da07bc0ab80c7084a17248ce83790d4a164423b841f21f5019e44e81af00be019c0f581e107ae157c17487a10ec64c9c5be4067913a06bc0338763075e165c02f808d0f2640042af8bf3043a0aa2046d2bd279e344a033c763075e165c44e805f0036019c5f98495026e0aa2033c5ab075e165c0d7855f0f421e24433880b298202240918e9b0de608c2012c05f004a141c02f80250b2e0234033821708ed02362cb805f07760b5c65287e10d1a0e741bc82810116) (ReplayFast.packedGroup 6 0x4944fb81c3064e0c8c0b3826b07420fc42e7872d04ee1d5a056c2d900423f82037c0211fc2027403580bb00ca01bc005802100320b640f283bf0bf227dc19384c50afa24b2005c019013a1724056834b0162072486c845f001502c600c947b015b05bc00c809d02e605d4482816900d602b422f813f299902b604e890500d602a408a402185aa01ec00cc01900420e0c1c281e5008b192c05d80ad0786042c0ee40418a4a24941044019803205cc0db816901c6008408a4019803200861c1845e8033010400c809d022a044c05480ad01ae0084022855d0389011626a8133037e16c4494404180de02740e490d900ca443c26a85c9038214bc22f928d05f6520c2248041070a1c642044041841203a2005c09d00d6241488f809d039201ac4828019017601042d8804509aa019400581bd290614942c684b30dbd01162ae8019013a01ac4828041086a072426a852f050e0094144815f052e19dc20e86f91f8a3f1c3739440808315440e34019813a02c4087813100ca01ac0e4812f0bea180c17d816500322414946842b00150066241809d0262072409784d70162006408780d5008205942c6806505f6048430185fd008a113486081e507760d8c1ff41658392135c03282fb0bea01ac2c09065222e04cc31a86fd0a0504be0878019016205943439237025d0596098806b021e010405880450be2059483291172612072c0f24121836e04820b2c09d090604c4035858302ca02c400c80410be2087c02281e5077609ec1c28fe282cb112429a8643292104c600c81ee825f1e9c34380b1071212aa087c01903ad010600c80b1022a027405880190222035c06e8041077e05ac241806f00d6072426389f7021e04bc91a84a92326160ca368167050a5184136820104ee0fc2097c09d0162006408880d700d627dc097410f813a07240588019022212e408784d1066d043e04e80b100de072486c836108da01ac24184670952160ca3681b9050a1d1a020c09d027e04c40e4859f021d0066058809d08be006409f81310392167c086401988be0e0c22f804102d605941df82d5059602c404e8265042604340d1806500d6173c00c421388be01040b58165077e035c08381c3042609c4a3094cc8427117c13283bf016249dc2558273047a0a0a0b2c3bf01620bc41ba832304e2084c89e8633020e529c2cf4041808209c4188404189a6117c1df80b1013a137c086816501ae010409289f70f9d137e037806500d6041c0e485f913ee4614a3682850645059616c816b01620b54269845f077e027408680d70972049420481650bfe0e0c11e94cd04ca002414144d388be02c404e84bb021a01bc03281c921b243da188c3110162027493b84ab246e068c08681110392119c86c845e86230c44263c0b1095649dc34283898a3e1822188c0d7013a117c09292770162131c1888388898f0e0c9bb4277877e18bc13b84c585ea0e0c970434d8e221bfc84382f50e820e541a64417882e0c1c1d644c381621a3425544c18ea618dc260870f0bda17ac32784de898318dc42c8827109a21142f484de896b16f40ae88d2801f003ca0b4225801e0892257c00f0bcd129e007866688bf003c22f402b801e00aa175c00f05d5129600786ec8937003c9184499801e1fd224ac00f24a9124e00792de8917003c93f4487801e4e9a242c00f29d1120600793be88f7003c55f4477801e2baa237c00f17f111960078afe88a3003c5474445801e29fa221c00f0ee110e60078e16886f003c698442f801e2e62213c00f1ad510960078dae8847003c6d44421801e368220fc00f1b8110660078e04882f003c61c4411801e2cf2207c00f1b6d10360078ddc8817003c6ab4407801e387a200c00f1bc50fd60078c3087db003c60943ad801e30121ccc00f18410e3e0078a3e871b003c591437f801e37521bcc00f1b950d760078de886af003c6c14355801e2c2a1a8c00f1b150d3e0078d768683003c6ca433d801e2d0a189c00f16290c2e0078b4a8613003c5534305801e2cb217ec00f1a110be60078cf485ef003c68742e1801e2b5a16fc00f19750b760078c588593003c5d242ad801e2f2a155c00f17590aa60078bb48543003c5c8429f801e2ef214bc00f19690a4e0078b6c8513003c6564287801e3302140c00f1aa109d60078b8284df003c69f4269801e37aa131c00f188d09760078e2884a7003c709424d801e2a42124c00f1ac909060078d1c846b003c6ff4231801e37c2027c5c12266036c02785e08353138422a81a8845f422401e82de845b1d84611422b875213eca5f4229a57e4cba0f0c00f03c108761ca91a0842f01342264215896a146a0ffc5a926d507be058811483cb037c001c76d001e07bc92381ff00062f247118d93188a07948b28dbe83cb003c2de83cd02c60c1c034920f2a2a38746b187090246159c1f687590eb60e3c2634003801e491c0ff81ef03ca262c6c68c050a1e4594826807319b235ac2c480031b05079600781ef248e07fc10a8bc316ae003c2879165209a437c5bc8b9917061c241b381e4842b003c0f781ff248e117c10a850f0b9e1abc03993c10dc21b7c30f865d0d2e210489d4215801e491c10a82171c2e30e410e91651b6d087600783ab05d201a4009824d1aae4ad46874217801e49e428791651a2a2fbc9838ce6842b003c923850f22ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1f61e783cb049101d60e2815e80a702bc03e4041a59e05e40f3810b031a0ec407982e902de014c015807d110a1e4c07d8179120e094c1ea87df046e039c20c854f040a0da4985812701da082c2e680af022201d4118828100c208e48f082fd02ae0eec16b804104f903ee0c6816f00a600ac079807d06d205e41f080fb02be044603e80af02de12fa07dc093110a1e643c3806101f64e948f040e782de014c015807d015e039c217842507d612fc21140e782de01f40c68053005602bc37c82e906d207ec1548111097e0aaa029c07d015e06340b794332612014c0e1846504ea10dc08b840a80a7014c0bc83e10b9a0b5c346893501cd071603082e08387014c0bc94e7090a4c240c6807d03ce0a5c16e810b095e05fa0c6c053004905e603e805302de413c967817905420d542c48427069e065c1db83cb06d60fe411587eb06a21e24a1e821906ad05e60b792cf00a605e40158309071a0c4c1838219082105e6149807d015e4cb41d892cf209e014c44287890fd6037c3b2818d05760922073c1f702f2039a0cbc58905760d3a05ac12906a1021e15b82dc80fb022c151805308be02d435a405380a64cb402989070d69014e029819700a60a8c35a808700a6036c8ac82a300fa10a40e0c7650491021e0298087054601f406d915902de1d9424981bd055a0c2c20f824104ba0dac15a93570456094c123840680a7250c01b805282b3112c0ac4053888a078402941bf875250f40ea8357025a10620c7c18f05f10636240818d07f105fe1d7823901221f7c3c991e682df15742f191ad26b23d7c03e411187621be4095831680fb01f473d40cb83fa032a05ac0db016a05bc2e681f52a1e04440bf82e280fb01f4996835c80fb1b140de807c832f027406d8153266e44cc1ce817902fe065c9cf84b6837b0a8c36287a8836f371c69b8b9d183204a41eb81219b922e742de81208353160c8d441a389ea1b0a0bdc3e9054905963c590f482a70b640b2815305aa369c35e41758ad2170c331815125cd059e78d81671cad05a6290846325f1059e0c98ef2803346fc19586270031054e0b2817b02a600ac0b4816705b20b2c16a82b3244e15542b081a902ea2d8c5eb8c950346325a0bac36b02e906a65b08c8719122f540d1c8e9096905d60ba83a916d219b4402417596d605d45a7418b820e18cc32c877682f70b6416a8e071fc105d61d5866c82e71a040ad8c2e82d71d546494169a2e20b6416a84090ba2059c2aa85690289059e2f1816585b20b547f041538016178c2b6800a82a316148af413f8e0a15e2099c5c523c904c663e812b177d04be26684d502a101ae5438d4b05763732031c06500d606e40de8109020e018a092cda71661013e02785e2823b1d9c62d410f85ba043c5ae811d0bc614dc2aa856117da00ec5f5411da48a2d7409382ff0322053c08e812519c6056c76b902d031104962f18da71a2616fc1ed81270aaa3434090c15d2a29047609386990b3a4f3c3c98797200220643c88811022e04746d387fb1dde15540908c570b7a057426581a90a210486681841319f904760c88ce10a923bbc2aa81891fbe3392087c2dd0ff6043a08bc6f905d20da40fd410f96ba043c08b82dd0aaa15a42b08121023a0a8c2e385e10b4e31446298c5507d6290a08ec5c7023a051452d41218ac2049c1b68ee910fa1cec77b86f90eca344a08ecced19e244e41f58cee822f043c17f8191029e158416e410f96ba049c17f81911dde053c1c882dc82170a4c080c0450301037605582d100fe03748b540e38766496c12f40dd85a20e0403f40d58cbe02445c040bb87ae0324278938c8173172c0488bb8816f14a433c867f1c2902ce33c8b74816319dc33c8be8815b2dec33f8bb6814b05740b08c1480a702bc126876708a101163288053011604041f09337285a014c02286510546194c2288761120e0932029c0530ca20ef405792570155014e328805325220b5c057405380a6194416e406f805e00b430b405392860adc11c8045044e1734235865105120a5c3ff8024808b0a8c014801d24d250ac9ca8045014a0ef43be85d10c8e01bc0ee4045a4d20a8c014801d07c20ef40228e590166077c0fb4045854600a400e92690ca250ac9ca808b077a014c08b806f008a077a029c0530c2d029693482a3005200741f083bd1cb208448ad86b703ed02867b08e57033e3bca037c3e129e200340fb405381de02841f080b300a600a400e915d0aea16040be949b031601bc133929080df0f841de806f03ee04741d0406f87c20ef42c087b522b901161f0949d0635003e12b80ef008a02e405280b70592003c03780290e42153c0bd913680df095c077838d006e0d3c02280b9059222143c99001016e029400d826908260e641f3817d2331011612b92d7001e3fe4164400f84ae00dc1a7838d110a1e5c40887932002049c0e780ef081a053c16180290e4e1c84967800f04d23e049dc875304de1acc77a403f84ae1a4c1348445143a100401f8045201a0b241db8399068e1e843c4931726564e6c1bf4045818e4b341cc80c904de08fc1f282cd25f9003e1cc847b02a60eb43b28263256a1c94237800f071e0aec0dd403585c205740c040218c42128200cc03d0875002e010800b015a01140f283bf015a138c037802100320274089811501ba035c054803501c6) (ReplayFast.packedGroup 6 0x1ac04480eb1b9e04f48b88a7c827b01ac04480eb1b9e0fbc092809716ca0edc1bc931701261e643c3813d1b9a413c69b82330bdd04f6044806b01d604f46e74125811201ac10c8dc482430a6435f40eb80d602241bc812500d602241bc85e3011201ac0758dc9027e306404b8b651b8e048453e8379028a2c6c89c932526a61e4c3cb8819102203d435882c319061bcc6b78e91063e03020a2c08900d615b41bc40eb811201ac09f8c19024229f41bc809716ca051467687610aaa37341098dc526f61e643de88dd1a6e03ac43a414580d602241bc8555027e306404b8b651b8e16743b08dcd042605bc8518b1b0b06128c96c8c83115235bc37c81c6827f0224035813f046e372209fc3db012e2d94044806b1b8e04fc25a8b1a827f0224035812114fa04fc3d093b9068e34dc063806b01120de42b6876110ea373209fc08900d6371c09f8c83012e2d940908a7d0b3a1e2495e8ced012e01ac0448789128a0efc1ba812114fa0de45b2856d29624cac09193250ec246246e6851f0d1a43f209fc4cb0b7e025c5b2808900d6048453e81e706f21c349c0816304b61e8c34d877b0a3210f4391820a824302240358145183208dc6e4813f19060f540904145811201ac1bc85c7046e05120afd247163504fe044806b24e630641ed85bf06f2025c5b2924702422c6c6e487210aaa42d4872815711a6371a090c50b012e2d942d1806b01120de49238b1b0242544425a81231ade04fc6e3408982be02240ee8229012e2d944a1839103dd022604481dd02be08a404b8b6503de04962b085e302bd022604491a5194d02260af822904420224937821f068a320ca3887a30ef608d411b88b501ea327a044c23503ba025c5b2932b0112049411d9353150a4cbc9bd8def19f61d8410e8df68477025c5b281dd26560224114802b165228a49a68ae30ec22cbc10ec88b05ae1a3410e4125843e08d41c0815f012e2d940ee932b011252c409183b9045208ec0158b31165228a409285a70b8a416c1f189070aee1c5c9a68c831f5200a45718265270216f4265868704e60a0c3d0904511b508ee11a838102be025c5b281dd2962048c11493531bf2416c6d38907065a303403c8edc846b0d148d2815f21ca057c2d283b90e0a0e042b087490e8618f439482f50dd60c949af8320843f07740af8229012e2d9455b888529624d4c6008123027e309a0eec21f03ba31cc0af8793200208ec11a894317b108ee11b8ca0846b4e042098c831b4e329a10fc15f045208820eec23502be0bfc3cb88110452087c11b823b012e2d942d1802b16522cac37c81dd0996154c33a84e70a6e106c87e423b846e32843cb88110586327a11bd02d02bd08d6922815e84631c2c4a34229a48e057a10cce0702bd084e0358fbd06f104f603593132851025e905815e80d71db404b822902be084c6d38c831a5a04f45b283a9046201ac11b802b06d608d42b08555005208645428d45047637ba11ac15f042608d4035423782be15b411ad2ab0bb501ae118813d16ca0ea4114815f0426369c6968c83012e0fcc0358a87195e50f43c487eb07f20dac11b42318426497c0af413d84261e040af40978eca329c0af8133027a057c1098235046204f4109823502be369c641823d244e162c04b8d01165e30ac1d3836b0cd908f609e8213046a37dc0af8da719062d941d48219046d08d6114815f1b4e34b464192470f022d941d592ab046a01cc015423584520dac11583f91a8a37d43f4866d0f821f4c12c8c26827b1d94653815f046a491c11485c50f02369c8f28b650756320c11e8af71a8a0c1c10c8d23027a351a11ec15f1b4e320c11a878107562d942e291e5248e0ad42878ae319f60c1c10c8cd519fa04f62aa813c846b08a43b2815f1a96380415a85c5075634048f292271bee08d411bd247165d08d65b2815f0eca38046d38c83043208c68168dfa84531d948268ca6844f0e1c72742258d1a1b8a110ce07005504960928304843f048c8f786dc843305841b5859284271d94653420b9b8a08a460c4205946a4bdc5c642018ba629620fdd2f71762024468241ed82ba056c64441e9804a0a4c2a98296832f037c1b68024825b02d41848355025a104205ac225016a0a82011c02301ff41347af402387e6121c0cb836d074a03bc1e685170cda1fa40149001255603fc1248023068d03fe077836d074a19b401483cd0a2e1fbc3c387e92002032414893b903d2107c0ab8721258a08d403080fe832f0fcc01b81970b1207b41d580c9006e0f3407780c507f200a43f492ab20020d1c1a041ed806e0dac213939103d907d6928851f2a1907be0e786dd296107860388079009a11d20efc0370115002e0ef800b0115077e90b80ae83bb4f3c43788e683af1db414341d585d60dfa0e8c3ab076a0be20e5c1cb069e0ea415041cb874a0ebc16441c38492070c12041c987320d3c16493070819034e84380d2838f40d42bf41c587a61f7c11b822083870e9404881d0831b049c0488ee720e23a320b9c1730d0236b20bcc76100bd045e1bd811682631e2c03b4117859e01ea088c5a709063f6207dc0fb0cf219dc62940fb995e19fc62d40bf806e009205cc24b01721842036c0bf00da2e22076cc7d024e04c2073cfa71f5e1154731405386d60db42134041808201140a5805280fb01f413783d904d1)) (q (ReplayFast.packedGroup 6 0x2e62b085692469001e16d80070116178c16d8007011615a416d80070116381c16b82db000e022c90580c1148628c45258099017219fc75840b9800e0b6c525808b241628c42d082d7148602641688a4504720acc33a86d50172038c015812922ee438205cc2db000e022c16b90e10bc618143bb92e50aae4a9a04dc78b1cfe1ff2033c64d22ce09e43e84007802e381c0034017802e0e1406e82d700ce060406482dd0472005c159809b07ba475494483970526282c961409b81ba0b5c04d8067030203241eb82dd04720bfc07984af02924c9c16f87a103de4ee402f406781ba0b5c16e8239002e026c1d882ff05b60acc0f39359201a042c01480f3095e168c04883d1228605fc99382230f260a5c3e187d503b2048c12c805f0e1a12c41c287c8802f001c05c85af22ba0b8405c83bd01360bfc16d80670232005c06a807508060f7407983691c9d035603a812301e1005e16d80b9008a026c17f82d100ce258444f811902460b5c1de80070b5e037406c80d507f640ec108838b219606040648e311d6a005c3da819b0d0645f476382031fd5036605c80450136037416d836903020a5c07983d70b361be4811882d005103560c080c91d85019e05c800700ce035436c8075024602e404d8007008a037407880f901e60f441b481810192036207cc6890d06076c27b81f281ab01d416d8079024602e41de809b000e16bc07880d506d2480c07940f1808a03741b2837b03020f5c064908d02b603ca06ace650e96399c8a792508173026c1d880dd05ae0a4c16e82e10172168c11c809126f61e4c3cb9143102203cc09b80d5052e1be49d9882d05bd0356159829305ae0b74048809b026e168c06e823901c619d423e800681a341c4a0c814e81730a4c09382e081370b6c0ef8024800f0b5c08082db018202e497b80d101ba0b74003867f11ba1efc3f384971d621b649728eaf00d608a40d7810f1c5a3ab40af8ea8800f0b5c08080b9000e034406e82dd01aa158c33082b30f561bcc3a4932d06f6121405f823901360a4a06ac0d101ba001c16b80b902024bdc16d80c10566250c06a87ab0de6545c096857a81ab0b5c16e40d1800e0b5c05c810105b6030406880f10d320352078d2f71c59034616d860f0bc606e434c8078800f539c08080b905ae001c06e829305ba060402f85a1299e4af2003c0d105ae02e408092f705b603040038e2d01ab018412f400785ae040416d80c106de03c416b80b902024bdc16d80c105a2001ca2d80d504aa15ac015814d1d0a14140c9834503123a1a06ac2db05ae02e408092f7018238aa068c2d70172040497b82d105b6016c07c81cf01a215aca4640d185ae040405c82b302de03540648b4f01a22f3a06ac10101a9073e16b810101724bdc02d80f905b6491c03c416f85ae040405c92f705b6030474040f98566037414982dd01f20602087c0791c59040690580dd01720b5c08082dd29ce116c02f4101a416040205cc28901720b4406e810f24162e02087c1cf01a903e61d980c901f23e543c18573268902e690594e721c2178c2d2826304be0b5c16d80c1021e02e412b410f87b20b5c16d80c10d3215541268029012207ec08784b502de250c5f44263a4162d9a06ac0dd01aa097e923802a81ab0b5c16880d505b6030406e82578d3209360c8807900c238aa121c6a7133506de75585f282ab1914751411b876e0ed45ae407381be095c170405d80fe09340a9845f04860e0c1a680730ce207bc12f805d27261b54972942921be173c1cd8395117a046c39684bd06c2050202ec6d90cba195c0aa805c80e701fc126807302a6117c12188ef070606dca6d425f849a0976039807e84870acc03f82db02a60744121824d03de01fc99680730056037c245825785be19b40c0424d80fe0b6c7b6424b8252038a121c07f05b6117c169862d1ed908f6063835884771b9c34a42379936292415f8c60846b006c1fa4233a56a01fa035c45d00d508a622c806a843f150c035421d8a7601aa10cc45700d506d622a806a835f114c035401f874a007a05cc5cb017104f6178813c81ab03bc06a40bb856e02ea0a4c3d3029103f603680fc83470fcc0d7401b80e6006a027c1b5034501060278040842b1b4c896419d81de0672109c36d06d631ba105c2af1599061e310818681d70fb4011831280a7014c07542058b36168c14f41efa55607ba100c4a705b907be816807e83bb152403541c7815e022a0dbc1530566117c1b8807f05a60b74055828901a20a4a03fc07f050d065e022903124d20622030c06100d5035606a92f7199104fe7cb813f1cc502e605c8d0a82f3025c25d86e082df08041024131809204c2008c009002201da073c0e700d505060a0847f00d50206895821509da0202032c0652161058e31390a680ff01fc3628fe080ff05e4362816309ba01fa0b1c1790d8a02bc04591a508bd057e0269506828b539c057413780d601841258037039e06440778127026e38dc8388e2a826f04dc74292fb224101b60c8806c827f03dc752413d86ee5432092c19705c103ae189836706a9025e23c824300d5022620e806b80d602240758dcf012e372498982b0812f01ac04480eb1b9e0de46d38125091a142c044806b06f203ac6e785c5012e2d94641813d1832082c9c08a7d0f421e249b18ced247e47940db815e827b) (ReplayFast.packedGroup 6 0xdac3ca83f8829b01040a6805c82cf01040998170829b1db40b88da71919050602080b1028205161168c24828302c40208c2302a62f9c33c850b00c6064402e8da70266062428a8bdd0a7a04a40a081450ad217742f98f3c828b01045ee805d0b8a02c4611815317ce19e475585f3183642240448f2c828706d4797414180ba171405880411846054c5f38679036e3b7a082c05d0ac20412099c13300b9018e031813f9c0e0172093cfd51cee06d47e341078bc60172082c5a521460172061ce571ed606d47b940638056491c02e404180ba171c755805d04be01742e38063020a07e41f39153011e054c0c88041272a3964061406380c64cf2059c36b16c1018e02e85e30b8e02cc083806322a607e400883e7205a4eba059c69900b902b60568b5d0cf602ca067c0b102a6033c67b86790cfe32ba087c10f1ca504364ef885b06e5040610080de81f749cc04540d1824e02fa021c56301a2010a07cd3c10c3612ec40040d3800e4852065c07f00a7001c78c403180a600c41c640c59ede3d9c0d78f78817708841704085844201a6065808303de11ec19e806908ee4134232808501160ed4069838d03be031405d869f00a5034e04281450115021612e802a80d3020c0658233005607bc19e847b08ca02141ca839d07c60fa41c6831300d20d540ef920903ad021601580f900ba01fc26188d5010a034c8d140f9811650a405740cb81064cb4065807e81bb4cb403f40cba4be00aa05ed06522a2429c08a408384420c2a033ceed04623a4202ac44f088620a4422403180a610841b4834e80430da40794019817a006424580671eb9006600c80bd004203bc15985c30ad21fc407d823f00aa020c35c80310882504c32d8315030a521c8cb9130806302f40778030810703bc01080bd056600643f880fb047e01542b490910106465c06580318052062401840cb8ad2170c22080f9110d020e05e802101de43ac4af80290063428c0ba85a50b4e03749d1802a803302f401080ef0566121c0808c4b0b8615a43308083248a45d484a80cb070e1bfc1df82f50032050401881e081f31c4c22083150cb61ae47f440bd81fe15ac010406781de03fc03340838cc24f0431c874703fa0cd411d4021821a05fc0108083005502560ad8bdc81070184729406783be0e1a010c06702fe0434077802100ea077c11340218042169c89386bc804305fc159814d004212ec7de87e4804349140778fbd00520acc0bf80951896053401080bd00ce020c09f831d02f21b4c391408382fe053415980ef1896019c086838705ea1bfc0a186e1012e020c15393ab277a0c6441d83a301f232545668c81061a2d8a07cc2c101f2133c626830d1589050e39e873303521bc205ec2b301de02549eb8c4a812b019c0868095070e3d7204ac2b3295a1a6c112863b02fe053408680ef1f7a07f40148095028602f40778fbd0052087c030817f029a019c0cd816702c232020b3ce3f0e7a390a0a1c21f00c21a6c03380ef057602f462f8161035a1e34800887329fa0d0c63682e5147502f61538242812b2b349fe8acb034202f456d825b1559019e08683f7159a059c086818b02de0d94077816b0ac2155403381868043050c04a802080cf169c15985c309060af4179819d1896019c3599437280653b41a9419d877e1a340fa418781de04340b7816b0aaa00a403083f702fe0acc07d8101047e01540c485151c7905ae2f1816e82cf04340c5816f06ca05fc0ce81670e0a05ac4318329030e1d220b5c02b00c203bc2a68029043e39520b3c19d021a00ac030816b07ee062c1b2817f29b6059a0cec10d005605ac03083f7031605bc1b2817f0ac2536c64a80891ca1059e64a81dd02cd066e7de91391429062e1058213041632041b48c70804305e43708021040d05fe077810d00f105d64ab8bd682df03fc2454167811239aa086c0ff021a178a0a6c2b31095021e04380aa81ff4a1c24380ff01bd043608683850299057e1d69381084d053608682b300f5052600e802882333f247eb81b51cf1043e7bc806b1ecd04362b680ef03be067429b855d0ace00a408682970df20092086c0ef03be07a2085c1c9084103663fc80d8820303bc4aa823681f703ec16282c7189d03ee1cf8c9a81f30b0415d8c5518ca50bc3b28cb881bb32541638cb681b301641af40d58132092a058c15301620b6c02e902d0bc615840a892470d32482c70390e1031632bc2f9802b01aa03e4856810501b203b41c094db0921036606a805d016205440a98699205a482c70390e1031603e4856810505b6178c2b08c5b0be632bc06c822f1d0a02645b740d9892232ba06ac15305b602c402e85e30ac240b470390e10be632bc34c90c10912254c24840b180ba1a6416d81530546036470390e1205a17cc05880dd01aa43044208b4881bb01740a982db0d3249149058e070bc64384816818b01ba0b3c86681750866025c07cc64509761134a82810c81bb491c015905b234a1cd40a780dc81e31d8460b40d980ba381c16d81530546017434c9245241643848169247031600ac078834500ba40b40f680d881e300ac2f9814f01ba0dec0c480fb02cd03762f980fb01410366151805d05b6054c70392470be603ec0c48f3481ab1ddc87040c981920354147828b1e49035675b828d1d79032678f8f27052a3ae2060c5c300fd))) (q (q (ReplayFast.packedGroup 6 0x32c0078001209e004c0c782b50381004e82780130002003c00e801f0116029c149818f0eca09243508252803f000401380130056413c03e808f052606ec05f4013803e50cc007818f007e022c03e8001004e077c011934f0fd604ec3b2803b0025008e3b28022807f007c123801c8003003c00f801d09b60cbc047803f069e077c827807d048e0be413782390526168c0e881d506fe542c33f87930f3240243ef87bd0dca098430c81cd0df600041778854807f003c00f801d004e0e3414988850f321ef401f904f048e09bc14982ff03a20be41c6808b0122238c09b8675008500fe149800f05f20dfc827807d069209ba007c01f003a1c54007808b008200fc10486570e3900fe007808b008200fc054827f01b60cca01fc00f011600fc04e817c807f003c2ef808a801f007c00e83e7001e1a342e8885d03ee03844a5817c801f003c00e83c5004e007c01580ef003a0f9c2e8829d0d5a01f414980ad017e07dca58836d02ae1e5c3c487910fd6069c28b80f700cd003e00e83c5004e007c1c6800f06fe1ab414980ad012603bc0334027804e00742b38051003e3d7c01f4027804e00742b3805103be253c0a481cb0526022c1be80550122063a02ac07d01fe05b41f385a326561e4c3e080550eca09bc17c808d04a1015699587890fd61e643de85a300fa0d04134824904820fe41808250804f009c00e403b83860d02011c08306da0d0200fc287037a071a00ec07f01f6002c00b8f1880370f6c25a4013811e0a4a005c0df1ebe4cb401881ef0052006c00e81490116459400f81df0526002c159904d0046105c00980248047109c20783ed086e48949e7401f83be042a00ec00b0566006c00f80de80174f0c005401b87c6001c7d483f300161d443629125077a4854096814f0cc20154778400b801600c404581ef0ea2006c07f80690ae2018403c8e54803707bc00e857101a607bc018801d0ae205241028293265a077c005802922ca008c04f803b00360d3a04fc40d06a2004c207401da65a00c40ef800b03de00a400e801f0292027c14982050046006c009803b081d006e1f9932d0062077c0f780290116057c3d08789003606fa011cbdd00760eb200fd32d0062077c0f7802901161d44034802317ba0eb42cd86f9276604ac00f8816803b4e4400581ef006200a499694e7069e10341cc84210b7a072400e85090719002e0f780310052022c9968537016a08745ee8411029203fc04f8293081e077c9c083510f42004c3c4840d26f6002c17b40b583ba087c21c40318062143c02090df28520304920839b072a1ccc39588bc806302d401881ef00cb010407c81d300ca4ca42264031a72202d40d98031265a07bc061c18909360e1c78940b583de4cb43a880c300d2459424d81890169030e0f78a2103c903060209472816b053c05a8ed681630164086408f811e02c2059c69900c102c603f8045029502b6068829280db010408a40639f32397c0da8f9a80bb376c37c8d7480af307c0ad8d9e808301742e191e500ba482c020806d00ae32f43b680ac8083015c0368b6b00ba02b4020806d00ae0b4c4608063056632cc11587cb1b4e0832056c05700da02c464b40a18eca386a036c05d00da178a04ccfa71cc601ac7da406d8aaa017202bc06d00ae0b4c031804102a60174159813f015a491404c8bdd0a7a132c05094bf12061e5c40886b10de602cc11583650c7202de0448bda81670f1ca1484c8814349145a78099875653f433687a10f12026405987651b4e2dc204cd4bf18ca32a43508c5480db01742f1813f013214dc082806d00ae0b4c03180b102a60174905815d0b7a02dc1eb90170f421e2417690df0e12531c05040b796fe331c6a18d3b0766511409040a1974233c49b18dd0813302b40588b6300c601b40ae89230f421e241ed81050162054c25a8cf126c604fc6e8406d808201740a68041016201b461285bb02a62f9c02b82d317ea08e403182b30a7a132c09f8c1b0b3202b45a983b30252026407180a103b102b6905805c81431e4c3cb87e31022123c270406d808202c40a98be700ae0b4c5fa823900ba1e045a9805d0b8a0104058815317ce018c15985e11d56163c2d28c1b17ba19fc06a405780ba015c05685a90182178202bc0b700ba041c2b4856102a601b409f85f300c605040ae850b0082015c0c88f1b0f164c0484e80a080af018c0c8804100ba07fc49d81351e36015c06140b780ba041c2b4815300da04fc2f980630282057428581910082042480780ad02ca3c6a056c13f023605040318153019e02dc05694fd023a1e843c493630ece32ba099c73d07f9046e02e85c51d56142c0208063032201746d38189028205740a985f30236033c78d411b82a617cc0b3850b0082018c0c8805d1b4e0624099814102ba046c78d41678f02017208dd4fd0f421e2405694bf03d501b602e920b0566054c05880630282046c082816b16c602c4031806d02ba16f402e951529620f6c1e9879702ce20441618de11b4e36720b5d4fd0cda1e841b6878916be4d4c63b416780c602c40a9805d1712334c6bd83b31b4e04cc6b48d73212e442435f414da48a2f720a0c141008202c402e814d16a616a48938144829b0504020805d029a16a48938170829b1db45ac414180c601040a0814d0252059c5ee414d80c60edc159814d0792) (ReplayFast.packedGroup 6 0x8400d8017009e0124000802b29b61414776400180ca009402a84ad0f16000203ec05300ef00ac0428e5280db00048368090807700ec25e404f8a3e013c49e83c10279019e03e8f08802f00fc033801b008a008472c8435246a005a033c01b008a00e48e091170bea047c01f849f006e0272030c01b08e20114036802d8072445c2fa811f00ce470200dc04500c200b404b85231d4643bc0aa811f014600842fd85f1007605ec020950f008a019c015803b0082021c38e85b700ee2f8c65b8cc516de006c65e40a3805a025c29180610082543c04e402d80c201040dc90f3005a086c0dc81310a460312030d08b021d00760308a4d149200740118a30813f1b24260409d80420622035ce411e6601ac795409384323cca048c78b006e00d2031c04100c5023e2868e6e811b0c9c19483bf229901a60818068811743dc3704087806200d2042ceed033e3d72041c01700ce00e488b85f50be2212426c4019809a006203fc041220501f610c8e3880e72a940398b9680ef01fc03b807c80ff01fc03b8f9e80ff01dc3658fe680fb1b443648fa280ef1b1c36786cd1f4101d61fb8f5480e705840ad8b5480970224607402fa36a06c401783e702ee012a038c02100f1000605c800080df065c0004069a15a0002033c111000101960a8800080bf1e040004055a2720002029ce07000101469b0800080933fcc0004047a0ce0002022c561000100fe2aa80008077170c00040378b8e000201ac5e1000100c62d48000804b169c00040218ada000200fc5e300010066000935f0032419c00f810321ee4d8200fc0010b4e41940818860803300042d380410b860064430810309d602f200cc0010b8613ac2334017a6ba0002009c5690001003687080008017482c000400382e20512000c07f0002005c2878f6c8003005c7b68001002e004c080800b0116003401881ef0c5a111c24581d100e5000600080171ed9000600b80df0002002c0e880130202022c3a881ef0006019400b800d024a01ca001c0250016022c14980030b4624bc0424017a9ce007c005808b14420034020818105c2005c0ab815b060603ca00bc00b011649bc02f800d0302014c07980130156002c0458a2105c2007c02080190dc2197436f8017004a0a4c198925905ba4bb444787a1047a07c200fc01f00a603ca00fc00b0116010400c93c1144202ec16f821f0dc2004c006832f094a062400f82490e1a01ec399873d1e7d007e005808b008200643708013065e19040068a210312129405d82df0cba0324063818100be07c43d187d70ef60c3c07a8025052e22dc1c083b91f521c140a340198d360064029801f06ca0e04006818101e6017c257843105bd007e005926501150066009800b0116010400c83dd041e0dec390839703c60d6c0c188688033002c04580410032481c00f4019804219a4005808b0082006445b83811f521a5c97286290d210066005808b144200ac01086d30cd2004c0068041006a1a5c00c86270c4a01ec1b280370e7e1c240c080f305ba02ac012815b096100de020807b0ab21cd401d809700de00da01dc041089612ec089806f00ed00de39f855921ea01dc06b8158806b002c0458a2100560cc400c40218016022c5108021005600d400c800b01160104371865d08c20e6c03d80e90e72246c1c94035801649bc04540218016022c020829b003f002c045925914420b8400cc293002f00340c080f300be007c01240138016022c214800b0116045c066400d8016022c15180dd1ed9002e057800b001a144c009800d209e021a009c0af0016005c90a8018801b02bc0058017242a0604057800d0526002c05d802101de0fcc00b83bb080a0f1c05f88850f26400499f82b9093a01840094021801a0a4c01b80bb017e0ebc057800b002e006404383df110a1e4c78c8021030203cc25781c48033003405d8037017e0a4c057800b002e03bc0c682dc801b02bc0058017242a002c0778019001a01bc01a400d803202bc0058f93002e00347268087093a004a01ac07900e2011c024855922610066057800b002e011478c849b0355002e00580de802703bc03c8e5280173db40579391015e4cb401b849903de03bc00582930346030a005c0af01de07bc01480190756000401b849907f21fa4800800b00264e043f58789287a08d2009c0af01de07bc01483ed01d616f49c580c70c3d000600083cd07960f240099343249e0fb2000c4950002124a013c00d01de009c01a8221007600fc014805102ba01e40cb8e3c80a300ec0138035007e001c11080ef00521e04006804500f249a40cb806700a2069402a8e4917c9019e10f80431c8615845ee805517c61b243548be480ab03c464640519c8a010e0b080f1014900fe81880268077009c2b484fd004d00d601380ef01c9009e077803e801b03bc013803f008a00340778149006a1da40c440359e2a009c077800d029200a40228034801b00342ac8027001a157403a400d804e010c01d800d231601d2006c04300a2010c81d80a322f20ef4108800d0076009c83e807480a300ec1de821122f2009c07781df025d010e0778027038e016c069802b1232018201fc007038d00ee81d80a3077a084402d8672804f03bc05980e50441008e265853d1205007e2df8244803b292c0448a4c802711bc0008436801f010403d4001a2ca)) (q (ReplayFast.packedGroup 5 0x4cc45588af1df900ce07383f700c5008e022815d02c22f740118b5122ca1d945ad40118076002c0178731004a00840158009008a00cc01c80112322053a019c03f006500ee012803f007600a4899803f00760054010802b0026011402191650142022446c404382e6022404a8db4807700840158013008a05740b0803b0022012c5ee4011805e004c004802100561cc400880e7023206640474011805e008400587310e6e00940038013008a00448cc86151f020e6c286808d03163d6a01dc02100560574012860b0026011405b8bdc8073009c2868fa5032a3c0a013cfad032a3c1a00ac00b004a00fc0138015006744cc01440158042004c0158025005e009c0198007008a0052019c7370012001c0098021008a048c0ca80fd01ce02341cd9198802b00ac0b080370a6e00542168d9d1b362e5426585991195009e010802b000e004c0228537006605745ee8b530252009a019c02f0e621cdc01280210056001c009803f008a14dc02b8ba31ba6376c1af81e3011204a49a987971022139402e92390272093c83d402f801200b600980c4804f05745ee8b531836132c2cd935301123eda012c0210026009c03c8027007e00948da8037005d00967ae8041004e3d4400480070026008402280c51dda46c4016813300920092016c06500d1009e0138009012e019410a803a804f004c00480970e6e049c3a58f7a804b0fdc07e401d81263cba007c039007a0122004c021001200cc01e807c8013004c02280530869000e21f815d0005001e009803f008a010c013800712a600243a08169000a48d4041400992a60094279900b21ee00240408050800f009c007802d003a004c003806a804f010c007802d003a008401f80bb0026011442791b70016093a003c04300f6001c007802d003a50ac010803f0176004c0228029009e22cc01391b7049e006c87b926c809f004c01f8043001e00b400e80210176011493480b1029e46da021c07b000e003c016801d2856008401f80bb0026011402180970e62284401491b7009e006c9348414809f3cac0a18e408087003c016801d004202ec0219105236d010e00980450a3e003c016801d004200fc05d91b7007a453c88b8741008649a402f82e68087053c85783b928b900b60098070803b0084009801d00f6010403c401d804201bc009803f008a019403d801d0082053c03b8025006a00dc0c492030776026c023806d0959007601f802112860d140c4401b82ba010a000c03f0001005e0338f0a8003008405d80450036005c027802d00920184010805506f600a423883770a0a000400e8e38805b006c022802c80ab011400d802d008a) (q (ReplayFast.packedGroup 4 0x40299088800b01fc0b186e280033bb400180070e6a1cf4009803f008a00143718041005200040088f81003a064c0474005808a004c836800c8007001c39e8013007e008402280150006001491a810f042e00242db4005802600fc002844d00a616da001c0150016001c39e8013008a008c04b923520da003c01a80370026001c39e8097007a005c022851f0e761cd401f80210f160074001838106f6284400d88aa80070064001949f2561007600e8e4080470054003873d002601140b180c4803303b43b680fc802b001c39d8f7b0e963dfa008c08312a5002e01080ba800f014c0034009809a0064a478046800f00240038013007e0084022802b0016008c008800d002a00943fc804d01b243dc8948f5d032a3bac0ca8f81067610b4013809f1ef9009e7789123008201d2012c0990332394a001c0030fed008e009800b08d20002008c011001a0056009803f0016213c236802100560114018824f236d0046004801300d6004c005803f009a43dc3fc80591e523ccc7918f371e760ce404f400b804a3c540178731004a00840158009002600fc0228537002a002c01d8011004600a4020803300b600e41af8073004e093c89440278752009c021819507ee3bea021cf8d0f1e0cfc6da40398026002401f8029006600840228e4b08e6) (ReplayFast.packedGroup 1 0x7c001803f00260004003873d000a043c03f804d01150016003873d005a000600580450026001c39e8003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30707 : (runProg 6 (evenMask 217) (s30707,get4 s30707 0) p30707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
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
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h40 h62 h64 h80 h84 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have good : Claims4 f s30707 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4659,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1654 u128 128),Z5237,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2514 113),Z5785,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3990,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1145,Z4855,Z1145,Z1145⟩,⟨Z1871,(R (R Z5352 u20 20) u84 84),Z1871,Z1871⟩,⟨Z2757,(R (R Z6893 u40 40) u104 104),Z2757,Z2757⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4188,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1309,Z4975,Z1309,Z1309⟩,⟨Z2184,Z5469,Z2184,Z2184⟩,⟨(R u124 Z2986 124),Z7246,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z557,Z4431,Z557,Z557⟩,⟨(R u124 Z1452 124),Z5106,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2313 109),Z5619,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3357,(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3724,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,Z4720,Z936,Z936⟩,⟨Z1736,Z5263,Z1736,Z1736⟩,⟨(R u113 Z2551 113),Z5849,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z281,Z4071,Z281,Z281⟩,⟨Z1186,Z4911,Z1186,Z1186⟩,⟨Z1967,(R (R Z5376 u20 20) u84 84),Z1967,Z1967⟩,⟨(R Z2808 u39 39),(R (R Z6974 u40 40) u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z455 u77 77),Z4235,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1353,Z5006,Z1353,Z1353⟩,⟨Z2223,Z5510,Z2223,Z2223⟩,⟨(R u124 Z3035 124),Z7321,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z580,Z4486,Z580,Z580⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5141,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2338 45),Z5658,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3462,Z7674,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z87,Z3793,Z87,Z87⟩,⟨(R u93 Z1076 93),Z4783,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1796 103),Z5299,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2605 113),(R (R Z6771 u40 40) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z297,Z4107,Z297,Z297⟩,⟨Z1215,Z4933,Z1215,Z1215⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5408 u20 20) u84 84),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2833 103),(R (R Z7070 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z500,(R (R Z4288 u20 20) u84 84),Z500,Z500⟩,⟨Z1381,Z5041,Z1381,Z1381⟩,⟨Z2249,Z5538,Z2249,Z2249⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7399 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z611,Z4527,Z611,Z611⟩,⟨(R u93 Z1532 93),Z5177,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),Z5701,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3536,(R (R Z7741 u40 40) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z159,Z3866,Z159,Z159⟩,⟨Z1120,Z4812,Z1120,Z1120⟩,⟨(R Z1840 u40 40),(R (R Z5329 u20 20) u84 84),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u124 Z2671 124),Z6822,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u103 Z341 103),Z4148,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1251,Z4955,Z1251,Z1251⟩,⟨Z2158,Z5444,Z2158,Z2158⟩,⟨(R (R Z2891 u104 104) u128 128),Z7185,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨Z522,Z4347,Z522,Z522⟩,⟨Z1411,(R (R Z5076 u20 20) u84 84),Z1411,Z1411⟩,⟨(R u124 Z2280 124),Z5576,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R Z7439 u16 16) u80 80),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4563,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5203 u20 20) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),Z5737,(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩,⟨Z3591,(R (R Z7803 u40 40) u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4675,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5246,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2518 113),Z5801,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z4027,Z247,Z247⟩,⟨Z1149,Z4867,Z1149,Z1149⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5357 u20 20) u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2772,(R (R Z6932 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z391,Z4203,Z391,Z391⟩,⟨Z1316,Z4982,Z1316,Z1316⟩,⟨Z2188,Z5476,Z2188,Z2188⟩,⟨Z2999,(R (R Z7257 u40 40) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z561,Z4448,Z561,Z561⟩,⟨(R u29 Z1469 29),Z5116,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z5632,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3397,Z7547,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z979,Z4741,Z979,Z979⟩,⟨Z1752,Z5271,Z1752,Z1752⟩,⟨(R u113 Z2555 113),Z5865,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z285,Z4079,Z285,Z285⟩,⟨Z1195,Z4917,Z1195,Z1195⟩,⟨(R Z1972 u104 104),(R (R Z5383 u20 20) u84 84),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2818,(R (R Z7001 u40 40) u104 104),Z2818,Z2818⟩⟩,⟨⟨Z472,Z4251,Z472,Z472⟩,⟨Z1357,Z5014,Z1357,Z1357⟩,⟨Z2235,Z5520,Z2235,Z2235⟩,⟨Z3051,(R (R Z7345 u40 40) u104 104),Z3051,Z3051⟩⟩,⟨⟨(R Z587 u16 16),Z4492,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1503 29),Z5147,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2359 109),Z5667,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3467,Z7692,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1091,(R (R Z4788 u20 20) u84 84),Z1091,Z1091⟩,⟨(R u103 Z1808 103),Z5309,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),Z6777,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z308,Z4120,Z308,Z308⟩,⟨Z1229,(R (R Z4939 u20 20) u84 84),Z1229,Z1229⟩,⟨Z2083,Z5422,Z2083,Z2083⟩,⟨(R u64 Z2845 64),(R (R Z7079 u16 16) u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z504,(R (R Z4294 u20 20) u84 84),Z504,Z504⟩,⟨Z1385,Z5047,Z1385,Z1385⟩,⟨Z2257,Z5546,Z2257,Z2257⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7412 u16 16) u80 80),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z615,Z4532,Z615,Z615⟩,⟨(R u29 Z1554 29),Z5183,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5711,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3553,(R (R Z7746 u40 40) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z176,Z3875,Z176,Z176⟩,⟨Z1125,Z4825,Z1125,Z1125⟩,⟨Z1852,(R (R Z5335 u20 20) u84 84),Z1852,Z1852⟩,⟨(R u113 Z2708 113),(R (R Z6840 u40 40) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4162,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1255 29),Z4960,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2162,Z5450,Z2162,Z2162⟩,⟨(R u113 Z2927 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z542,Z4370,Z542,Z542⟩,⟨Z1416,(R (R Z5081 u20 20) u84 84),Z1416,Z1416⟩,⟨(R u124 Z2285 124),Z5587,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u64 Z3274 64),(R (R Z7446 u16 16) u80 80),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4576,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1592 93),Z5213,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2491 49),Z5743,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z907 u20 20),Z4694,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5252,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z5807,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z261,Z4049,Z261,Z261⟩,⟨Z1160,Z4897,Z1160,Z1160⟩,⟨Z1943,(R (R Z5363 u20 20) u84 84),Z1943,Z1943⟩,⟨(R Z2781 u126 126),(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4212,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1323,Z4991,Z1323,Z1323⟩,⟨Z2211,Z5490,Z2211,Z2211⟩,⟨(R u124 Z3026 124),(R (R Z7295 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z565,Z4456,Z565,Z565⟩,⟨(R u29 Z1477 29),Z5122,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),Z5642,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3434,(R (R Z7607 u40 40) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z985 u84 84),(R (R Z4752 u20 20) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1756,Z5280,Z1756,Z1756⟩,⟨Z2574,(R (R Z6733 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z289,Z4094,Z289,Z289⟩,⟨Z1199,Z4923,Z1199,Z1199⟩,⟨(R Z1976 u104 104),(R (R Z5389 u20 20) u84 84),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2822,(R (R Z7011 u40 40) u104 104),Z2822,Z2822⟩⟩,⟨⟨Z488,(R (R Z4262 u20 20) u84 84),Z488,Z488⟩,⟨Z1362,Z5020,Z1362,Z1362⟩,⟨Z2239,Z5527,Z2239,Z2239⟩,⟨(R u124 Z3086 124),(R (R Z7370 u40 40) u104 104),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z593,Z4511,Z593,Z593⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5158,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2381 u126 126),Z5676,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3493,Z7702,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1107,(R (R Z4794 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1820,(R (R Z5317 u20 20) u84 84),Z1820,Z1820⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6783 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z329,(R (R Z4128 u20 20) u84 84),Z329,Z329⟩,⟨Z1236,(R (R Z4943 u20 20) u84 84),Z1236,Z1236⟩,⟨(R u109 Z2116 109),Z5430,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2858 64),Z7111,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z509,(R (R Z4300 u20 20) u84 84),Z509,Z509⟩,⟨Z1396,Z5061,Z1396,Z1396⟩,⟨Z2272,Z5554,Z2272,Z2272⟩,⟨Z3211,(R (R (R (R Z7426 u16 16) u40 40) u80 80) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4538,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5194 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5718,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3570,(R (R Z7770 u40 40) u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3879,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1134,Z4834,Z1134,Z1134⟩,⟨Z1859,(R (R Z5341 u20 20) u84 84),Z1859,Z1859⟩,⟨(R u113 Z2720 113),Z6851,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z354,Z4167,Z354,Z354⟩,⟨(R u93 Z1281 93),Z4966,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,Z5457,Z2171,Z2171⟩,⟨(R Z2942 u125 125),(R (R Z7196 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z546,Z4402,Z546,Z546⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5087 u20 20) u84 84),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2290,Z5599,Z2290,Z2290⟩,⟨(R u64 (R Z3289 u60 60) 64),(R (R Z7454 u16 16) u80 80),(R u64 (R Z3289 u60 60) 64),(R u64 (R Z3289 u60 60) 64)⟩⟩,⟨⟨(R Z750 u13 13),Z4599,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1604,Z5218,Z1604,Z1604⟩,⟨(R u113 Z2506 113),Z5756,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z930 u84 84),Z4707,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5258,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),Z5839,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z267,Z4055,Z267,Z267⟩,⟨Z1170,Z4906,Z1170,Z1170⟩,⟨(R Z1948 u40 40),(R (R Z5368 u20 20) u84 84),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2786 u126 126),(R (R Z6943 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4227,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1336,Z5001,Z1336,Z1336⟩,⟨Z2215,Z5498,Z2215,Z2215⟩,⟨(R u124 Z3031 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z573,Z4471,Z573,Z573⟩,⟨(R u93 Z1486 93),Z5133,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),Z5653,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3455,(R (R Z7644 u40 40) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),Z4767,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1762,Z5293,Z1762,Z1762⟩,⟨(R u49 Z2588 49),(R (R Z6756 u40 40) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z293,Z4102,Z293,Z293⟩,⟨Z1205,Z4928,Z1205,Z1205⟩,⟨(R u103 Z2021 103),(R (R Z5402 u20 20) u84 84),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2829 103),Z7056,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z496,(R (R Z4276 u20 20) u84 84),Z496,Z496⟩,⟨Z1369,Z5025,Z1369,Z1369⟩,⟨Z2243,Z5533,Z2243,Z2243⟩,⟨(R u124 Z3093 124),(R (R Z7374 u40 40) u104 104),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z600,Z4518,Z600,Z600⟩,⟨(R u93 Z1527 93),Z5164,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z5693,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3527,(R (R Z7709 u40 40) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3853,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1116,Z4800,Z1116,Z1116⟩,⟨Z1832,(R (R Z5322 u20 20) u84 84),Z1832,Z1832⟩,⟨Z2660,(R (R Z6790 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z334,Z4143,Z334,Z334⟩,⟨Z1243,(R (R Z4948 u20 20) u84 84),Z1243,Z1243⟩,⟨Z2133,Z5438,Z2133,Z2133⟩,⟨Z2879,Z7175,Z2879,Z2879⟩⟩,⟨⟨Z515,Z4326,Z515,Z515⟩,⟨Z1407,Z5069,Z1407,Z1407⟩,⟨(R u124 Z2276 124),Z5568,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7431 u16 16) u80 80),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z696 u13 13),Z4551,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1568 29),(R (R Z5198 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5724,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3578,Z7777,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z3885,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1140,Z4845,Z1140,Z1140⟩,⟨(R Z1867 u104 104),(R (R Z5346 u20 20) u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u62 Z2749 62),(R (R Z6861 u40 40) u104 104),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z374 u16 16),Z4174,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1293 93),Z4970,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2179,Z5463,Z2179,Z2179⟩,⟨(R u62 Z2965 62),Z7216,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z551,Z4422,Z551,Z551⟩,⟨Z1445,Z5097,Z1445,Z1445⟩,⟨(R u45 Z2302 45),Z5604,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3328,(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4619,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1627 u16 16),Z5230,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2510 113),Z5773,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4670,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5241,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),Z5796,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4003,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,Z4858,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5353 u20 20) u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2763,Z6894,Z2763,Z2763⟩⟩,⟨⟨Z380,(R (R Z4190 u20 20) u84 84),Z380,Z380⟩,⟨Z1310,Z4978,Z1310,Z1310⟩,⟨Z2185,Z5472,Z2185,Z2185⟩,⟨(R u124 Z2987 124),Z7248,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z558,Z4442,Z558,Z558⟩,⟨(R u124 Z1455 124),Z5110,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),Z5620,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3392,(R (R Z7468 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨Z953,Z4733,Z953,Z953⟩,⟨Z1749,Z5264,Z1749,Z1749⟩,⟨(R u113 Z2552 113),Z5853,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z282,Z4074,Z282,Z282⟩,⟨Z1190,Z4912,Z1190,Z1190⟩,⟨Z1968,(R (R Z5377 u20 20) u84 84),Z1968,Z1968⟩,⟨Z2815,Z6975,Z2815,Z2815⟩⟩,⟨⟨Z459,Z4236,Z459,Z459⟩,⟨Z1354,Z5007,Z1354,Z1354⟩,⟨Z2224,Z5511,Z2224,Z2224⟩,⟨Z3038,(R (R Z7324 u40 40) u104 104),Z3038,Z3038⟩⟩,⟨⟨Z581,Z4487,Z581,Z581⟩,⟨Z1500,Z5142,Z1500,Z1500⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5659,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3463,Z7678,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),(R (R Z4784 u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1798 103),Z5302,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2612 113),Z6772,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z298,Z4108,Z298,Z298⟩,⟨Z1216,Z4936,Z1216,Z1216⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5411 u20 20) u84 84),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2835,(R (R Z7071 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z501,(R (R Z4290 u20 20) u84 84),Z501,Z501⟩,⟨Z1382,Z5042,Z1382,Z1382⟩,⟨Z2251,Z5541,Z2251,Z2251⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z612 u80 80),Z4528,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1534 93),Z5178,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5704,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3538,(R (R Z7742 u40 40) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3868,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1121,Z4815,Z1121,Z1121⟩,⟨Z1846,(R (R Z5331 u20 20) u84 84),Z1846,Z1846⟩,⟨(R Z2677 u84 84),(R (R Z6831 u40 40) u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u103 Z342 103),Z4151,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1252 u84 84),Z4956,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2159,Z5447,Z2159,Z2159⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R Z7188 u16 16) u80 80),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨Z531,Z4351,Z531,Z531⟩,⟨Z1412,(R (R Z5077 u20 20) u84 84),Z1412,Z1412⟩,⟨(R u124 Z2282 124),Z5577,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z7440 u16 16) u80 80),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4564,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z5204 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),Z5738,(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩,⟨Z3594,(R (R Z7808 u40 40) u104 104),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3679,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,Z4676,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5247,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z5802,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z249,Z4030,Z249,Z249⟩,⟨Z1154,Z4875,Z1154,Z1154⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5358 u20 20) u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2773,(R (R Z6933 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R Z400 u80 80),Z4207,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1317,Z4986,Z1317,Z1317⟩,⟨Z2189,Z5480,Z2189,Z2189⟩,⟨Z3017,(R (R Z7266 u40 40) u104 104),Z3017,Z3017⟩⟩,⟨⟨Z562,Z4449,Z562,Z562⟩,⟨(R u29 Z1470 29),Z5117,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),Z5633,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3399,Z7549,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z980,Z4742,Z980,Z980⟩,⟨Z1753,Z5273,Z1753,Z1753⟩,⟨(R u113 Z2556 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z286,Z4080,Z286,Z286⟩,⟨Z1196,Z4920,Z1196,Z1196⟩,⟨(R Z1973 u104 104),(R (R Z5384 u20 20) u84 84),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2819 103),Z7004,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z475,(R (R Z4254 u20 20) u84 84),Z475,Z475⟩,⟨Z1358,Z5015,Z1358,Z1358⟩,⟨Z2236,Z5521,Z2236,Z2236⟩,⟨(R u124 Z3080 124),(R (R Z7354 u40 40) u104 104),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4494,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5150,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2360 109),Z5671,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3488,Z7694,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3818,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,(R (R Z4790 u20 20) u84 84),Z1095,Z1095⟩,⟨(R u103 Z1809 103),(R (R Z5313 u20 20) u84 84),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z314,Z4122,Z314,Z314⟩,⟨Z1230,(R (R Z4940 u20 20) u84 84),Z1230,Z1230⟩,⟨(R u45 Z2084 45),Z5425,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2849 64),(R (R Z7080 u16 16) u80 80),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z506,(R (R Z4295 u20 20) u84 84),Z506,Z506⟩,⟨Z1386,Z5050,Z1386,Z1386⟩,⟨Z2260,Z5547,Z2260,Z2260⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4534,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1555 29),Z5186,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),Z5712,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3563,Z7749,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z178,Z3876,Z178,Z178⟩,⟨Z1127,Z4827,Z1127,Z1127⟩,⟨Z1853,(R (R Z5336 u20 20) u84 84),Z1853,Z1853⟩,⟨(R u113 Z2713 113),Z6841,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4163,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1266 29),Z4961,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2164,Z5453,Z2164,Z2164⟩,⟨(R u113 Z2933 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z543,Z4376,Z543,Z543⟩,⟨Z1419,(R (R Z5082 u20 20) u84 84),Z1419,Z1419⟩,⟨Z2286,Z5593,Z2286,Z2286⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z7448 u16 16) u80 80),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4587,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z5215,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2492 49),Z5746,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,Z4695,Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5253,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z5810,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z262,Z4050,Z262,Z262⟩,⟨Z1161,Z4900,Z1161,Z1161⟩,⟨(R Z1945 u40 40),(R (R Z5364 u20 20) u84 84),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2782 u126 126),(R (R Z6940 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4215,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1327,Z4996,Z1327,Z1327⟩,⟨Z2212,Z5493,Z2212,Z2212⟩,⟨(R u124 Z3028 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z567,Z4466,Z567,Z567⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5123,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2331 45),Z5643,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3451,(R (R Z7609 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z986 u84 84),Z4754,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1759,Z5281,Z1759,Z1759⟩,⟨(R u49 Z2578 49),Z6741,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z290,Z4095,Z290,Z290⟩,⟨Z1201,Z4924,Z1201,Z1201⟩,⟨(R u103 Z2015 103),(R (R Z5397 u20 20) u84 84),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2823 103),Z7022,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z489,(R (R Z4266 u20 20) u84 84),Z489,Z489⟩,⟨Z1363,Z5022,Z1363,Z1363⟩,⟨Z2240,Z5528,Z2240,Z2240⟩,⟨(R u124 Z3087 124),(R (R Z7371 u40 40) u104 104),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z594,Z4514,Z594,Z594⟩,⟨(R u29 Z1508 29),Z5159,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,Z5679,Z2382,Z2382⟩,⟨Z3495,(R (R Z7705 u40 40) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1108,(R (R Z4795 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1821,(R (R Z5318 u20 20) u84 84),Z1821,Z1821⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z330 103),Z4131,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1237,(R (R Z4945 u20 20) u84 84),Z1237,Z1237⟩,⟨(R u109 Z2121 109),Z5432,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,(R (R Z7129 u40 40) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z510,(R (R Z4310 u20 20) u84 84),Z510,Z510⟩,⟨Z1400,Z5062,Z1400,Z1400⟩,⟨Z2273,Z5558,Z2273,Z2273⟩,⟨(R u64 Z3216 64),(R (R Z7427 u16 16) u80 80),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4539,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5195 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),Z5719,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3572,(R (R Z7771 u40 40) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z189,Z3880,Z189,Z189⟩,⟨Z1135,Z4837,Z1135,Z1135⟩,⟨Z1864,(R (R Z5342 u20 20) u84 84),Z1864,Z1864⟩,⟨(R Z2731 u125 125),(R (R Z6856 u40 40) u104 104),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z356,Z4170,Z356,Z356⟩,⟨(R u93 Z1286 93),Z4967,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2176,Z5458,Z2176,Z2176⟩,⟨Z2946,(R (R Z7197 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z547,Z4403,Z547,Z547⟩,⟨Z1440,Z5088,Z1440,Z1440⟩,⟨(R u45 Z2297 45),Z5601,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3318,(R (R Z7456 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4602,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1606,Z5221,Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z5760,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z931 u84 84),Z4708,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1712,Z5259,Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z5842,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z275,(R (R Z4058 u20 20) u84 84),Z275,Z275⟩,⟨Z1172,Z4907,Z1172,Z1172⟩,⟨Z1949,(R (R Z5369 u20 20) u84 84),Z1949,Z1949⟩,⟨Z2787,(R (R Z6944 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),Z4231,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,Z5002,Z1341,Z1341⟩,⟨Z2217,Z5499,Z2217,Z2217⟩,⟨(R u124 Z3032 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z574,Z4472,Z574,Z574⟩,⟨(R u93 Z1489 93),Z5137,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5654,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3456,(R (R Z7652 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1056 29),(R (R Z4768 u20 20) u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1763,Z5294,Z1763,Z1763⟩,⟨(R u113 Z2602 113),Z6761,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z294,Z4103,Z294,Z294⟩,⟨Z1209,Z4930,Z1209,Z1209⟩,⟨(R u103 Z2022 103),(R (R Z5403 u20 20) u84 84),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2830 103),Z7057,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z497,(R (R Z4278 u20 20) u84 84),Z497,Z497⟩,⟨Z1370,Z5028,Z1370,Z1370⟩,⟨Z2244,Z5535,Z2244,Z2244⟩,⟨(R u124 Z3094 124),(R (R Z7375 u40 40) u104 104),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z605,Z4519,Z605,Z605⟩,⟨(R u93 Z1528 93),Z5172,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),Z5694,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3528,Z7713,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨Z1117,Z4802,Z1117,Z1117⟩,⟨Z1833,(R (R Z5323 u20 20) u84 84),Z1833,Z1833⟩,⟨(R u124 Z2662 124),Z6811,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u103 Z335 103),Z4144,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1247,(R (R Z4951 u20 20) u84 84),Z1247,Z1247⟩,⟨Z2136,Z5439,Z2136,Z2136⟩,⟨(R (R Z2887 u104 104) u128 128),Z7177,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z518,Z4327,Z518,Z518⟩,⟨Z1408,Z5072,Z1408,Z1408⟩,⟨Z2277,Z5571,Z2277,Z2277⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7435 u16 16) u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z714,Z4552,Z714,Z714⟩,⟨(R u29 Z1569 29),(R (R Z5199 u20 20) u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z5732,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3579,(R (R Z7797 u40 40) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z193 u84 84),Z3890,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1142,Z4848,Z1142,Z1142⟩,⟨Z1868,(R (R Z5347 u20 20) u84 84),Z1868,Z1868⟩,⟨Z2750,Z6864,Z2750,Z2750⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4175,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u93 Z1299 93),Z4972,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2180,Z5466,Z2180,Z2180⟩,⟨(R Z2970 u60 60),Z7228,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z554,Z4423,Z554,Z554⟩,⟨(R u124 Z1446 124),Z5098,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2303 45),Z5607,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3333,(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z776 u77 77),Z4620,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1637,Z5231,Z1637,Z1637⟩,⟨(R u113 Z2511 113),Z5775,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3674,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4671,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5242,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2516 113),Z5797,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4006,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1147,Z4861,Z1147,Z1147⟩,⟨(R u109 Z1905 109),(R (R Z5354 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,(R (R Z6902 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z382,Z4195,Z382,Z382⟩,⟨Z1311,Z4980,Z1311,Z1311⟩,⟨Z2186,Z5474,Z2186,Z2186⟩,⟨(R u124 Z2988 124),(R (R Z7249 u40 40) u104 104),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z559,Z4443,Z559,Z559⟩,⟨(R u124 Z1458 124),Z5111,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2315 109),Z5621,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3393,(R (R Z7474 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z954,(R (R Z4735 u20 20) u84 84),Z954,Z954⟩,⟨Z1750,Z5267,Z1750,Z1750⟩,⟨(R u113 Z2553 113),Z5856,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z283,Z4075,Z283,Z283⟩,⟨Z1193,Z4915,Z1193,Z1193⟩,⟨Z1969,(R (R Z5378 u20 20) u84 84),Z1969,Z1969⟩,⟨(R u103 Z2816 103),(R (R Z6984 u40 40) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z465,Z4239,Z465,Z465⟩,⟨Z1355,Z5008,Z1355,Z1355⟩,⟨Z2229,Z5516,Z2229,Z2229⟩,⟨Z3043,Z7328,Z3043,Z3043⟩⟩,⟨⟨Z585,Z4488,Z585,Z585⟩,⟨(R u29 Z1501 29),Z5143,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),Z5662,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3464,Z7688,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R (R Z4785 u20 20) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1799,Z5303,Z1799,Z1799⟩,⟨(R u113 Z2613 113),Z6773,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z299,Z4118,Z299,Z299⟩,⟨Z1217,(R (R Z4937 u20 20) u84 84),Z1217,Z1217⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5414 u20 20) u84 84),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2840,(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z502,(R (R Z4291 u20 20) u84 84),Z502,Z502⟩,⟨Z1383,Z5043,Z1383,Z1383⟩,⟨Z2253,Z5544,Z2253,Z2253⟩,⟨(R u124 Z3102 124),(R (R Z7404 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4530,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1552 u126 126),Z5179,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2411 109),Z5708,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3540,(R (R Z7743 u40 40) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z172,Z3873,Z172,Z172⟩,⟨Z1122,Z4821,Z1122,Z1122⟩,⟨Z1847,(R (R Z5333 u20 20) u84 84),Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z6834,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z343,Z4152,Z343,Z343⟩,⟨(R Z1253 u84 84),Z4957,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2160,Z5448,Z2160,Z2160⟩,⟨(R u49 Z2902 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z539,Z4356,Z539,Z539⟩,⟨Z1413,(R (R Z5078 u20 20) u84 84),Z1413,Z1413⟩,⟨Z2283,Z5580,Z2283,Z2283⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R Z7444 u16 16) u80 80),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z722 u77 77),Z4568,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1590 93),(R (R Z5207 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),Z5739,(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩,⟨Z3595,Z7824,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z901,Z4679,Z901,Z901⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5248,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z5803,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z258,Z4031,Z258,Z258⟩,⟨Z1155,Z4888,Z1155,Z1155⟩,⟨Z1924,(R (R Z5359 u20 20) u84 84),Z1924,Z1924⟩,⟨Z2776,(R (R Z6934 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4210,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1321,Z4987,Z1321,Z1321⟩,⟨Z2209,Z5488,Z2209,Z2209⟩,⟨Z3018,Z7275,Z3018,Z3018⟩⟩,⟨⟨Z563,Z4451,Z563,Z563⟩,⟨(R u29 Z1473 29),Z5118,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z5638,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3432,Z7578,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z983 u84 84),Z4747,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1754,Z5276,Z1754,Z1754⟩,⟨(R u113 Z2557 113),(R (R Z6723 u40 40) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z287,Z4083,Z287,Z287⟩,⟨Z1197,(R (R Z4921 u20 20) u84 84),Z1197,Z1197⟩,⟨(R Z1974 u104 104),(R (R Z5385 u20 20) u84 84),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2820,(R (R Z7009 u40 40) u104 104),Z2820,Z2820⟩⟩,⟨⟨Z478,(R (R Z4256 u20 20) u84 84),Z478,Z478⟩,⟨Z1359,Z5016,Z1359,Z1359⟩,⟨Z2237,Z5522,Z2237,Z2237⟩,⟨(R u124 Z3081 124),Z7357,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4495,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1505 29),Z5152,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z5674,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3489,Z7695,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3821,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1098,(R (R Z4792 u20 20) u84 84),Z1098,Z1098⟩,⟨Z1815,(R (R Z5315 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u113 Z2617 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z317,Z4123,Z317,Z317⟩,⟨Z1231,(R (R Z4941 u20 20) u84 84),Z1231,Z1231⟩,⟨(R u109 Z2110 109),Z5426,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2851 64),Z7096,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z507,(R (R Z4296 u20 20) u84 84),Z507,Z507⟩,⟨Z1394,Z5053,Z1394,Z1394⟩,⟨Z2269,Z5550,Z2269,Z2269⟩,⟨(R u64 (R u62 Z3173 62) 64),(R (R Z7416 u16 16) u80 80),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨(R Z617 u80 80),Z4535,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1556 29),Z5189,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z5713,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3566,Z7751,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z182,Z3877,Z182,Z182⟩,⟨Z1128,Z4829,Z1128,Z1128⟩,⟨Z1854,(R (R Z5339 u20 20) u84 84),Z1854,Z1854⟩,⟨(R u113 Z2714 113),Z6843,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z347,Z4164,Z347,Z347⟩,⟨(R u29 Z1267 29),Z4962,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2165,Z5454,Z2165,Z2165⟩,⟨(R u113 Z2934 113),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z544,Z4378,Z544,Z544⟩,⟨Z1425,(R (R Z5083 u20 20) u84 84),Z1425,Z1425⟩,⟨(R u124 Z2287 124),Z5597,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R (R Z7450 u16 16) u80 80),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4588,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1594 93),Z5216,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2499 49),Z5749,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z927,Z4696,Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5254,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),Z5813,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z263,Z4051,Z263,Z263⟩,⟨Z1167,Z4904,Z1167,Z1167⟩,⟨(R Z1946 u40 40),(R (R Z5366 u20 20) u84 84),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2784 u126 126),(R (R Z6941 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4219,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1328,Z4997,Z1328,Z1328⟩,⟨Z2213,Z5494,Z2213,Z2213⟩,⟨(R u124 Z3029 124),(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z568,Z4467,Z568,Z568⟩,⟨(R u93 Z1484 93),Z5127,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5646,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3452,Z7613,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z988,Z4755,Z988,Z988⟩,⟨Z1760,Z5284,Z1760,Z1760⟩,⟨(R u49 Z2579 49),Z6748,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z291,Z4098,Z291,Z291⟩,⟨Z1203,Z4926,Z1203,Z1203⟩,⟨(R u103 Z2016 103),(R (R Z5398 u20 20) u84 84),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2827 103),(R (R Z7053 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z491,(R (R Z4270 u20 20) u84 84),Z491,Z491⟩,⟨Z1366,Z5023,Z1366,Z1366⟩,⟨Z2241,Z5531,Z2241,Z2241⟩,⟨(R u124 Z3088 124),(R (R Z7372 u40 40) u104 104),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z595,Z4515,Z595,Z595⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5160,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2383 45),Z5687,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3496,(R (R Z7706 u40 40) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3842,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1111,(R (R Z4798 u20 20) u84 84),Z1111,Z1111⟩,⟨Z1822,(R (R Z5320 u20 20) u84 84),Z1822,Z1822⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z6786 u16 16) u80 80),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z331,Z4138,Z331,Z331⟩,⟨Z1241,(R (R Z4946 u20 20) u84 84),Z1241,Z1241⟩,⟨(R u109 Z2122 109),Z5433,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2870,(R (R Z7145 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨Z511,(R (R Z4311 u20 20) u84 84),Z511,Z511⟩,⟨Z1402,Z5067,Z1402,Z1402⟩,⟨(R u124 Z2274 124),Z5566,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3237 u61 61),(R (R Z7428 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4540,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5196 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,Z5720,Z2435,Z2435⟩,⟨Z3574,(R (R Z7773 u40 40) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3881,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1137,Z4838,Z1137,Z1137⟩,⟨(R Z1865 u104 104),(R (R Z5343 u20 20) u84 84),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2734,(R (R Z6857 u40 40) u104 104),Z2734,Z2734⟩⟩,⟨⟨Z359,Z4171,Z359,Z359⟩,⟨(R u93 Z1287 93),Z4968,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2177,Z5459,Z2177,Z2177⟩,⟨(R u62 Z2953 62),(R (R Z7198 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z548,Z4404,Z548,Z548⟩,⟨Z1442,Z5093,Z1442,Z1442⟩,⟨(R u45 Z2298 45),Z5602,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3325,(R (R Z7458 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4603,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u64 Z1613 64),Z5224,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u113 Z2508 113),Z5768,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z932 u84 84),Z4718,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1723,Z5261,Z1723,Z1723⟩,⟨(R u113 Z2549 113),Z5843,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z276,Z4066,Z276,Z276⟩,⟨Z1173,Z4909,Z1173,Z1173⟩,⟨(R Z1950 u40 40),(R (R Z5372 u20 20) u84 84),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2802,Z6954,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z446 65),Z4232,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1345,Z5003,Z1345,Z1345⟩,⟨Z2219,Z5502,Z2219,Z2219⟩,⟨(R u124 Z3033 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z575,Z4475,Z575,Z575⟩,⟨(R u93 Z1490 93),Z5138,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),Z5656,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3458,(R (R Z7660 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1057 29),Z4772,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1765,Z5297,Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z295,Z4104,Z295,Z295⟩,⟨Z1210,Z4931,Z1210,Z1210⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5404 u20 20) u84 84),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2831,Z7064,Z2831,Z2831⟩⟩,⟨⟨Z498,(R (R Z4280 u20 20) u84 84),Z498,Z498⟩,⟨Z1374,Z5037,Z1374,Z1374⟩,⟨Z2246,Z5536,Z2246,Z2246⟩,⟨(R u124 Z3098 124),Z7378,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z606,Z4520,Z606,Z606⟩,⟨(R u93 Z1529 93),Z5173,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),Z5697,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3531,Z7715,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z146,Z3855,Z146,Z146⟩,⟨Z1118,Z4808,Z1118,Z1118⟩,⟨Z1834,(R (R Z5326 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u124 Z2665 124),Z6813,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u103 Z336 103),Z4146,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1248 u84 84),Z4952,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2150,Z5442,Z2150,Z2150⟩,⟨(R Z2889 u104 104),(R (R Z7180 u40 40) u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z519,Z4332,Z519,Z519⟩,⟨Z1409,(R (R Z5073 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u124 Z2278 124),Z5572,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4555,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5201 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z5733,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3582,(R (R Z7798 u40 40) u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3974,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1143,Z4849,Z1143,Z1143⟩,⟨(R Z1869 u104 104),(R (R Z5348 u20 20) u84 84),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u62 Z2752 62),Z6866,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4186,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1304,Z4973,Z1304,Z1304⟩,⟨Z2182,Z5467,Z2182,Z2182⟩,⟨(R u124 Z2975 124),(R (R Z7240 u40 40) u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z555,Z4426,Z555,Z555⟩,⟨(R u124 Z1449 124),Z5101,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2306 45),Z5610,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3337,(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4651,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1643,Z5234,Z1643,Z1643⟩,⟨(R u113 Z2512 113),Z5778,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4672,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5243,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2517 113),Z5798,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z244 u77 77),Z4008,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1148,Z4864,Z1148,Z1148⟩,⟨(R u109 Z1906 109),(R (R Z5356 u20 20) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,(R (R Z6917 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z385,Z4202,Z385,Z385⟩,⟨Z1315,Z4981,Z1315,Z1315⟩,⟨Z2187,Z5475,Z2187,Z2187⟩,⟨(R Z2997 u126 126),Z7255,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z560,Z4447,Z560,Z560⟩,⟨(R Z1460 u84 84),Z5114,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2318 109),Z5624,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3395,Z7526,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z960 u20 20),Z4736,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1751,Z5270,Z1751,Z1751⟩,⟨(R u113 Z2554 113),Z5859,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z284,Z4078,Z284,Z284⟩,⟨Z1194,Z4916,Z1194,Z1194⟩,⟨(R Z1971 u104 104),(R (R Z5381 u20 20) u84 84),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2817,Z6996,Z2817,Z2817⟩⟩,⟨⟨Z471,Z4240,Z471,Z471⟩,⟨Z1356,Z5011,Z1356,Z1356⟩,⟨Z2232,Z5517,Z2232,Z2232⟩,⟨Z3044,Z7339,Z3044,Z3044⟩⟩,⟨⟨(R Z586 u16 16),Z4491,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1502 29),Z5144,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z5666,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3465,(R (R Z7689 u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R (R Z4786 u20 20) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1800,Z5306,Z1800,Z1800⟩,⟨(R u113 Z2614 113),Z6774,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z4119,Z300,Z300⟩,⟨Z1221,(R (R Z4938 u20 20) u84 84),Z1221,Z1221⟩,⟨(R u103 Z2029 103),Z5420,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u64 Z2842 64),(R (R Z7075 u16 16) u80 80),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z503,(R (R Z4293 u20 20) u84 84),Z503,Z503⟩,⟨Z1384,Z5046,Z1384,Z1384⟩,⟨Z2255,Z5545,Z2255,Z2255⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7406 u16 16) u80 80),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R Z614 u80 80),Z4531,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1553,Z5182,Z1553,Z1553⟩,⟨(R u109 Z2412 109),Z5710,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3542,(R (R Z7745 u40 40) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z174,Z3874,Z174,Z174⟩,⟨Z1124,Z4822,Z1124,Z1124⟩,⟨Z1848,(R (R Z5334 u20 20) u84 84),Z1848,Z1848⟩,⟨(R u49 Z2687 49),Z6836,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4155,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1254,Z4959,Z1254,Z1254⟩,⟨Z2161,Z5449,Z2161,Z2161⟩,⟨(R u113 Z2921 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z541,Z4367,Z541,Z541⟩,⟨Z1414,(R (R Z5079 u20 20) u84 84),Z1414,Z1414⟩,⟨(R u124 Z2284 124),Z5583,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u64 Z3273 64),(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z724,Z4572,Z724,Z724⟩,⟨(R u93 Z1591 93),Z5211,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),Z5742,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3613,Z7833,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z906 u20 20),Z4691,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5249,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z5806,Z2522,Z2522⟩⟩,⟨⟨Z259,Z4047,Z259,Z259⟩,⟨Z1158,Z4894,Z1158,Z1158⟩,⟨Z1930,(R (R Z5362 u20 20) u84 84),Z1930,Z1930⟩,⟨Z2779,(R (R Z6935 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R Z402 u104 104),Z4211,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1322,Z4990,Z1322,Z1322⟩,⟨Z2210,Z5489,Z2210,Z2210⟩,⟨(R Z3021 u60 60),(R (R Z7294 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z564,Z4455,Z564,Z564⟩,⟨(R u29 Z1474 29),Z5121,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,Z5639,Z2329,Z2329⟩,⟨Z3433,(R (R Z7605 u40 40) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z984 u84 84),Z4750,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1755,Z5279,Z1755,Z1755⟩,⟨(R u113 Z2558 113),Z6724,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z288,Z4087,Z288,Z288⟩,⟨Z1198,Z4922,Z1198,Z1198⟩,⟨Z1975,(R (R Z5386 u20 20) u84 84),Z1975,Z1975⟩,⟨(R u103 Z2821 103),(R (R Z7010 u40 40) u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z486,(R (R Z4258 u20 20) u84 84),Z486,Z486⟩,⟨Z1360,Z5017,Z1360,Z1360⟩,⟨Z2238,Z5526,Z2238,Z2238⟩,⟨(R u124 Z3082 124),(R (R Z7362 u40 40) u104 104),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4499,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1506 29),Z5156,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z5675,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3491,(R (R Z7697 u40 40) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1102,(R (R Z4793 u20 20) u84 84),Z1102,Z1102⟩,⟨Z1818,(R (R Z5316 u20 20) u84 84),Z1818,Z1818⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6782 u16 16) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z328,(R (R Z4126 u20 20) u84 84),Z328,Z328⟩,⟨Z1235,(R (R Z4942 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u109 Z2115 109),Z5427,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2855 64),(R (R Z7110 u40 40) u104 104),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z508,(R (R Z4298 u20 20) u84 84),Z508,Z508⟩,⟨Z1395,(R (R Z5057 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u124 Z2271 124),Z5553,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7423 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z671,Z4536,Z671,Z671⟩,⟨(R u29 Z1557 29),(R (R Z5193 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5716,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3569,Z7760,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z185,Z3878,Z185,Z185⟩,⟨Z1133,Z4833,Z1133,Z1133⟩,⟨Z1858,(R (R Z5340 u20 20) u84 84),Z1858,Z1858⟩,⟨(R u113 Z2719 113),(R (R Z6848 u40 40) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z353,Z4166,Z353,Z353⟩,⟨Z1278,Z4965,Z1278,Z1278⟩,⟨Z2170,Z5455,Z2170,Z2170⟩,⟨(R u113 Z2939 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z545,Z4400,Z545,Z545⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5084 u20 20) u84 84),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u124 Z2288 124),Z5598,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4595,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1595 93),Z5217,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2505 49),Z5754,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z928,Z4706,Z928,Z928⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5257,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z5838,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z266,Z4054,Z266,Z266⟩,⟨Z1169,(R (R Z4905 u20 20) u84 84),Z1169,Z1169⟩,⟨(R Z1947 u40 40),(R (R Z5367 u20 20) u84 84),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2785 u126 126),(R (R Z6942 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4226,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,Z4998,Z1330,Z1330⟩,⟨Z2214,Z5495,Z2214,Z2214⟩,⟨(R u124 Z3030 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z569,Z4470,Z569,Z569⟩,⟨(R u93 Z1485 93),Z5132,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),Z5649,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3454,(R (R Z7635 u40 40) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1042,Z4764,Z1042,Z1042⟩,⟨Z1761,Z5292,Z1761,Z1761⟩,⟨(R u49 Z2586 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z292,Z4099,Z292,Z292⟩,⟨Z1204,Z4927,Z1204,Z1204⟩,⟨(R u103 Z2019 103),(R (R Z5399 u20 20) u84 84),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2828,Z7055,Z2828,Z2828⟩⟩,⟨⟨Z492,(R (R Z4274 u20 20) u84 84),Z492,Z492⟩,⟨Z1368,Z5024,Z1368,Z1368⟩,⟨Z2242,Z5532,Z2242,Z2242⟩,⟨(R u124 Z3092 124),(R (R Z7373 u40 40) u104 104),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z599,Z4516,Z599,Z599⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5161,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2385 45),Z5688,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3498,(R (R Z7707 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,Z4799,Z1114,Z1114⟩,⟨Z1828,(R (R Z5321 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u124 Z2659 124),(R (R Z6788 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u103 Z333 103),Z4139,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1242,(R (R Z4947 u20 20) u84 84),Z1242,Z1242⟩,⟨(R u109 Z2128 109),Z5434,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2873,(R (R Z7173 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z512,(R (R Z4312 u20 20) u84 84),Z512,Z512⟩,⟨Z1406,Z5068,Z1406,Z1406⟩,⟨Z2275,Z5567,Z2275,Z2275⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7429 u16 16) u80 80),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4550,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5197 u20 20) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u64 Z2441 64),Z5721,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3575,(R (R Z7774 u40 40) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3883,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1139,Z4844,Z1139,Z1139⟩,⟨(R Z1866 u104 104),(R (R Z5345 u20 20) u84 84),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u62 Z2748 62),(R (R Z6860 u40 40) u104 104),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z365,Z4172,Z365,Z365⟩,⟨(R u93 Z1292 93),Z4969,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2178,Z5460,Z2178,Z2178⟩,⟨(R u62 Z2964 62),(R (R Z7199 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z550,Z4419,Z550,Z550⟩,⟨(R u124 Z1443 124),Z5096,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2299 45),Z5603,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3327,(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4608,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u64 Z1624 64),Z5229,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2509 113),Z5770,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z933 u84 84),Z4719,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1727,Z5262,Z1727,Z1727⟩,⟨(R u113 Z2550 113),Z5846,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z277,Z4070,Z277,Z277⟩,⟨Z1184,Z4910,Z1184,Z1184⟩,⟨Z1957,(R (R Z5375 u20 20) u84 84),Z1957,Z1957⟩,⟨Z2805,Z6960,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z447 65),Z4234,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1350,Z5005,Z1350,Z1350⟩,⟨Z2220,Z5505,Z2220,Z2220⟩,⟨(R u124 Z3034 124),Z7320,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z579,Z4479,Z579,Z579⟩,⟨(R u93 Z1493 93),Z5139,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5657,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3460,Z7673,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z4779,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1789,Z5298,Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z6768,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z296,Z4106,Z296,Z296⟩,⟨Z1211,Z4932,Z1211,Z1211⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5407 u20 20) u84 84),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2832 103),(R (R Z7069 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z499,(R (R Z4286 u20 20) u84 84),Z499,Z499⟩,⟨Z1380,Z5038,Z1380,Z1380⟩,⟨Z2247,Z5537,Z2247,Z2247⟩,⟨(R (R u124 Z3099 124) u128 128),Z7381,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z607,Z4526,Z607,Z607⟩,⟨(R u93 Z1531 93),Z5174,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2398 45),Z5698,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3533,(R (R Z7733 u40 40) u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z152,Z3861,Z152,Z152⟩,⟨Z1119,Z4809,Z1119,Z1119⟩,⟨Z1838,(R (R Z5328 u20 20) u84 84),Z1838,Z1838⟩,⟨(R u124 Z2668 124),(R (R Z6821 u40 40) u104 104),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z340,Z4147,Z340,Z340⟩,⟨(R Z1250 u84 84),Z4953,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2157,Z5443,Z2157,Z2157⟩,⟨(R (R Z2890 u104 104) u128 128),Z7183,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z520,Z4336,Z520,Z520⟩,⟨Z1410,(R (R Z5075 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2279,Z5573,Z2279,Z2279⟩,⟨(R Z3263 u125 125),(R (R Z7437 u16 16) u80 80),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4556,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5202 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z5734,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3589,(R (R Z7800 u40 40) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z3986 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1144,Z4854,Z1144,Z1144⟩,⟨(R Z1870 u104 104),(R (R Z5351 u20 20) u84 84),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u62 Z2754 62),(R (R Z6886 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4187,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1307,Z4974,Z1307,Z1307⟩,⟨Z2183,Z5468,Z2183,Z2183⟩,⟨(R u124 Z2976 124),Z7245,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z556,Z4427,Z556,Z556⟩,⟨Z1451,Z5104,Z1451,Z1451⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5616,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3339,(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4655,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1653 u80 80),Z5236,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2513 113),Z5782,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30707 ok30707)
