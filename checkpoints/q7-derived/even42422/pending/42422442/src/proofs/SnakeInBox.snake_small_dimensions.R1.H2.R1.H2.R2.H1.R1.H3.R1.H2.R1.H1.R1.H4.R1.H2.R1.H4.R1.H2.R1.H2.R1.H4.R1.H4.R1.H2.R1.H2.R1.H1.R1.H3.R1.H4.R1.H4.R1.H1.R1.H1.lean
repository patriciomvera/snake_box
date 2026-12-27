import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s29931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 7674728330355460833316) (lf 57349)) (node (lf 12416508041) (lf 819738698689249304) (lf 12416508041) (lf 12416508041)) (node (lf 14027399367) (lf 8855256906177794457646) (lf 14027399367) (lf 14027399367)) (node (lf 16040943819) (lf 1107970730551590934) (lf 16040943819) (lf 16040943819))) (node (node (lf 1188989885655097348) (lf 3490145) (lf 9076861034940148318264) (lf 1188989885655097348)) (node (lf 1369129474381430828) (lf 9371864807339775852568) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8929188018558074372242) (lf 8265042170506912530496) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856716849) (lf 1044936279022436408) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29139004497941) (lf 1080971123154092056) (lf 29139004497941) (lf 29139004497941)) (node (lf 1405158271937331252) (lf 1144019866924613660) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 2056403) (lf 9371954912317672259668) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 1108015261108060268) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 828746454143238280) (lf 878307492130979886) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309039) (lf 131951999451166) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 1098963530625744908) (lf 1990819) (lf 1990819)) (node (lf 70926889394241) (lf 9445795892225754628108) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1597575) (lf 3211569) (lf 1107994371125329958) (lf 1597575)) (node (lf 11745468587) (lf 86871619387416) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 8265105211006091182126) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 1130537657895387172) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624254603) (lf 3375473) (lf 9445669822222513602628) (lf 13624254603)) (node (lf 31339638579221) (lf 783713199668314140) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 8855392024062220468288) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 1044942876092203076) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 954862087049461892) (lf 109964249595932) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416622745) (lf 15033171996) (lf 12416622745) (lf 12416622745)) (node (lf 15101305045) (lf 698139315229851656) (lf 15101305045) (lf 15101305045)) (node (lf 2007225) (lf 7674512142180183867400) (lf 2007225) (lf 2007225))) (node (node (lf 8191210140077751713934) (lf 1135014320695902262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 7895990184446622285868) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 1044920335231418382) (lf 16443613413) (lf 16443613413)) (node (lf 141304224686305) (lf 6789077440436839301140) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 127556637229104) (lf 10000343173)) (node (lf 130304812884133) (lf 8264925054926368129048) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 8855355988668131672116) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298226494919463764140) (lf 1098969578946330662) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 25840603750411) (lf 3506557) (lf 1108013064970485864) (lf 25840603750411)) (node (lf 9002857885867424759956) (lf 963864884028997660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255893) (lf 8265096218100487585864) (lf 15101255893) (lf 15101255893)) (node (lf 16577880275) (lf 138004280164456) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488019) (lf 783713201077731358) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564843) (lf 1144046255204073500) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 1130517864806744072) (lf 17114587351) (lf 17114587351)) (node (lf 114852675792889672658288700) (lf 8560117987306438590472) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368227) (lf 13422362691) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 7896071249239915102252) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 108862054236180) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 1107994369917370388) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 3244369) (lf 1153052355081388080) (lf 2617434119)) (node (lf 91277957943850287122169894) (lf 105563317338136) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843418185) (lf 7822284278442500816950) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788374758) (lf 129752774836272) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9530605704) (lf 774708756306296856) (lf 9076861061328427384936) (lf 9530605704)) (node (lf 101717107957911) (lf 1008905279020367900) (lf 101717107957911) (lf 101717107957911)) (node (lf 761939) (lf 123159530176596) (lf 761939) (lf 761939)) (node (lf 139104664461493) (lf 1130534362313244752) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3825410071) (lf 1144001175226966046) (lf 3825410071) (lf 3825410071)) (node (lf 4094074909) (lf 7084369466302363254814) (lf 4094074909) (lf 4094074909)) (node (lf 942187) (lf 738675560435449868) (lf 942187) (lf 942187)) (node (lf 141304358953199) (lf 9003074032256896827400) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125905692565637) (lf 16912449603) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 8265096202707324796972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175145191) (lf 1130494776001740822) (lf 16175145191) (lf 16175145191)) (node (lf 3440925) (lf 1044943975268286486) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548869) (lf 3326247) (lf 1107994370991112228) (lf 548869)) (node (lf 15637880997) (lf 10200776728) (lf 15637880997) (lf 15637880997)) (node (lf 13490512009) (lf 105564793733166) (lf 13490512009) (lf 13490512009)) (node (lf 62129722712141) (lf 90170355744804) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10268778631) (lf 3342691) (lf 9445840952411284226104) (lf 10268778631)) (node (lf 1466419) (lf 131951596797976) (lf 1466419) (lf 1466419)) (node (lf 12544200348022960848916) (lf 7822338327135587500096) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 70926084186161) (lf 1062950675384467512) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 83418980840616371656237074) (lf 1144021517937393688) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 106115288719541) (lf 1008916274136809500) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956932425629850) (lf 9298239994716249522262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577896633) (lf 1153059509154873452) (lf 16577896633) (lf 16577896633))) (node (node (lf 1302683) (lf 1008913530592428078) (lf 1302683) (lf 1302683)) (node (lf 8523341855) (lf 8855392005370522796062) (lf 8523341855) (lf 8523341855)) (node (lf 7852597349) (lf 1153059502712422412) (lf 7852597349) (lf 7852597349)) (node (lf 141304359002353) (lf 108861181001742) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 7158066364012550996100) (lf 3506485) (lf 9445804913718660546598) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 9297870665461944008728) (lf 15772016811) (lf 15772016811)) (node (lf 44535388921925) (lf 8264961099116549947444) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823917) (lf 137999849750566) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1155085) (lf 3195253) (lf 9445795923012080205892) (lf 1155085)) (node (lf 64325255864341) (lf 10603446300) (lf 64325255864341) (lf 64325255864341)) (node (lf 1540282755446358038) (lf 9371909865326282195008) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 141303419347177) (lf 1071964473856475204) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 47830836387863) (lf 1597468) (lf 47830836387863) (lf 47830836387863)) (node (lf 1581241) (lf 1008922871206674460) (lf 1581241) (lf 1581241)) (node (lf 16980353237) (lf 738675560167014408) (lf 16980353237) (lf 16980353237)) (node (lf 1908921) (lf 7231799291609604079624) (lf 1908921) (lf 1908921))) (node (node (lf 4362330137) (lf 918841539252813888) (lf 4362330137) (lf 4362330137)) (node (lf 8657575993) (lf 7527082324569524437036) (lf 8657575993) (lf 8657575993)) (node (lf 16443547813) (lf 1130534357884059662) (lf 16443547813) (lf 16443547813)) (node (lf 17248952513) (lf 9002758786880050085908) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 140750776959024) (lf 11074117765)) (node (lf 1062944631225090188) (lf 98966247473176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323589) (lf 131953475846196) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574823) (lf 1153059504457252902) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671480971) (lf 3408255) (lf 1153051260267528300) (lf 10671480971)) (node (lf 1499191) (lf 1144008871808172060) (lf 1499191) (lf 1499191)) (node (lf 1761481) (lf 117661435084876) (lf 1761481) (lf 1761481)) (node (lf 68727329415253) (lf 138004682817646) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118209782210711) (lf 819741998096760862) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466523) (lf 94568603549726) (lf 1466523) (lf 1466523)) (node (lf 8657838175) (lf 1130533257969762312) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513900345131228) (lf 1044943974328762376) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10773132750418740527108) (lf 13691543628) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1728707) (lf 7527172396562072010796) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 1130531059751780372) (lf 16040911015) (lf 16040911015)) (node (lf 3260681) (lf 9076861015148939018260) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355786375) (lf 3490133) (lf 8707746009480191049784) (lf 13355786375)) (node (lf 131403384971407) (lf 8855301930079440338968) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432137) (lf 9371810780636921724982) (lf 14027432137) (lf 14027432137)) (node (lf 1144046262788341934) (lf 134150821412912) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 13959807112) (lf 819738699561877528) (lf 9445804952201567518828) (lf 13959807112)) (node (lf 135801968320663) (lf 12214255644) (lf 135801968320663) (lf 135801968320663)) (node (lf 778267) (lf 123159664394326) (lf 778267) (lf 778267)) (node (lf 69826975031351) (lf 1130533264412213352) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759285257) (lf 878297596391964716) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107741) (lf 8265006123018195828766) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 137998104920076) (lf 1925349) (lf 1925349)) (node (lf 9445881521099733975230) (lf 9445399575458545303564) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10847144912193109418018) (lf 1080981565829988419) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8486466154191170060422) (lf 9371954890327439704108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145189) (lf 882790749182656534) (lf 16175145189) (lf 16175145189)) (node (lf 3359007) (lf 8560226081394077073430) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3506477) (lf 9076734923155465437220) (lf 1106053)) (node (lf 127555698213028) (lf 1080947480969052184) (lf 127555698213028) (lf 127555698213028)) (node (lf 114912455598217) (lf 9371864819434403758126) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722466349) (lf 882795697320525860) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10268778629) (lf 3260777) (lf 1071965576119566404) (lf 10268778629)) (node (lf 12282405043) (lf 8855392002071987912728) (lf 12282405043) (lf 12282405043)) (node (lf 16443416787) (lf 9371864829330008408128) (lf 16443416787) (lf 16443416787)) (node (lf 62129454063665) (lf 1130537659237564472) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516071190675) (lf 107213926793244) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288719513) (lf 954875276826345500) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389402717) (lf 9372026976508780085344) (lf 8389402717) (lf 8389402717)) (node (lf 2023657) (lf 1153052356893474926) (lf 2023657) (lf 2023657))) (node (node (lf 85837127663780156267462668) (lf 1144009973803499566) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114341567) (lf 9371909846634584522782) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 738675560569667598) (lf 7315693605) (lf 7315693605)) (node (lf 17249067233) (lf 8707745986390446866446) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2483101701) (lf 3211577) (lf 1062950674377408560) (lf 2483101701)) (node (lf 59926672416805) (lf 94568200896536) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 7896071253637961613364) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 138001998200870) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9887797121270128132100) (lf 3449251) (lf 1062963874557165648) (lf 9887797121270128132100)) (node (lf 101716973740197) (lf 1144001175226662940) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134471) (lf 9298239982621621616704) (lf 14430134471) (lf 14430134471)) (node (lf 1153054011731837160) (lf 1107993270875504708) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 84022336846697872777953286) (lf 123158389325852) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 417835) (lf 1008923970718318620) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 137997836484616) (lf 6510338135) (lf 6510338135)) (node (lf 1007723) (lf 8707538817509052563464) (lf 1007723) (lf 1007723))) (node (node (lf 6509797401) (lf 1008911880586788928) (lf 6509797401) (lf 6509797401)) (node (lf 106115624304824) (lf 8855247897879028072492) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449944167) (lf 738675560972320788) (lf 7449944167) (lf 7449944167)) (node (lf 3162371) (lf 8781478922788425629716) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 1153035862406725680) (lf 13221798021)) (node (lf 1433647) (lf 9371756720948718764056) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 8855446060660679245876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584177088541540398) (lf 107762541953072) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 11745353871) (lf 3539327) (lf 8781695128555888640080) (lf 11745353871)) (node (lf 31339772698647) (lf 963865983540641820) (lf 31339772698647) (lf 31339772698647)) (node (lf 1745097) (lf 139651667968076) (lf 1745097) (lf 1745097)) (node (lf 16443662549) (lf 138005219688566) (lf 16443662549) (lf 16443662549))) (node (node (lf 7896026202252887867526) (lf 10603749406) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056347) (lf 9371720695450234617886) (lf 2056347) (lf 2056347)) (node (lf 15101305041) (lf 1130537656016338952) (lf 15101305041) (lf 15101305041)) (node (lf 9335178535360133824700) (lf 1107994369112064008) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12148121765) (lf 1080976073842098252) (lf 12148121765) (lf 12148121765)) (node (lf 97926681079912863791333380) (lf 8265060173910305767468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 1130534358286712852) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244301) (lf 7674584207470803320854) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 1062958376059502648) (lf 11208417415)) (node (lf 1071961176664260774) (lf 109961363914776) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206729) (lf 138550679928886) (lf 15101206729) (lf 15101206729)) (node (lf 70926084202605) (lf 140747891277872) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10134659219) (lf 918841536568459288) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 900825483422728220) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 131956428636256) (lf 1810643) (lf 1810643)) (node (lf 16577880279) (lf 1130537662458789992) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893333) (lf 11544059948) (lf 10268893333) (lf 10268893333)) (node (lf 12685058221) (lf 109961766567966) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 138001997987852) (lf 1925351) (lf 1925351)) (node (lf 70927023841393) (lf 1044912086343614476) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 11745419399) (lf 1135039060579942512) (lf 11745419399) (lf 11745419399)) (node (lf 44535120437257) (lf 7896017207143898185774) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175145161) (lf 936833944711200790) (lf 16175145161) (lf 16175145161)) (node (lf 3326241) (lf 8781695096670051434518) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 9445795905419894161444) (lf 1597573)) (node (lf 127555698196616) (lf 6420178589958019465240) (lf 127555698196616) (lf 127555698196616)) (node (lf 15638012041) (lf 131953073193006) (lf 15638012041) (lf 15638012041)) (node (lf 139104396091627) (lf 1130531060825522212) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1646729) (lf 3195245) (lf 8560226106682844512324) (lf 1646729)) (node (lf 16308953267) (lf 9298239960631389061144) (lf 16308953267) (lf 16308953267)) (node (lf 14832803989) (lf 131954281152576) (lf 14832803989) (lf 14832803989)) (node (lf 111225898279995991730552880) (lf 108864805756996) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 810731505810817156) (lf 107214463729692) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416639129) (lf 1135019264605519900) (lf 12416639129) (lf 12416639129)) (node (lf 6241820701) (lf 107762542403652) (lf 6241820701) (lf 6241820701)) (node (lf 2105589) (lf 5534689829625983565832) (lf 2105589) (lf 2105589))) (node (node (lf 855771350710796430) (lf 1135006070465912884) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 9298239963929923944478) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 108862054187022) (lf 15906709733) (lf 15906709733)) (node (lf 141304358772929) (lf 8707908115977032499214) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 1062957271447273520) (lf 2483200005)) (node (lf 90673421238059478307651620) (lf 9371720692151699734552) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827885064449117683724) (lf 9371810779537410097204) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298240007368016167116) (lf 1130531060959739942) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13758472325) (lf 3391869) (lf 1153035867104739408) (lf 13758472325)) (node (lf 134702591025301) (lf 864785690750451740) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430036119) (lf 8855355999663247949896) (lf 14430036119) (lf 14430036119)) (node (lf 1153054011597586640) (lf 114362498113616) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 87421443301511) (lf 139651063988252) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548459) (lf 1080987063388209180) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 1130511267736879112) (lf 6376054815) (lf 6376054815)) (node (lf 2056427) (lf 1071931485487235080) (lf 2056427) (lf 2056427))) (node (node (lf 1297089471254331416) (lf 1144019866924638272) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 140750441922744) (lf 8264961094718503436332) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927719) (lf 85222083657748) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 8560172037099036901396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3375437) (lf 1153049056546455600) (lf 1543577607)) (node (lf 25841409253391) (lf 8264961083723387158552) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 9372080995515052818484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058031) (lf 114359611818032) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9597722761) (lf 83567380234264) (lf 9445795929609149972560) (lf 9597722761)) (node (lf 65424633258023) (lf 1144009971319816220) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843353) (lf 9298239989218691383372) (lf 1843353) (lf 1843353)) (node (lf 16980549845) (lf 1130531063778312272) (lf 16980549845) (lf 16980549845))) (node (node (lf 1677910037) (lf 1080950779504255006) (lf 1677910037) (lf 1677910037)) (node (lf 4362575917) (lf 7896017198347805163550) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 1153059502443986952) (lf 843877) (lf 843877)) (node (lf 115457138711704186634747966) (lf 8707908112678497615880) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15369412773) (lf 14362001475) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172896167502018) (lf 117659287601196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282160193960349040712) (lf 1153002877058244628) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3277077) (lf 891820488425766934) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188963496369373188) (lf 3490139) (lf 8707800052675719594040) (lf 1188963496369373188)) (node (lf 35737416622125) (lf 112160387203096) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 9298167919530025418806) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 1130511270958104632) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161207443) (lf 963853888912908312) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 963875879145439260) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 139654083887216) (lf 1827027) (lf 1827027)) (node (lf 17114783927) (lf 1130534364192292972) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715094446217) (lf 1080971124496269356) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 9371864810638310735902) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1062934733606715404) (lf 1990891) (lf 1990891)) (node (lf 70927023743041) (lf 1107994369380499468) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 8486322024707295297670) (lf 711652306021744664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 7084369475098456277038) (lf 114912455614661) (lf 114912455614661)) (node (lf 109412288176133265261412394) (lf 1062934734277804054) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3260709) (lf 108862657396772) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 8707745998485074772004) (lf 90117)) (node (lf 15637880999) (lf 864774695634042904) (lf 15637880999) (lf 15637880999)) (node (lf 128107132035271) (lf 9371765740242601426990) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 1130538756467507222) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268778631) (lf 3514795) (lf 9445795916415010439224) (lf 10268778631)) (node (lf 1369155862660497452) (lf 116558433779736) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1744981) (lf 8855337980866691924032) (lf 1744981) (lf 1744981)) (node (lf 70926084186217) (lf 1130531062167699512) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 46731190542357) (lf 1134990677303123992) (lf 46731190542357) (lf 46731190542357)) (node (lf 1405154423445291032) (lf 918844280247222300) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1728667) (lf 9298239993616737894484) (lf 1728667) (lf 1728667)) (node (lf 9372058511608756486326) (lf 1108015258960576620) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1269787) (lf 918829992434565166) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 138549069316126) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 1130537656284774412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 70926084087873) (lf 9445804899425009385484) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1204363) (lf 3244337) (lf 8707908129171172032550) (lf 1204363)) (node (lf 11611234443) (lf 7895918115857467949080) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 9298167915131978907694) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 1107975678689460260) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11476787339) (lf 3408241) (lf 8781695121958818873412) (lf 11476787339)) (node (lf 29140480991253) (lf 810734797835190300) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 8265105220901695832128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363561) (lf 1130531062973005892) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 954862087250813060) (lf 112163272884252) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1515701) (lf 16107044892) (lf 1515701) (lf 1515701)) (node (lf 15101305037) (lf 1130484879457419272) (lf 15101305037) (lf 15101305037)) (node (lf 2105577) (lf 8559955857719852957704) (lf 2105577) (lf 2105577))) (node (node (lf 2080612377) (lf 1144014369366499382) (lf 2080612377) (lf 2080612377)) (node (lf 8657575999) (lf 8264925065921484406828) (lf 8657575999) (lf 8657575999)) (node (lf 15906676933) (lf 1130531059349127182) (lf 15906676933) (lf 15906676933)) (node (lf 141304224686273) (lf 8559964871516177481748) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 129755660517424) (lf 11074084997)) (node (lf 130303739076749) (lf 9371729699350954491928) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 9371864822732938641460) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007367613317292) (lf 1130537658029604902) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 25840603750407) (lf 3539325) (lf 1153049061244272744) (lf 25840603750407)) (node (lf 9002839869819446395028) (lf 1008900880973791260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761493) (lf 8265105225299742343240) (lf 1761493) (lf 1761493)) (node (lf 16577880243) (lf 129755660902508) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171532435) (lf 878297595452440606) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564827) (lf 1144052852273938460) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 1044920334828765192) (lf 14967038111) (lf 14967038111)) (node (lf 114852675792889672121417788) (lf 891820487486242824) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1400995) (lf 13423370312) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 8265006130714777223212) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 138001998053396) (lf 15638257831) (lf 15638257831)) (node (lf 3178761) (lf 8560226080294565445652) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 891820490707468344) (lf 9597689991)) (node (lf 91277957880799342247591950) (lf 7822284261949826400280) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62128917192781) (lf 8265006136212335362102) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762366017710) (lf 138004547862576) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 114358739894408) (lf 878296495538143256) (lf 9445795942803289505896) (lf 114358739894408)) (node (lf 105015777091735) (lf 864791188308672540) (lf 105015777091735) (lf 105015777091735)) (node (lf 761931) (lf 131955623329876) (lf 761931) (lf 761931)) (node (lf 139104664330421) (lf 1130537660848177232) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 31337759301641) (lf 1144021518340046878) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107765) (lf 8264961087021922041886) (lf 8389107765) (lf 8389107765)) (node (lf 942115) (lf 1130493675819008012) (lf 942115) (lf 942115)) (node (lf 141304358887647) (lf 9076861008551869251592) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8412526040113556504708) (lf 16913031292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 8265105209906579554348) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16175145191) (lf 85222217875478) (lf 16175145191) (lf 16175145191)) (node (lf 3473693) (lf 1062958373777801238) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 90119) (lf 3375405) (lf 8560226089090658467876) (lf 90119)) (node (lf 15637717129) (lf 954846689523630104) (lf 15637717129) (lf 15637717129)) (node (lf 128106595147913) (lf 8265006131814288850990) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478765) (lf 137999715532836) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10268778629) (lf 3178857) (lf 936857587298205764) (lf 10268778629)) (node (lf 3691421747) (lf 138548666662936) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262509879316) (lf 7896125303430559924288) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129722499121) (lf 1130533261190987832) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 83418980840614172431630340) (lf 86865915133980) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107974297) (lf 1135017065582231580) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810525) (lf 9372026971011221946454) (lf 1810525) (lf 1810525)) (node (lf 17249001705) (lf 1130537662861443182) (lf 17249001705) (lf 17249001705))) (node (node (lf 1269907) (lf 1080959575597105187) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 9298113863140357341214) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 698139315632504846) (lf 7047258181) (lf 7047258181)) (node (lf 141304359002337) (lf 1044913185855242254) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1089541) (lf 3359031) (lf 882806686598234160) (lf 1089541)) (node (lf 8633859947400709554314) (lf 9371657641756916432920) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162635) (lf 8855256909476329340980) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091597) (lf 882796796832153638) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 42334217674763) (lf 3162487) (lf 9445804930211334963268) (lf 42334217674763)) (node (lf 64324987297813) (lf 1008893184392282140) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248672278) (lf 8855446067257749012544) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507057856721) (lf 1130534361507938372) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 47832447000599) (lf 116561319460892) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526425) (lf 1080980466318344220) (lf 12953526425) (lf 12953526425)) (node (lf 16980353229) (lf 747682759421771784) (lf 16980353229) (lf 16980353229)) (node (lf 1153056760913526968) (lf 891795198718427144) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 6509813785) (lf 12886237248) (lf 6509813785) (lf 6509813785)) (node (lf 8657575985) (lf 98967589650476) (lf 8657575985) (lf 8657575985)) (node (lf 15369543845) (lf 1107970730014720014) (lf 15369543845) (lf 15369543845)) (node (lf 17248821441) (lf 108861583654932) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 1044949469739221040) (lf 13221601413)) (node (lf 1062952877763674252) (lf 8264952076524132401176) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724033677) (lf 138550545711156) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856897071) (lf 101165472088112) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11745222795) (lf 3441023) (lf 1153052359779156078) (lf 11745222795)) (node (lf 31339772796967) (lf 918829986595848220) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430052505) (lf 123158993305676) (lf 14430052505) (lf 14430052505)) (node (lf 68727329169461) (lf 134153707413620) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6715326495144419672198) (lf 864777994370547742) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056371) (lf 8264916051025648255006) (lf 2056371) (lf 2056371)) (node (lf 12987084341976450695248) (lf 1071941932593037320) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 9445872513900345131196) (lf 1062958372838277128) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10773348927599370608674) (lf 13690830915) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1613893) (lf 8265042159511796252716) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 1062934734143586324) (lf 16577781959) (lf 16577781959)) (node (lf 3293449) (lf 9445795896623801139220) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134610055) (lf 3359063) (lf 9445615772429915291704) (lf 10134610055)) (node (lf 131404458746023) (lf 9298023787849274884120) (lf 131404458746023) (lf 131404458746023)) (node (lf 132506252353741) (lf 116560447045686) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144045712696983726) (lf 138005084799024) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13959790728) (lf 864780748853870616) (lf 9076897092324469669996) (lf 13959790728)) (node (lf 7010591510958326464662) (lf 1008906378532012060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 131955757547606) (lf 680011) (lf 680011)) (node (lf 13798732086116386390070) (lf 1071984265065775208) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 3825410057) (lf 878307491996762156) (lf 3825410057) (lf 3825410057)) (node (lf 12953559221) (lf 8855301933377975222302) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 828747552983023628) (lf 1990885) (lf 1990885)) (node (lf 9445881521099197104318) (lf 6789140486433576091660) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10847144907794593103878) (lf 1144031961552699459) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035945575395639430) (lf 9372080991117006307372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908965) (lf 1130511268676403222) (lf 1908965) (lf 1908965)) (node (lf 3490079) (lf 8707800033984021921814) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3522861) (lf 9445669804630327558180) (lf 1138821)) (node (lf 127554490237064) (lf 1134990677302804504) (lf 127554490237064) (lf 127554490237064)) (node (lf 15638012101) (lf 116559910174766) (lf 15638012101) (lf 15638012101)) (node (lf 68726792233005) (lf 108862658273316) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490004101) (lf 3309929) (lf 1098987173883838532) (lf 13490004101)) (node (lf 12148170899) (lf 9371900836136794882072) (lf 12148170899) (lf 12148170899)) (node (lf 14295916693) (lf 116561118134336) (lf 14295916693) (lf 14295916693)) (node (lf 70926083956785) (lf 1130538758749208632) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 117108257235091) (lf 95668450738204) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526455) (lf 963882476215304220) (lf 12953526455) (lf 12953526455)) (node (lf 6510321693) (lf 9372081019704308629600) (lf 6510321693) (lf 6510321693)) (node (lf 16577798329) (lf 1153059509289091182) (lf 16577798329) (lf 16577798329))) (node (node (lf 1302559) (lf 1144009971319988270) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 8855446048566051340318) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 747682759824424974) (lf 7852564549) (lf 7852564549)) (node (lf 17249067201) (lf 1044943974731415566) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 1071957873766367280) (lf 4630585349)) (node (lf 59926672416781) (lf 7822194189957278826520) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 8265006135112823734324) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 936839992360697894) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11610988683) (lf 3187075) (lf 1071971073811923024) (lf 11610988683)) (node (lf 103916265447589) (lf 783720896249823260) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134423) (lf 9372026958916594040896) (lf 14430134423) (lf 14430134423)) (node (lf 1085498367919587536) (lf 1130538759554515012) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 84023517546404981246148614) (lf 131954482479132) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558540946620442) (lf 1080981565829988380) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523620447) (lf 828747552714588168) (lf 8523620447) (lf 8523620447)) (node (lf 2072827) (lf 7674584199774221926408) (lf 2072827) (lf 2072827))) (node (node (lf 6510092317) (lf 1008913531800387648) (lf 6510092317) (lf 6510092317)) (node (lf 1153027620231151800) (lf 9297969755648862617644) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 1130493676355878932) (lf 7986815079) (lf 7986815079)) (node (lf 3195139) (lf 9445561709443177447444) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 1062977062656868400) (lf 7231862348606289805445)) (node (lf 26941189316623) (lf 7084369463003828371480) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 9298167918430513791028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735787) (lf 138001863180336) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 96217938911371) (lf 3244417) (lf 9076843033735778336848) (lf 96217938911371)) (node (lf 65424767508519) (lf 1008901980485435420) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295834777) (lf 8855446073854818779212) (lf 14295834777) (lf 14295834777)) (node (lf 16443662517) (lf 140750777180288) (lf 16443662517) (lf 16443662517))) (node (node (lf 7896026205551489900678) (lf 13087522846) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9224227824150015983770) (lf 95668115193886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17248821469) (lf 1107970729612066824) (lf 17248821469) (lf 17248821469)) (node (lf 2089087) (lf 1153030365385850888) (lf 2089087) (lf 2089087))) (node (node (lf 11611185285) (lf 1135019269370642508) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115941660810297348) (lf 8855355984270085161004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 1098963531162615828) (lf 1908841) (lf 1908841)) (node (lf 3162383) (lf 1044917583901753366) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 1107994372333289528) (lf 13355901063)) (node (lf 1071952929991475342) (lf 7822320290746845429784) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16174948553) (lf 8265096208204882935862) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946257) (lf 140746079297584) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013707411) (lf 10939990040) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 918839882200645660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 138553498501216) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 1130538761970434152) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094462601) (lf 11543273516) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091061) (lf 112160789856286) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 936833944040112140) (lf 1990887) (lf 1990887)) (node (lf 70927023841377) (lf 8707691942095406694412) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 15503581351) (lf 1144046255204073539) (lf 15503581351) (lf 15503581351)) (node (lf 57729259970569) (lf 8264952088618760306734) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908937) (lf 1130517865746268182) (lf 1908937) (lf 1908937)) (node (lf 3178789) (lf 9076861016248450646038) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 1153012772662280230) (lf 1138823)) (node (lf 1400875) (lf 6641539518842936737816) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 138550143057966) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057873101) (lf 1062939682415673380) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13490135177) (lf 3244397) (lf 8707800059272789360708) (lf 13490135177)) (node (lf 8929043885775664726162) (lf 9372026936926361485336) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443416773) (lf 138551351017536) (lf 16443416773) (lf 16443416773)) (node (lf 111225898279994892218925104) (lf 138001998446660) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 954846693886673028) (lf 107214597963804) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953526453) (lf 1144026463994478620) (lf 12953526453) (lf 12953526453)) (node (lf 8389369933) (lf 698134917183275016) (lf 8389369933) (lf 8389369933)) (node (lf 17248985273) (lf 6789068426640514777096) (lf 17248985273) (lf 17248985273))) (node (node (lf 999886538786652302) (lf 900819991971561526) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325167) (lf 9372026940224896368670) (lf 17114325167) (lf 17114325167)) (node (lf 16443580645) (lf 138001998004238) (lf 16443580645) (lf 16443580645)) (node (lf 17249050865) (lf 9076861011850404134926) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 1071964470836232240) (lf 4630683653)) (node (lf 90673421238059478307651596) (lf 7084333434206809341976) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 7527172400960118521908) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167084) (lf 1062940781927301158) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13758734477) (lf 3416479) (lf 1062977068696698984) (lf 13758734477)) (node (lf 134702322458773) (lf 918828887084204060) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577650839) (lf 116561655005256) (lf 16577650839) (lf 16577650839)) (node (lf 7986913395) (lf 138002669551696) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985504407) (lf 774708756708950046) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548443) (lf 1135030259721961500) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 108862054137864) (lf 8523603999) (lf 8523603999)) (node (lf 2072701) (lf 7231952413996934955016) (lf 2072701) (lf 2072701))) (node (node (lf 303139) (lf 1144021520621748288) (lf 303139) (lf 303139)) (node (lf 140750441906360) (lf 7527136367765052981292) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986798631) (lf 137998641790996) (lf 7986798631) (lf 7986798631)) (node (lf 3449251) (lf 936857584076980244) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617319431) (lf 3457357) (lf 1071986461069115440) (lf 2617319431)) (node (lf 34637770711055) (lf 8855256894083166552088) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898083468) (lf 7379562420672666271798) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735727) (lf 138002668585008) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14026924173) (lf 107212584484888) (lf 9445804936808404729936) (lf 14026924173)) (node (lf 65424633159703) (lf 864790088797028380) (lf 65424633159703) (lf 65424633159703)) (node (lf 1646745) (lf 9372026965513663807564) (lf 1646745) (lf 1646745)) (node (lf 16980549813) (lf 1062963871671484496) (lf 16980549813) (lf 16980549813))) (node (node (lf 13745439023113) (lf 1080971123556745246) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575901) (lf 8264952079822667284510) (lf 4362575901) (lf 4362575901)) (node (lf 827459) (lf 698136016963354636) (lf 827459) (lf 827459)) (node (lf 115457138711704186634616894) (lf 8781695088973470040072) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15369281669) (lf 15033172035) (lf 15369281669) (lf 15369281669)) (node (lf 7822338331541218279556) (lf 123156845821996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621353597059760200) (lf 1153059503249293332) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3162391) (lf 7674728322658879438870) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1188989884648439812) (lf 3318163) (lf 8781587028970692018232) (lf 1188989884648439812)) (node (lf 62125695688749) (lf 7822338305145354944536) (lf 62125695688749) (lf 62125695688749)) (node (lf 16309199059) (lf 9371954895824997842998) (lf 16309199059) (lf 16309199059)) (node (lf 62129856913457) (lf 108864000450616) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7748434236364146507923) (lf 1008895936929988632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 1008911876090232860) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 139654889193596) (lf 1827019) (lf 1827019)) (node (lf 16577781975) (lf 1099008061853302892) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876937) (lf 1135014320024813612) (lf 10268876937) (lf 10268876937)) (node (lf 4362592311) (lf 116558836432926) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 1130533258238197772) (lf 1925315) (lf 1925315)) (node (lf 70927023611969) (lf 8707800028486463782924) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 12416508069) (lf 774702701744455704) (lf 12416508069) (lf 12416508069)) (node (lf 13490512069) (lf 7379517380278345973806) (lf 13490512069) (lf 13490512069)) (node (lf 16040960235) (lf 1130533258909286422) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 936838887815643172) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 936857585150722084) (lf 155653)) (node (lf 15637733513) (lf 900803493189877784) (lf 15637733513) (lf 15637733513)) (node (lf 114912455614601) (lf 7379562416274619760686) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234301610) (lf 1153059503383511062) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1122439) (lf 3195235) (lf 9003083065844430651448) (lf 1122439)) (node (lf 1369155863667154990) (lf 117657945423896) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 64327135043605) (lf 9371846814931498893376) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695761) (lf 1062950674377408539) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46732801155093) (lf 1135014318682636312) (lf 46732801155093) (lf 46732801155093)) (node (lf 1405158271937331224) (lf 13422362652) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 2056395) (lf 8855446079352376918102) (lf 2056395) (lf 2056395)) (node (lf 17249001717) (lf 1130538762238869612) (lf 17249001717) (lf 17249001717))) (node (node (lf 237595) (lf 918841538044854318) (lf 237595) (lf 237595)) (node (lf 8523341879) (lf 139648580960286) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 1107970729880502284) (lf 1876069) (lf 1876069)) (node (lf 14167680482238421401664) (lf 7674584203072756809742) (lf 14167680482238421401664) (lf 14167680482238421401664)))) (node (node (node (lf 1597579) (lf 3309873) (lf 9076861025044543668262) (lf 1597579)) (node (lf 15772000427) (lf 8264852997332330070040) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 9371954891426951331886) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104396091621) (lf 1153059504323035172) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624270987) (lf 3457393) (lf 9076843027138708570180) (lf 13624270987)) (node (lf 31339638464533) (lf 864777994168942620) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 8855401031261475225664) (lf 1761367) (lf 1761367)) (node (lf 132507192074449) (lf 1062957274601717828) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237015) (lf 1335324) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 16912449564) (lf 12416622745) (lf 12416622745)) (node (lf 16980386013) (lf 698140414741495816) (lf 16980386013) (lf 16980386013)) (node (lf 17248886969) (lf 8707529810309797806088) (lf 17248886969) (lf 17248886969))) (node (node (lf 4362330141) (lf 1144021519950659638) (lf 4362330141) (lf 4362330141)) (node (lf 4362543153) (lf 9371729710346070769708) (lf 4362543153) (lf 4362543153)) (node (lf 15906676901) (lf 1062934733740933134) (lf 15906676901) (lf 15906676901)) (node (lf 141304224555201) (lf 8707538824106122330132) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 130855172161584) (lf 13221568645)) (node (lf 846771849111306380) (lf 7084360455804573614104) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871693) (lf 117659824472116) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 1107976778201088038) (lf 1957999) (lf 1957999))) (node (node (lf 9961448981879698046982) (lf 3359103) (lf 1071986466974711916) (lf 9961448981879698046982)) (node (lf 9002857884217955877012) (lf 1080958476085461020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150809) (lf 9298167929425630068808) (lf 14430150809) (lf 14430150809)) (node (lf 9224480056519836713138) (lf 138004548599916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985488007) (lf 810734798842003486) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056383) (lf 7084324430306089467934) (lf 2056383) (lf 2056383)) (node (lf 17114587295) (lf 1130531058946473992) (lf 17114587295) (lf 17114587295)) (node (lf 114852565098911132447113276) (lf 9076680864566774104072) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1466531) (lf 1008916280780783688) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 8855301941074556616748) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 936833944576983060) (lf 16577847527) (lf 16577847527)) (node (lf 3211529) (lf 8707800032884510294036) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 7674728341350577111096) (lf 10134560903)) (node (lf 91277957943850287122169870) (lf 7896071238244798824472) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192777) (lf 8855301946572114755638) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796782) (lf 130852286480432) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 114358739894408) (lf 878297595049787416) (lf 9445804950002544263272) (lf 114358739894408)) (node (lf 101717107859607) (lf 900819985864507420) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007709) (lf 138552693194836) (lf 1007709) (lf 1007709)) (node (lf 9298262528114529304756) (lf 1153059507275825232) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1677893641) (lf 783720904101576748) (lf 1677893641) (lf 1677893641)) (node (lf 4094009373) (lf 7527136360068471586846) (lf 4094009373) (lf 4094009373)) (node (lf 106994141370981130044981282) (lf 747682759690207244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099734106334) (lf 9003083039456151584776) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1368103) (lf 17046683715) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 8855446056262632734764) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908967) (lf 137998776008726) (lf 1908967) (lf 1908967)) (node (lf 3490077) (lf 1107994370051588118) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548871) (lf 3391789) (lf 8781587017975575740452) (lf 548871)) (node (lf 15637880969) (lf 963853888912588824) (lf 15637880969) (lf 15637880969)) (node (lf 14027399365) (lf 9371810776238875213870) (lf 14027399365) (lf 14027399365)) (node (lf 68727060930637) (lf 828752501791981604) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1122437) (lf 3211625) (lf 1044943978355294276) (lf 1122437)) (node (lf 3691405331) (lf 139648178307096) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726246480931749908) (lf 8265060184905422045248) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 70926084153425) (lf 1071957876786708536) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 83418980840616371454885892) (lf 107212987154460) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416639157) (lf 1144024264971190300) (lf 12416639157) (lf 12416639157)) (node (lf 6510321749) (lf 9372081014206750490710) (lf 6510321749) (lf 6510321749)) (node (lf 2105591) (lf 1108016360619688046) (lf 2105591) (lf 2105591))) (node (node (lf 1269899) (lf 1080959575597277230) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 8265105202209998159902) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 698140415144149006) (lf 7047258149) (lf 7047258149)) (node (lf 141304359002305) (lf 1152999578522746894) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 872488965) (lf 3424567) (lf 936849882931986480) (lf 872488965)) (node (lf 1417261) (lf 7084324427007554584600) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 105565196386356) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091565) (lf 1130511269750145062) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42334217674757) (lf 3252619) (lf 9445840959008353992772) (lf 42334217674757)) (node (lf 93091568025198314593337364) (lf 1080950779503951900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1540295949585891350) (lf 9298167925027583557696) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 141303419347153) (lf 1098986071620747332) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 30238650327059) (lf 117653516083228) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515673) (lf 1135023662652096540) (lf 1515673) (lf 1515673)) (node (lf 1135030266232471756) (lf 1130494775062216712) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1024123) (lf 7674521149379438624776) (lf 1024123) (lf 1024123))) (node (node (lf 6510092319) (lf 12885450816) (lf 6510092319) (lf 6510092319)) (node (lf 96718788228421268288241712) (lf 7822230229749414133804) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9003074085041038983332) (lf 1153059502846640142) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141303419248833) (lf 936830091722620948) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 1062963868517138480) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 8855247886883911794712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 139650057355316) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574767) (lf 101163324604464) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671480967) (lf 3473791) (lf 1108019662040252532) (lf 10671480967)) (node (lf 31339772796951) (lf 11677319196) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761433) (lf 131955086458956) (lf 1761433) (lf 1761433)) (node (lf 13724936101522781798452) (lf 138005085470836) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7895918115861830975622) (lf 878307491057238046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1400987) (lf 8855211861385427648542) (lf 1400987) (lf 1400987)) (node (lf 15101321425) (lf 1130534357481406472) (lf 15101321425) (lf 15101321425)) (node (lf 9445872513900345000124) (lf 1071965572093034504) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10773348923200854310916) (lf 13691805772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412161093) (lf 112161729380396) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 1130533258775068692) (lf 16577781927) (lf 16577781927)) (node (lf 3326217) (lf 9445804903823055896596) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 936857586492899384) (lf 11208351879)) (node (lf 131403384938639) (lf 9371810764144247308312) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206733) (lf 123157516910646) (lf 15101206733) (lf 15101206733)) (node (lf 1974385) (lf 135250333057072) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 878307490654584856) (lf 9445840980998586548332) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1135007169977434140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608356753915930) (lf 138552827412566) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13798700558169410289718) (lf 1130534363923857512) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 84122774184073) (lf 918828892922937388) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 9298023791147809767454) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 882790748511567884) (lf 1876163) (lf 1876163)) (node (lf 9408965512754617893054) (lf 828739301008605196) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10847144912192639614982) (lf 1135030264486920288) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 7084360467899201519662) (lf 1646665) (lf 1646665)) (node (lf 16175145161) (lf 108862054252566) (lf 16175145161) (lf 16175145161)) (node (lf 3211553) (lf 8781587010278994346006) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 8707908128071660404772) (lf 1204357)) (node (lf 1044936279761125512) (lf 1143997876691763224) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13490495625) (lf 117659421818926) (lf 13490495625) (lf 13490495625)) (node (lf 110016824881924623630630988) (lf 138001998184484) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1253513) (lf 3342697) (lf 1107994373138595908) (lf 1253513)) (node (lf 16308936883) (lf 8265105198911463276568) (lf 16308936883) (lf 16308936883)) (node (lf 14832804037) (lf 117660629778496) (lf 14832804037) (lf 14832804037)) (node (lf 111225898279995991999184944) (lf 1153022670079524920) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 99516071190661) (lf 107214061027356) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639129) (lf 1008918473160097820) (lf 12416639129) (lf 12416639129)) (node (lf 6241820749) (lf 9372081028500401651824) (lf 6241820749) (lf 6241820749)) (node (lf 2023609) (lf 1153059509691744372) (lf 2023609) (lf 2023609))) (node (node (lf 2080563215) (lf 819754099167117364) (lf 2080563215) (lf 2080563215)) (node (lf 12819292319) (lf 9298167906335885885470) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 85221681004558) (lf 7852564517) (lf 7852564517)) (node (lf 141304358904033) (lf 1062958373240930318) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 108864805044272) (lf 2483134469)) (node (lf 59926403915789) (lf 8264916047727113371672) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 8855301945472603127860) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 1130517866820010022) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13758472331) (lf 3219847) (lf 1098992671576195152) (lf 13758472331)) (node (lf 101716973625493) (lf 810742494416699420) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038151) (lf 9372081002112122585152) (lf 14967038151) (lf 14967038151)) (node (lf 1153054011731837136) (lf 1153029267149291588) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 84023517546408279848181766) (lf 138546787147804) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564861) (lf 1135024762163740700) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 1130504670667014152) (lf 6510338079) (lf 6510338079)) (node (lf 2089211) (lf 108860778348552) (lf 2089211) (lf 2089211))) (node (node (lf 6510092313) (lf 1080971125838446656) (lf 6510092313) (lf 6510092313)) (node (lf 1153027620231151800) (lf 9371756731943835041836) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 747682760227078164) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 891820488291549204) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3342661) (lf 1071984262045827120) (lf 1105927)) (node (lf 61026184060967) (lf 7527091320773662916632) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707800064226900869260) (lf 9371954894725486215220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192090799) (lf 13288824880) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96217938911367) (lf 3342721) (lf 8781713142954398154832) (lf 96217938911367)) (node (lf 65424767508503) (lf 1080959575597105180) (lf 65424767508503) (lf 65424767508503)) (node (lf 1745049) (lf 9298167931624653324364) (lf 1745049) (lf 1745049)) (node (lf 139104664576181) (lf 140754334302336) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026205551422750854) (lf 954870333990141982) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548349) (lf 8264925058224903012382) (lf 1548349) (lf 1548349)) (node (lf 17248821457) (lf 1130538755527983112) (lf 17248821457) (lf 17248821457)) (node (lf 70927023792239) (lf 8781587002582412951560) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 15369347237) (lf 1144026463994478659) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943859833552900) (lf 9298077842039919706156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282160193960349040712) (lf 1130537656821645332) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3244303) (lf 1071939182068629526) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 1153030368607076408) (lf 13356032135)) (node (lf 1071961176664260750) (lf 8265042148516679974936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16175079633) (lf 8265105215404137693238) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946225) (lf 140754333728816) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161191059) (lf 10201096216) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 12885426204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 139653010145376) (lf 2056413) (lf 2056413)) (node (lf 17114783975) (lf 1153059508886437992) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893321) (lf 13087637548) (lf 10268893321) (lf 10268893321)) (node (lf 16980091053) (lf 8855355976573503766558) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 1044920335097200652) (lf 1892547) (lf 1892547)) (node (lf 70927023841345) (lf 8707745985290935238668) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 12282290311) (lf 1144052852273938499) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874249) (lf 8855247898978539700270) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 1044920335768289302) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 9445795897723312766998) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 9445561719338782097446) (lf 1204359)) (node (lf 3154485291) (lf 7084261376612771282968) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 139649654702126) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 1130533259848810532) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1006739467) (lf 3162479) (lf 8781587035567761784900) (lf 1006739467)) (node (lf 1482805) (lf 9372080980121890029592) (lf 1482805) (lf 1482805)) (node (lf 14295802005) (lf 139650862661696) (lf 14295802005) (lf 14295802005)) (node (lf 132507192107241) (lf 936856485035114564) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954862087250813074) (lf 105564055535644) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106115288703129) (lf 14227767324) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241755165) (lf 698136016694919176) (lf 6241755165) (lf 6241755165)) (node (lf 2007273) (lf 7231790284410349322248) (lf 2007273) (lf 2007273))) (node (node (lf 999903581552459926) (lf 918834384642531382) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 9372080983420424912926) (lf 17114325151) (lf 17114325151)) (node (lf 15638241477) (lf 936833944174329870) (lf 15638241477) (lf 15638241477)) (node (lf 17249050849) (lf 9445795893325266255886) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 1153029265336860720) (lf 4630814725)) (node (lf 90673421238057828838834188) (lf 7527055291976643887128) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114897932) (lf 109963242962996) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855504637150434525356) (lf 1130533259983028262) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 918828891447050372) (lf 3441021) (lf 1071984267951456360) (lf 918828891447050372)) (node (lf 6936804533563976614036) (lf 11543085084) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 123158724870216) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 127556637646952) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171548823) (lf 774706001822973982) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056381) (lf 1144037459110920220) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 138001997955080) (lf 17114603743) (lf 17114603743)) (node (lf 70926889558125) (lf 891813890416377864) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 319523) (lf 918844288233209928) (lf 319523) (lf 319523)) (node (lf 565315) (lf 105564659515436) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 1130504671472320532) (lf 16040927463) (lf 16040927463)) (node (lf 3482023) (lf 1044943975134068756) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543626759) (lf 3490125) (lf 1108015258624950320) (lf 1543626759)) (node (lf 61026049777679) (lf 7379562404179991855128) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 7527136373262611120182) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 127553751547952) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14026924169) (lf 711652308504789016) (lf 8781713156148537688168) (lf 14026924169)) (node (lf 93696104730989123407855638) (lf 918833285130780700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008923978503880856) (lf 9372081008709192351820) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16443547861) (lf 1130533262801600592) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759301653) (lf 1134993975838007326) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389140541) (lf 8855247890182446678046) (lf 8389140541) (lf 8389140541)) (node (lf 876647) (lf 698139315498287116) (lf 876647) (lf 876647)) (node (lf 115457138711704186097745982) (lf 9076842994153359736840) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 99517413499013) (lf 15033983072) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 131952938975276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621357445551800392) (lf 738675561106538518) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3375389) (lf 8560172038198548529174) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205143286557491204) (lf 3375457) (lf 8707908139066776682552) (lf 9740205143286557491204)) (node (lf 62126769446959) (lf 7896125281440327368728) (lf 62126769446959) (lf 62126769446959)) (node (lf 16309215443) (lf 109964048269376) (lf 16309215443) (lf 16309215443)) (node (lf 70926084202577) (lf 138001998348344) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1220629) (lf 1008913529116033048) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 1080969471201902620) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056415) (lf 8855446078252865290324) (lf 2056415) (lf 2056415)) (node (lf 16577781943) (lf 1130537662727225452) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393365) (lf 1144008871808360492) (lf 12416393365) (lf 12416393365)) (node (lf 4362592303) (lf 117658348077086) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 1071941932861472780) (lf 1925283) (lf 1925283)) (node (lf 70926889525345) (lf 8707908114877520871436) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 11208532105) (lf 783709901133414424) (lf 11208532105) (lf 11208532105)) (node (lf 128106595147973) (lf 100067235512366) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 1071941933532561430) (lf 15906726091) (lf 15906726091)) (node (lf 3326245) (lf 7674674287159932289060) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 1062958374717325348) (lf 286725)) (node (lf 12416491657) (lf 918817891967795224) (lf 12416491657) (lf 12416491657)) (node (lf 15638012103) (lf 7527136368864564609070) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 747687708499165220) (lf 1941613) (lf 1941613))) (node (node (lf 13490004103) (lf 3309923) (lf 9445804923614265196600) (lf 13490004103)) (node (lf 1369155863667154988) (lf 123155503644696) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 12544308438262509879364) (lf 112163071557696) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129722695729) (lf 1062950677531951160) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46732801187861) (lf 1143997876692082712) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405158271937314840) (lf 954873077803057180) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1663131) (lf 9298167937122211463254) (lf 1663131) (lf 1663131)) (node (lf 2023669) (lf 1153051255569743899) (lf 2023669) (lf 2023669))) (node (node (lf 253979) (lf 13087653934) (lf 253979) (lf 253979)) (node (lf 8523341871) (lf 8265096195010743402526) (lf 8523341871) (lf 8523341871)) (node (lf 7315726437) (lf 1153006726154289164) (lf 7315726437) (lf 7315726437)) (node (lf 17249067261) (lf 9445480641351349747726) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1597587) (lf 3424565) (lf 9445795906519405789222) (lf 1597587)) (node (lf 11745452171) (lf 8855148807692109463576) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 100067638165556) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 91269867372582) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 9076861041537218084932) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 918821190502694940) (lf 64325255864357) (lf 64325255864357)) (node (lf 1540295950055694418) (lf 9298122889031309770816) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 141303419363537) (lf 1130533261996294212) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 30238650343447) (lf 548892) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526425) (lf 17046683676) (lf 12953526425) (lf 12953526425)) (node (lf 14832804045) (lf 1130485978969063432) (lf 14832804045) (lf 14832804045)) (node (lf 2105529) (lf 6789077433839769534472) (lf 2105529) (lf 2105529))) (node (node (lf 6509813789) (lf 900827140743299136) (lf 6509813789) (lf 6509813789)) (node (lf 70922862534705) (lf 7084360466799689891884) (lf 70922862534705) (lf 70922862534705)) (node (lf 16443547845) (lf 1071941932995690510) (lf 16443547845) (lf 16443547845)) (node (lf 17248952545) (lf 7674584206371291693076) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 135253218738224) (lf 10000375941)) (node (lf 1062952877763674276) (lf 7527082313574408159256) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121510062301381) (lf 123157382692916) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856929839) (lf 1130538757541249062) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1215997189164187654) (lf 3383707) (lf 1108015263993741420) (lf 1215997189164187654)) (node (lf 9002857885867424645268) (lf 1135001672419213340) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843415) (lf 116561923440716) (lf 1843415) (lf 1843415)) (node (lf 2007157) (lf 130855172530286) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532423) (lf 878300893987373086) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466539) (lf 7527046288075924013086) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 1062934733338279944) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 936857583271673864) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1351717) (lf 1080973874818842696) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 9371810775139363586092) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 1044920335634071572) (lf 16040911047) (lf 16040911047)) (node (lf 3227913) (lf 8781695095570539806740) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 8560172056890246201400) (lf 11208302727)) (node (lf 91277957943850287122137102) (lf 8265006119719660945432) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513271052884082760) (lf 9298023804341949300790) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1144046262788374702) (lf 138004682096688) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 13959807116) (lf 810731500307120152) (lf 9076870070726705397868) (lf 13959807116)) (node (lf 135801968418967) (lf 918834384642424860) (lf 135801968418967) (lf 135801968418967)) (node (lf 778315) (lf 139652204838996) (lf 778315) (lf 778315)) (node (lf 2023543) (lf 1062977065811017832) (lf 2023543) (lf 2023543))) (node (node (lf 3825410069) (lf 783720897659125804) (lf 3825410069) (lf 3825410069)) (node (lf 8389107757) (lf 105563719991326) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 85221546786828) (lf 1892581) (lf 1892581)) (node (lf 9445881521099734106302) (lf 9445804897225986129928) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10846928735012479320070) (lf 17047249022) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035937878814244998) (lf 9298167914032467279916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175145189) (lf 1130504671606538262) (lf 16175145189) (lf 16175145189)) (node (lf 3522845) (lf 1153030366325374998) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 9002947946860493013028) (lf 77978150488493595035746308)) (node (lf 101166211170440) (lf 1008889885857382424) (lf 101166211170440) (lf 101166211170440)) (node (lf 128107132035269) (lf 7896125293534955274286) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930605) (lf 1130504672546062372) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13490004101) (lf 3228009) (lf 1062958376864809028) (lf 13490004101)) (node (lf 7717969971) (lf 8265096191712208519192) (lf 7717969971) (lf 7717969971)) (node (lf 14295916741) (lf 9298077853035035983936) (lf 14295916741) (lf 14295916741)) (node (lf 70926084153393) (lf 1130534360702631992) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 83418980840616371656237060) (lf 94568939094044) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12953526455) (lf 13690830876) (lf 12953526455) (lf 12953526455)) (node (lf 6510321741) (lf 9298240000213807661152) (lf 6510321741) (lf 6510321741)) (node (lf 17249001657) (lf 1130538762373087342) (lf 17249001657) (lf 17249001657))) (node (node (lf 1946329101) (lf 1144009971319816227) (lf 1946329101) (lf 1946329101)) (node (lf 12953575583) (lf 8855401012569777553438) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 1130485979371716622) (lf 7315693637) (lf 7315693637)) (node (lf 17249067249) (lf 891820487888896014) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1409359877) (lf 3178809) (lf 1044936275599491120) (lf 1409359877)) (node (lf 26941055082509) (lf 7527046284777389129752) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551710733) (lf 7822284277342989189172) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057627309) (lf 108862792491046) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42334217805837) (lf 3277175) (lf 1044949476047650896) (lf 42334217805837)) (node (lf 93091568025198314593222676) (lf 1134993975837704220) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104422856248672278) (lf 9371954901322555981888) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419314385) (lf 1130537660042870852) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 47832447049751) (lf 123156241842204) (lf 47832447049751) (lf 47832447049751)) (node (lf 516139) (lf 1144030862041055260) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 85221278351368) (lf 1826911) (lf 1826911)) (node (lf 1040507) (lf 8559964864919107715080) (lf 1040507) (lf 1040507))) (node (node (lf 4362313753) (lf 13087801408) (lf 4362313753) (lf 4362313753)) (node (lf 141300197728441) (lf 8264952087519248678956) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892455) (lf 698140415546802196) (lf 1892455) (lf 1892455)) (node (lf 9482770506746634698944) (lf 1062930883168043028) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 1071971067906097200) (lf 13221666949)) (node (lf 1062952877763625100) (lf 9297969744653746339864) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 9371900851529957670964) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584177088541573166) (lf 138001057775664) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 11745222791) (lf 3506559) (lf 8707908152260916215888) (lf 11745222791)) (node (lf 65424767508531) (lf 954858784151683100) (lf 65424767508531) (lf 65424767508531)) (node (lf 1843413) (lf 138552156323916) (lf 1843413) (lf 1843413)) (node (lf 16980549875) (lf 135253219041398) (lf 16980549875) (lf 16980549875))) (node (node (lf 7896026205551489900690) (lf 918841536971112478) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056363) (lf 9297933719155262193694) (lf 2056363) (lf 2056363)) (node (lf 17248821471) (lf 1098963530357309448) (lf 17248821471) (lf 17248821471)) (node (lf 9445872513899808129212) (lf 1098987169857306632) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10773348927598900822020) (lf 1008918479804039244) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115943860034904130) (lf 7822338316140471222316) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15503777959) (lf 1071941933398343700) (lf 15503777959) (lf 15503777959)) (node (lf 3195149) (lf 9076897043945958047764) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 1044943977549987896) (lf 13355835527)) (node (lf 855780147877691534) (lf 7527172385566955733016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16174948557) (lf 131953610063926) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946281) (lf 138005219033136) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1543675923) (lf 900827138058944536) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 1144014369366392860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 139652339056726) (lf 1827037) (lf 1827037)) (node (lf 17114783987) (lf 1099005862830047336) (lf 17114783987) (lf 17114783987))) (node (node (lf 101715094462613) (lf 918841537910636588) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980123837) (lf 9371810767442782191646) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 108862054170636) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 108861046784012) (lf 2105473) (lf 2105473))) (node (node (lf 12282355879) (lf 1135039055815114819) (lf 12282355879) (lf 12282355879)) (node (lf 57729796874309) (lf 98967723868206) (lf 57729796874309) (lf 57729796874309)) (node (lf 1974505) (lf 138001998069782) (lf 1974505) (lf 1974505)) (node (lf 3244321) (lf 8707908120375079010326) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 9076861023945032040484) (lf 1335429)) (node (lf 127555698213000) (lf 6346391613663047041048) (lf 127555698213000) (lf 127555698213000)) (node (lf 14027399305) (lf 123156980039726) (lf 14027399305) (lf 14027399305)) (node (lf 110016382146554406048989228) (lf 1044925283906158628) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13490135177) (lf 3359083) (lf 1153030369412382788) (lf 13490135177)) (node (lf 12282388627) (lf 9371954879332323426328) (lf 12282388627) (lf 12282388627)) (node (lf 16443482325) (lf 123158187999296) (lf 16443482325) (lf 16443482325)) (node (lf 111225898279995991998988336) (lf 1153059505665212472) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117108257235077) (lf 98966985670684) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515703) (lf 1080976068271767580) (lf 1515703) (lf 1515703)) (node (lf 8389369941) (lf 10402881584) (lf 8389369941) (lf 8389369941)) (node (lf 17248985321) (lf 1153059509825962102) (lf 17248985321) (lf 17248985321))) (node (node (lf 86441664369572064459407374) (lf 12080144436) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325175) (lf 9371954882630858309662) (lf 17114325175) (lf 17114325175)) (node (lf 6778560549) (lf 882790748645785614) (lf 6778560549) (lf 6778560549)) (node (lf 141304358904001) (lf 1107994369514717198) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 1044942872669356080) (lf 4630618117)) (node (lf 90671650296583557193433100) (lf 8855211858086892765208) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551661581) (lf 9298023803242437673012) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 1044926383417786406) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11610988677) (lf 3375485) (lf 1107999870830952528) (lf 11610988677)) (node (lf 134702591025317) (lf 819749693805658140) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577650887) (lf 112163608428616) (lf 16577650887) (lf 16577650887)) (node (lf 1153054011731804368) (lf 1153059506470518852) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 87421443301523) (lf 138551552344092) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548467) (lf 1144031961552699420) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 882790748243132424) (lf 8523604055) (lf 8523604055)) (node (lf 2056435) (lf 1062924286098276360) (lf 2056435) (lf 2056435))) (node (node (lf 1297071879068287000) (lf 1135014321366990912) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 140750441922748) (lf 7084369473998944649260) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986864231) (lf 1130494775867523092) (lf 7986864231) (lf 7986864231)) (node (lf 3293443) (lf 7674728321559367811092) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3375433) (lf 1108013059601662000) (lf 1006706695)) (node (lf 61026184060943) (lf 100065759117336) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132620) (lf 9372026952319524274228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735783) (lf 16845946928) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 783713206178758790) (lf 89620398440472) (lf 9076861048134287851600) (lf 783713206178758790)) (node (lf 30239992635415) (lf 1135002771930857500) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843401) (lf 9371954907919625748556) (lf 1843401) (lf 1843401)) (node (lf 16980549861) (lf 1044949473161969744) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 1008913529518686238) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 7379508364282998194206) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942032) (lf 1153006725885853704) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 115457138711704186634747998) (lf 9076734907762302648328) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 12148056197) (lf 14227767363) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289221) (lf 116559775957036) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621357445551800420) (lf 1107970730417373204) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3195157) (lf 7674674279463350894614) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122313) (lf 3440987) (lf 8560226100085774745656) (lf 1122313)) (node (lf 1071961176664227982) (lf 9371846792941266337816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1080987069898653896) (lf 8855446061760190873654) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084202601) (lf 882806692436803640) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 12013723795) (lf 13087473688) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 954868679756480540) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 138554572243056) (lf 1810587) (lf 1810587)) (node (lf 17114783959) (lf 1071986464089030764) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393367) (lf 1008913530458210348) (lf 12416393367) (lf 12416393367)) (node (lf 1135012671898681516) (lf 9298077834343338311710) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892515) (lf 1130531059214909452) (lf 1892515) (lf 1892515)) (node (lf 70927023743073) (lf 1062958373106712588) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 15503646887) (lf 1144052856904466556) (lf 15503646887) (lf 15503646887)) (node (lf 1477224663142137864) (lf 9371756733043346669614) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7449976939) (lf 1130531059885998102) (lf 7449976939) (lf 7449976939)) (node (lf 3227941) (lf 7674593222366639472676) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1062958374851543078) (lf 1335431)) (node (lf 7181033515) (lf 7526983234382605828120) (lf 7181033515) (lf 7181033515)) (node (lf 7181279307) (lf 8265096203806836424750) (lf 7181279307) (lf 7181279307)) (node (lf 139104127639757) (lf 1071946881670430756) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9597722763) (lf 3285391) (lf 9076734940747651481668) (lf 9597722763)) (node (lf 31339638579237) (lf 774706000279355420) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443416725) (lf 8265096213702441074752) (lf 16443416725) (lf 16443416725)) (node (lf 141303419363565) (lf 1130517868833275972) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7822230218758660702340) (lf 107215269134364) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526453) (lf 14362001436) (lf 12953526453) (lf 12953526453)) (node (lf 8389369885) (lf 1130481580922486792) (lf 8389369885) (lf 8389369885)) (node (lf 16443580601) (lf 891794099206782984) (lf 16443580601) (lf 16443580601))) (node (node (lf 999903581552459918) (lf 1080971125167358006) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9371810785588483047582) (lf 7527055302971760164908) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638241445) (lf 1130517865209397262) (lf 15638241445) (lf 15638241445)) (node (lf 17249050817) (lf 9445804900524521013262) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 114362497499184) (lf 9463472261)) (node (lf 130303739125925) (lf 95667712540696) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082885) (lf 7822338320538517733428) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007368015970476) (lf 1071947981182058534) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1171471) (lf 3473789) (lf 1099005865715728488) (lf 1171471)) (node (lf 9002857885867424759972) (lf 954857684640038940) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 131954818023496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662547) (lf 127556637384808) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782161559) (lf 878296495940796446) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564851) (lf 1135039055815114780) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 936833943771676680) (lf 15101321375) (lf 15101321375)) (node (lf 114852675792889672658419804) (lf 7674674271766769500168) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1351843) (lf 13423108168) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 7822284272944942678060) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 882790749048438804) (lf 16577798375) (lf 16577798375)) (node (lf 3514795) (lf 1062958373643583508) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3539277) (lf 1153051255569743920) (lf 2617368583)) (node (lf 91276186993368266130636814) (lf 7527136356769936703512) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750395977) (lf 105565330604086) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452463) (lf 138004279394352) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14026907785) (lf 878288798956634136) (lf 9003074085033454960744) (lf 14026907785)) (node (lf 93696104730988573316399126) (lf 12080021532) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778333) (lf 117661971955796) (lf 778333) (lf 778333)) (node (lf 16443547829) (lf 1071971070926241872) (lf 16443547829) (lf 16443547829))) (node (node (lf 1677910025) (lf 1135014319085289502) (lf 1677910025) (lf 1677910025)) (node (lf 4094074925) (lf 9297969747952281223198) (lf 4094074925) (lf 4094074925)) (node (lf 843843) (lf 698140415009931276) (lf 843843) (lf 843843)) (node (lf 115457101795695841518534718) (lf 8781713103371979554824) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125906229502117) (lf 16107044931) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 138550008840236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621357445551784008) (lf 747682760361295894) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3391773) (lf 936857584211197974) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188989885655097350) (lf 3408225) (lf 8781713129760258621496) (lf 1188989885655097350)) (node (lf 62126769446957) (lf 9298077831044803428376) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 7896107289032050409536) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202545) (lf 1130517868027969592) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 29139004465171) (lf 1080947480969371672) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953542169) (lf 1135012667535654940) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 9298167936022699835476) (lf 1826971) (lf 1826971)) (node (lf 16577650871) (lf 1108015258624950299) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393353) (lf 864786796906020910) (lf 12416393353) (lf 12416393353)) (node (lf 8523358271) (lf 123155906297886) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 1130534357749841932) (lf 1990851) (lf 1990851)) (node (lf 70926889525313) (lf 9076861010750892507148) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 15637733541) (lf 810731499300290584) (lf 15637733541) (lf 15637733541)) (node (lf 110514274869385) (lf 8264961095818015064110) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 1130534358420930582) (lf 15906726059) (lf 15906726059)) (node (lf 3162407) (lf 8707691955289546227748) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p29931 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7a928c5690cc9493e0f58285237f46fc3ff524d867209ba3edc8b30fb5492e16881eca2fb0f0c025917c810306f404052498bee185a923c0ef026548362e083c5080e4832922c5750aee00a2921c2e106a549061e2859900960ff48bec44f07b916fe1e285bf080e45f291fc661247b1bbc2c1523b8d3a48c2442c8b5110a159291cc15f1fa148de01180bca453402c9149004a46b0ea480951db837a016c040c5bb23b501fe2fd863c800301fc0008080a4670ef401983d2a46317ec332416f82de45da917c69d0b7a1992916c22d0c7948ae1d28304a44b0f0c91251c9a392213a914c5c1244f0f1420383e6a44b013c20983dea3a306f40b182d123a201fa911c25303d54676023919ca4430e742a2819ca43f224c2ed430385a20aa41819206a43b161c2ed521b84aa07aa8dcc3c507fe46e290cc07522ad485e2d3849b237544261e19108a42b057c03e521385b6481a908c87b0f950bce2e5806907d10bc6178833f05e5467e0dd919ea40f06f4903520f837a094c0f580c50fab200c45687d4a41b12e41f4520b802a00440a5520980220532903c5b500c207b21f1c3c507c50b1e03783e685870b1c19b82c2a40b12dc1f1415389ea13bc1cb8768829f054c00e814ea2ff1be48bf464381e2046231fc6430ad218fa901c7a10aad480619e83350f161daa8ffc8bf101f229c4074813909a204a8fec21d04c947ee2d581e2833f0cec19a853f033d07e61ca839903f147e61c982eaa3ef160401451f581e20532882c2650e5e44128f9c841112920368f9880c839b06ec01a82350399413e078811ea0974134827866f209546d619991b5116d47ce45d88c8a237062488d8508a3e307048f7c5cd03f147b61c6843ca3d70ca41dc51e986720d041db51e791a220fe199884d107d479616e91e3919620b6458882ca3c30ca41d8447b88f61b12454c8b51151477e3b08660a3bb070c1118028a3b70b4c0f651d9871a0ec28ebc3c307ba004c21251d586760d3412251d3838217242c151d183da473e33487c2a39b03e42598480a39701ec3fac7f5239322d43e251c7911e208e4568822a38b17648e1c1eb238319a444551bf9166207a748c22104dd375674882a51ba946f645e88679162219a8ddc3c3082a46e602283dea36f160c39b86c10a1146d64638834a3670df41d651b18a221cfa1e8c3bd07a146be27b850708a546b60dd81cca35705940af816b1f4146a613786648e7f1cb439f51a79b8e05940ac8d4300ca37d28d2d1a51a4a056469051a582ca057c6d746bf8e6e1afa8d1c3bd0b160fbc1e851a18fa21fda35fc6bf0a11467e152858d0072073a181c3030ffe22cc41746e38dc61d328cec0f10235466e2a2839d0ed5442e1ca910aa3330e4439a86ef0f261da28cbc3670c261d0a0cec1890339464629e9190887b088413a44398872138c21e51958a1a152a8c9c7330a521b643a850fd8a36183487e51918e6a1e64655c3910ed51d3e3a78caf19561dc4656474f8e9e34443ba8d0e8e9f1de43bf8d12877714ac3a741238e661d343a786bd0b42160a08ec11d002a048a1dcc3bb066a0ee28c7c04f07b546363e287b5801e1ed43d9518b8c0210921f5c07307d5462639a86ef0ed213e43625187a1ee21f21f5c3c5097a172c1f551858b3a0f628c1c67b0b6217728c0c58d0399458e1e29162a2ff0e5c3b3517d896e0fa28bdc5b10cee17728bcc04f023d20c68b58830a2ef03c40a8476d8e6a1db2419c89f106545a61e29168a2eb0f0c0df8051005145ce1fe91648faf22d43eb489d916622728b8cda91b4e14228b7d16b111945b62d5805107b9214e43d8852a2d722d43fa5169897210041f25167880645962e0915ea2c712e420083e88ffb03c402682bb023d1ee63dc87fc814f06340535161878a0f928afc3c507cd45762e78270a2af0f148ab515b8bf6198289ec5b32279456639a81f90b9217343b651578b9e0f9a8aac1c103f1045e078814a8227044c08b8028a2a70f141f55151878a173c1f5514f8382173c0fc485190a21f4645687d0a29b0dbc1db47d9913e1f6244dc8ad1135452e291845291a722b4469514986e6451e399874ea28b22d4427400d801a00042c7861707a2226c456885090d7231c435514391762032438c88310e11eee3dd886ea283214c43d87faa27f14ac22c47678e6a1d9a89ec00d0002162c1e885db2277213c45a888ca27344b489bc5fb0c7523164628696a26b209c45888bca26717143305131844209c2897c5730af21982896c5670ad21982895c7bf1181231646288c71141229688a860f117e1a5c3dec7bd114944561b29114a25343dc45b512786da0ec2892c3270761448e18e90f0a243070c0e28352a23f0884125511d8e660dd431b8750a21b0dec88647df91761f7a88dc0f9033944661e383c90a1143ee23c84aa8d3743ec34d51178c1e08ea88ac51f0c1e1d0a889c22106e20d4a888c8b91089443e132833105b9443614582dca217062409d819ca213169c1ef51078fe619a645987fe8ccf199c2b88668909723441d687c18f82212a882c75d119a206e453881a902b231c40a510381e200a2880c189033d43fe0eb8214a1fb1a5c3a190fb914622e645d88b88fd3231c3f450f9919e1fae44187eaa1ef231c46250f5866e0bb2879c31b21e30dac1d850ef86e2091a3dfc7bf0fc9) (ReplayFast.packedGroup 6 0x4894853525380d2494a954c7d90ff147062da91c088b70fb41fd8401214e435c33c919a88ab1154279845aa54f18bc35951fb84da17248aa4f85a3f6465a24cc4991f0904c6077815d02614a963678582a5470c441d852a1901e20da94fc2290b054a7689d85de8bab22342ea529b89420f8294cc5710c714a5e1c783b690a3163c04e8037046602c442883d0a52b10c48d152938a4a0fa2948c5a30c710b861708150a51f01848f7528d862e053a8e0cfa70d224702925cfa70d2219a4925528b873a4a262a29100a50f162c2ed52858a461142941c5890bb5465e01b9196a5031a442ef527f8b260f4a93ec49d07bd49ee2c588aea4f313ec2ab5277871e066293ac7230771499e2ac83d0a497222c2efc5df0ab21772924c53f033544262509108a47301a48b0520f8a8a0682903ce131c2a1422900c43307a147ee89d919aa38347048cd51cd834a28227d3c05f1f4d47162da81eaa337162c2ec50f5a1ea0eca8cbc4332345463e2c485dea317168c1ee51858bd61c4438e822b0b0546063d483b8a2db232445c884ca2d30e548b1c53f220145663d583b8a22f29c463e81af1609445629e87910a46155a886c09d04ba1f5606387d503d543f65338a25034a283a805ca11036629a2463c5cf053522ee2e0829a818303043da48b5a23248e2459c05f241d22c639690fc914b1cb445248af8b6a4712456c5872015229e0c4924a913f07048ac489786ce445a404c3c31011222602b8fa6910f19d4924488380b6488a440c1bb230121ee39691968dc71ccc37147458e5a1d120e5c1bb039507260dd81c8839f06ec0e74191830a06421e7c3bd079d0f561de83d490f30be48864197830e065a0f3c1bd03cd07ae0de81ea83d306f40f447598e5e1d623afc72f0ebd1d6e397875a8eaf1cbc3ab484d8e5a44523a0c72d0e811d0e39687428ebb1cbc3ae47e7909a1f9a41dc883107521a6441888090bb220c4344841910621723f8c8410fe11f3642087cc8f6f21ec3db485b914e216a413c8b1104d20e645d88388f6322ec3d845f9918e17e2439c8c710e520ae463882a90ef227c4574861915a21823f7c8ad0fdd1f3e45a87ce801f22cc00745f9912e17e22b2c8890ac921d6443856489db21dc276487390e613b241dc87909d920e643a84ec866720e4199483790760cca3d8c8370665003e3d8800e8f6f1edc007514f8b8e0f8a163c3c5058d07e60e081f8a23b06fc8fd447b8e6e11ea0e6c59103990f261e491cca02314f4900500d878e462a1ddc733077540161e1918ea0030e348934cab8e6a32aa7fdc07322d11dae1e191848d8b01cc8b140fb831603ea115c7370d89070e0e1822a8ecb1cd43b247698e6a1da23a6c7350ed510961e3842483c706fc0f143db87860f6a1f0c3c307c1181639c86048e971ccc3a647498e661d2a1f4c7330e910a6e1e283e8838b071414d4481879212020cdc189033506860c481a0833306240cc47518e661d421eec3c307b90f661e183d89fef1cd48cd4fd180ea453a455c3c322d92256295911c9013112c1ee47b3868e0d04176424f849e40121f2c1370051093e3d983c50f96093c03284b907c91ece20487ca849f1f2c3d98067200a499c2e7920c8493092419c824e8fff0ffc8af47b39fa23fdc3e590050ffe16d48be901105b63fec9038809108222543e590010ffe175c33d92752019158e446888b116a22cc3d988ab001e158c3765267a4ce3f4293ac40924e701a4937c5c722bd499e3e5900522fa404480087ff24de16cc9339212a4df1f2c802840900d2455c7fb517d88120bce1e284b705e5403e2fd8638907b168c8be47e58fca0ccc441883ca0031f2c3ff85890b16403c90b9000a38706f48c18255238547160de82550cf64712933d1c10bb5492e0e081f9033148162e5920490cb22ec432515180e6454291cc6bf0a1203e4240521b80ea45423e5c7cb1ff50f4e1de83d283db06f40f651ef837a16d492551df82d600028bbc07103820ba48f75013837a486a437c4ed10de22c443b4fa78b6a488a799c58b0b6219ec2ec484f8bf6477a3e5cf330ffe174c10982190e4e1c543908317065a403c80283c500ea173c93380750b9e1ffc80885b30b12404c34785d7112621ec3e58001109e12e491c484f878a223445a884f0ffe16241f483fb20020ef401983d3090a3e9c937805922ee3f42938c02f02ca01f2937c03324db224c935c87b0f9601ea8f9c7cd23e61762934d1f30f99402e34385d88fff1ffc394900aa4cb473c03c5235901215944208888a4531704906c3ed22bd3ff6039920c9f0b124c284482f8b820f9e1e283e68fff401480585c11f0a0fb41e287ff07cf01a41f347ffa4ca3fdc7fe900520163ccc91480731fa20b440b192692022016c04087ff116620bc1828723246949a6388900aa4cf0fb41f35265a01640142e083c51f0a0fb403a83e6a4c70e9c1824899916a22623e9c8b30fa54926119858f086e4922930d1bf0505493e0de924ea4571ffc459882f245548962ce9224a4bf14f42ab525d846610dc058525b874a0a12912c49d244920d6463883506653e168059229200a1ca4039806900ea3fdc7998ffd00aa01bc7c28fd102c60b447fd9259837a094c00091cf03cd495e1c88797076d488e0de9222a4ab15e43325253878a170420583e68dff1bfc17843df8786)) (q (ReplayFast.packedGroup 6 0x3d8c7cd8057255a431c97283fb25a5439e01690e6a5d7163496752e98b5601441f052e58cda10647b190a707e600cc87352e38716448a96bc0a120194b4e03a810b0b92457a960c40122bd4ab62f790e0a3e7058c3018000a1cf01ec301d211258112564118282888f163422341c383860d4a22dc603038501f6019807c887f19b42ef42bb8a1203d42404285a2a613248af410b88b610fc7f982bb02163dfc873828521c216c420c8f63112648447828f9b00d647cc20c8f6302163dfc15d84948bab16342d8867b0baa4b3a22dd0e705760a14870845b202e16342d885da9e0b00b402b807a88b70aec873828521c216c478292111126116c94390a688b7439c14290e108b619e486b8f052422224c15d85b10b56014420683df09364a0c875445b9e0a484444982bb21ce0a1487085b12336176485385850b120144875849b218e116c1ef4f05887e3fcc15d810b1efe439c14290e10b6210647b18f0500aa47ce02d9025218e47cc86b86791f0a429c90ac4b907f6231a8f9c5cf0d893c1615d84191ec6042c7bf85dd805a01ea21fc2bb08323d8c0858f7f005a016490a82bb21ce0a1487085b12422224c21f90d70cf2177221fd211112610fc80b828521c2439c78282bb21ce0a1487085b10bb2466c2c28589214e43ac206849b23af01441ef4f058cf64172258c059005a485224ac02d24d9111e8f9807a887f0a14870858d08323d8c02c82bb02163dfc016807b0f8a45ac967905c85770a1487091d71fe60aec80b858d09290aee20c8f6323ae3fcc02c810b1efe0fb414290e107ea435c86383f3214e00b47828f010b5622ac028843f088e0f7c15d849d1f92056c03c91610f8619a425851d7850a438420c8f6307ea4ab486b449582163dfc20c8f63005a016424a84b582be01e224ac4191ec60a1487083f3214e431c1fa90d707da042c7bf802d1e0a3c043e287c322d619a40e784b1096a125415d843f22be159c2b891d6892b111c24a83d9200a169c7e482ab21d512c614290e121ce01d403784b0896b431c1f691608963409496b8f9a857712d4258850882170a1487084191ec60aec1f683f507e6435c86390a70096112c96a88ab07b616142b385a7202e120c24e86c521d600c47e48ff30556056c077810b039d128621383d085770a1487082bb202e163487385b125a6128490fd211243d4b4e86384191ec6016402d8ff3204a454625c915089434b4c20c807b1ec50aee15d8fc921ce0a1487084191ec641740b280012422224c8c142bb809206fc96990c7078a439c14290e10b6210647b182bb1f36027c037802901e23fcc02c807b2422224c06d90d70cf2466c2ec90a70b12128487542bb80924b4c82e84191ec6015c873828521c216c433d825700f61f1c908882311260a0c8cd85d9045a429c2c4911d057643aa96bc25d23894b4e86384191ec600cc8538031202e16ac96a92d321ad4b561fc8648a5a70a14870802b08323d8c01890170066429c0178fc9094243ac2c490c721ce16c433c85d9111e2184233842707f622aa250c5ab09420aec1f080bb03c54b462d5840d0c914aae2ce840f0c910a1614290c6a2e7013c884464980962022142c4191ec60a1402c92d4850b439c82e84191ec60a147e4802f25ae01e43e186690e4a40943e2916b0c9245cc853901308323d8c0178597039e4b1c15592e2a2e701bc8b942858c924b6486b806f08323d8c9558285006645cc85352ab88323d8c1f892aa850b4174873864925b2435c03783c508323d8c03d87c50f861f1c8a2866910461c9481281c125a23dfc04f8047050a00a40788ff2a5a345941fe90a72402404e0ff9016850b0494873905d0e4a40940e0864900de17041e2809f008e0a148aa8029052e080c17781f901ad227625291528e4b16e48094285a0ba439c32492d921ae1a041288285074a0eac840872521d9192682e90e708323d8c7cd864921022274334925b0406409244ec6492102227420c8f6300ae1f0c03c90c708323d8c7fe92d0913b10647b180310412405a324c4191ec61924019802f214e193e9128fc88c9310647b1905d21ce095c02b92cb0f8a1f0c8b58669113a496c81290c70c92193c33f81ff21da405c38b865121d5496e2dc88828ca30a9c9724649a0ba439c12b84191ec6015c96587c30f8e208c92d84070cd2192491192d32049193e327855d0ca14b2e20c8f6300f2058c96552e780e6459296cc5c125b14b762dc802d25b94b962ca81cea403165c90052e3a1d61c7c84052e18842181296fc29105dd4aa62e082c682174aa408552dd84ba4b6e03d91cf03d54b6620182c6a5af10647b1815b25ab3ff47f952d380ea4592968c15f1fe54ab67fd90c6905f06545b04419a55a438420c882ea59f00d411791aca5974b2c7f952cda1c24b2e7fe90c6a58f00ec15281cea587018416881eca55b417496190250b6a431c034840925724b1c2eb888b0cd24ab40308ff3259312e491c52c78b161624853921721d54ab62da81eb04aa4ab2962c71d21c14b0e03392c322ae431a961c409218d471e14191c70bbd17568b585d4a583224c2ef52bf90aa1ee40e752bd8906047a418c2a5233e20c418352bb80be094c2da924ea57319ec95652b78896435a95ac36d07624ace1a0824aa563479c3ac52af839e405a956d26f21cd20be41790c6a557) (ReplayFast.packedGroup 6 0x4d2e37c876889cf0a8c0c8443b8876139c2a5534983de09c29a3c339066a0cdc0f782710ec20bb29a2c81504c94d0e10e827b04754d06309851b0e894cfe28d887aa67b1b2c640533b865a4ce62f78218a66f1e74967533590ce122a3adc37f0eb54a8e1c592a2a5db1ea4976474186c61b2c3a044aba3de12aa999c79f07711e861ba87a0a65f02dc99753318c9a1d72997c0b300514cb60e8820ea65713ec22b532988a64c9e2d183dea64b0dd43ce85250e954c8e8f1875a99030d8c89a87408f4314943d0931295e3320457881ad16111c261c8853d076a1c243b4469b8d361cfa990c4630a954c7e3038742a63b1d1c123531b83a20afa98cc36d258d216e23a885aa5ef147c97b53178f56498a98ac64d1189440e2b59102a62718b48a353118f520eda987c8c110d2152a986c32923014c2e31780bb04954c263b791eaa60f0e443c983b6918b23143ae530587160c4c1d84c81834e069464053038ee2183c42691ff04714c0640d8260a5971cbc374828b25954bfe1c592fd86260ed297dc36f258d49fe1cc927ea5f3172c1f152f785160d8c3658107055a20a441387bf117a06443a280a90c0e092a42dc7ab10b60db494b83b925ee0cac54452f79702068c5915135a26a0ab297ac347048d4bce1c88799076d4bc63d592ec90b71eac42d52ef8c262cfa42dc85b25db0c7c1dc52cf8db61d2a8fac0af23e9216e42d836f0f4a14943a5872107714b3636c874aa597479c3af52c7871a0eda962c38d04e94ae6248850890b711b442d8ccca56f1ba43ad50c7851620d242dcbdd08da11c422e8cbf189233dc1af851b0c26133c67183cd0d961d1445f885b218e10e28fac3cd0a2a47d421c451586be145405792ad820e064293fc0d122c5498e19383b8a4b31eac8f5525581a209d28fac85b0fc547be43888cea3af21044605109809e462a881c5790c7143c61c5830921e143b618983b8a1d70c4c8ac50e18712065c3ad81250dce0bba86bc1ef04dd431e5ee8ccd015e2c8a853c07322c142061c58311076941762cb92cea04b05b48fa501780ae01e27f9c169258e1fd40004f9b80d6440a7bfc0f122e93d8e03691fa8217042c8634f038062472c97542858a860672098c05900f5042e098810b00de171c1424effa4d6201a41bc5b500b647140f6828b07021f26132881b106d12d62da858d0d22176224fc53d0ed11066037926e84d7121493f41358b6a176a098c4b508323d8c7cd8057093e429c019807b2422224c09a8131250e4382098c729026104d6098826b204a16d439490e08263420425a84191ec63e6c02b826b204a05ac0988ff305a21f22098d0c7026a3bfc09880f100e612e40a84eff88323d8c840816b096a3e6c02b826b204a0b243e4d25920b904d684084b508323d8c7cd8057093e429c019807b0f861f6c334826b204a1f247f982d123a247bc86385af21c2055c0ca8135080e12941f147c982e204c225ac10b08323d8c24f90a707e643842de90c707da0f8c2528ffd1fe609ac8128f9b00ae12d43e187db02be065409a82d10e52420225ac49f214e10647b190c707e643847fe8ff300663e6c02b84b4893f04c4135902508323d8c7cd80571dfe3c0c24f8f7f244a127487087c9202e00c412d807b07da0fd495b900484b7163401885b500ae1f143e1916b0cd222040e78889238a07b4145835f04b2096c7e4c835101608ea3e4c131009e16ac93e90c6893f127c8708131009e3f2488490eb0b1209ac81285b508323d8c7cd849d07be16ac80b90d710021f2286bc4191ec600b48b58651039e420414e817d02393f261f68fc8a02715cc92a4fc984d6409420c8f631f36127c87085b51e0a1f0c33487c99106417224fd225026309ac81284191ec63e6c02b8fc9005e127c840816900f203047f9813104d6409420c8f63093e42047e4802f1f36015c0b480790f8619a4911905c826316d496640c18f861f6c33487c5037a4b0c16880ef0abe079c060813083930a940e4449f9f921ca4870849f20b9193e2d591d6899712e48a9449f84d6409420c8f63005e3e6c02b810b1f4e201c908807900f6056c1fa8ff321ae431c2e386c4860f165415580790fea073a135c4cb21c24ab432784cb21c210647b18f9b20ba015c809901700624b2c3e2916b0ca243ac1358ff302c60c1c14e82a51f92127c08e426b88323d8c0b59013202e3e6c08585c920ba132c8708307054a3f24078807108323d8c018805725961f148b5865121d61f24419864f0e2e43b493182c922aa045c0a8826b255f150c8805013899607fc870464f899643847cd905d02ae4abc85382032102404c18382a50c9d4abe26590e108323d8c7cd8057255e43ac95684191ec600cc96587c522d6194480952af89964b12956c20321010c1e20c8f630062015c03c87c522d6194487587c910661c5c87683a7060d483602381208997042c2e490c700ea4b0420c8f632572429c019810b0b92431c03a920d0b163e6c02b905d00f61f148a283d3090645ac95690d70d22454c8af84cb09723fcc54484191ec6056c0b18fc9210204740fd829d255d4b9643684a6a573431c20c8f631f36417402b92b8a5a7012c1ed52b98216172403a920d08323d8c969807b2422224c2ef92b90d220fe486b52d388323d8c0158031005e405c7e485ab24fb0fec93e52ad8832))) (q (q (ReplayFast.packedGroup 6 0x92c4b6800d104a02343e78d37009e3484119818f15791f3e0158d1b008a010c0208d6d273a35845d88d750e3a35746b08d6d067613dc1a485031b020b1425187ce976322043fd8853252a35cc20b926f1add2096006896d005620946b785c717a635d43438587244e2ec48b5915f111a0fb42ef52278d0e171c015818b031a45d4913925d8b8e4b02913cd6d07e6161c6b99295228a22342ec85b322a612dc6c24bd3801a20946b785c7244d2ec69ce91ad1ac12096006896d06760d341258bb11d5a00ac41282331d7a1a1c92e87c510022084141825117a6013c6e093991b323e9c80b8e2f02b605a42e491551bda4e9e1728e7a97a7141c27b84591d3210dc1f98bd308e62f2292ec5870a0e062c27f84f70a0606348a2916b039a481c8ba8e99086e0fcc1e848258466141c27b818d0312171c8af83ed07f21164412925d01ae09b423893a7086e2aec5a381a717a14e9e7508dd31c5549761198d971b4210dc343847317a520964128ea10d0e180c7824ead80ee03aa6e9c05b0b6a4b6a6b5c55508ed2ec6006823312da0cec1a6824b031606346b5925d22ea01340eb82090e3a2ec2269cabb020e04045e784d3145d2ec627b850708b20cec281875109462ec45d48abb17aa2f3c36581071ba52ec621b93a71cee3ab46df86a505522ec43068bb2a4bb01dc905c729041d47261e891c900f53c462428bce9ad700344288bad831a062413680d690a301dc0704825886e21423e7c48505562eb2006d3b104a225b4006802b0f9e19d44128d1b008a010c6b6939d1ac2163c14191ad110f45ac41048258cea08cc1418821113245ac44381cd104a01440228d28904b34dc0218e108f9f02346a5400d869a0d0c9d8827104ea09444b6802b001a4e749dc8591235a1fdc41182830d0e19d43448eeb0e463c42006c34d06864ec4138827512da01340c6818b22ea09440158189001a1f3c33a8d6b277e08cc1418821104a2264908888700f236fc0ab815b02d237a473b8e8d85ca482a6b5c675031a062c8ba807b0f8a1f1c8a28823050608cc6b68d5d0b1e09ac6c08d6b0e3a35d23e7c2511afa3aa411981ff1dd61a1c1f991c6801b06340c5917500164eec74680010f8a1f1c8a287cf104600346be925d1d51003602c8675001a0a0c1198d6d1ade163c2e783d10d8a4e9a746c059031a062c8ba818902ae3a34006814d02964ef41728dc102d239ea9dec0590972003633a85f71abe37a4119843700193a366e7816903f63a329ddc3ed277e4ef49dd8ec6a77f0fb49dd8d6ea77b19d41198283104222644438e992777173c16353b98a0e13fc27b8503273a358470f867527720a0c4108825113248444438e11009e36c4706800107da4eea706c18b0312055c0b4815b1c1a3774172814aa7770b1c90353b98b9e384a9d8d3b1276f06340c493b581ae03829d9c05b0e494ec6046896ca75f095c141539da75e4e746bc53af845e08cc70d53a5a74a095c1298e3ea74b141c27f84f70a06364c12a9170a73306340c480d692db0cec1a6824b0a0e062c27b818d273239846b393af1c1208d44b693a508b125b67048235031606344b68435086e396472883c3005207042b783dd0822103c10953af831606340df93ad80524ea61e28e54a74738ac1298d96a7334e8c0c5818d275208c41198d61037e4e6401453ab813217c420d539984664e6296dc18d0312035c12892daa7530cec1a6824b12e925b60c5818d12da25bc01453a7a74e10d42188d6ca74f35cc21b8e9c92eb062c0c6897112ea00a29d2c3c312e200a29d1c33b069a092c0c5818d1af24e8401481bf1c3608bc4b853a1878a3b0a9cfd16b111a175a4b4c18b031a25a44b28028a73b08c46b04d6b831a062c2d881c11ad64e6e9cc80289ad706340c591751ada010c0268d1b1aba0fcc2ec8893242200040b481fb1ad54e661e28d6e8dc714a41b986e28c4f07bc18a82168c37186c3138582a72f1ce43008508828f050c0a38028a72b14cc39781850a2620e29c9c22704e94e461e183c708a14e3e31286190b054e3636a86e10b0505261ca8543029206729c5c5310a6632a29c4c395027606629c3c543027a066a9c2c543027a06729c1c395028a066203fc6a100fd4e060d688de95e30fc479e4a7596e229d40d48af114e1122e28b86cb0e8a46f423c848a94eb29d463e4af194ea2dc426c8af0a677025499d537986b209e49bc537f812a03aa275c5a903c510a6275842909114df61cd82778dee15043b4427384ee0d04139537b812a086243dc50f261e21ea9bcc21d04754dde05480e2a6eb18ac228536f8cb64dba9b9c0bf01c54dc629e879126df0e6c3a6536d8a4a14f43c58556a6d70e443cc935ea6d31dbc931536788fe03ea9b2c7a924c50ed6195879f07694d8e1c691248e131e641b785250e121d2a9b0c36f0f4a420287cc53b07121ba487c535f86d60c741da535d84f6087430880af04754d6e7f781951f314cd699a88bca6b319349abc3890a761d729aac3910f1a0ed253acb7114ea2c140d38cbca62f118c4624a75a62e29d29a0c38d22451f9e1b285150d961f9c4619340a6a70e2c1d853518a361d0a360c6c109014d3e1728071022d4c5613d9314a3c7478c3af50f9825e1d7c87c8196a4bf1e6492f534d863e0ed253acb7124b24d3450281a714e94d360d181ab1611) (ReplayFast.packedGroup 6 0x1346ae8bcf00021c7c0ab8bd382aa357a5e7c7c524224514449826b1e66466c6c08d7d0b6616d42fd8d851aca1af48e94bc9a4da466a5d9c02d0b16466c4468893228a48441e980010906055c15c81651b812ec669d80eb14df06242008a74932b06242398a7492db1da433045f5896e454a258c44900fd105e6c28e231e06175402d80571e1a39145d68daa8573062c026811a839317ec8e9417f9d9e3b4c3828eca822706fc0e0821080a7168c33e400d801a39740e485b700a600ac6b3800b069a0cec27b811307da05fc69783f307ea394472c8e5500a2013c22482451c1236e41ec849b0bea073c3fd9211057215c4320863d0d5a1d2a0bfc045008239446dc83ef1caa063c0bf8d95012206240aa8de302b206544fc417f81ba39620aac18b031212e40a64113801a39740e485b70056359c28384f7022601140218041082e39447048db91cb2114c8cb843310aa1ee40e7919f1c9605fc0aa810101262c0a0aac09314dd044e0068e5d039216dc0158d671a5e044c03d81550962392a2dbc58b0b1a39440288e08896312c438a8e6c8963484444984358b66176a0aad21111261f148b5914502aa39442c591971cb2176c2d88e6524ba39520aac051009e38248cf8db88227062c0c4805b00b239547138de30b9e485436284b902aa0ba47288e591cda10cc89e4053839200ac00b8019001a39746b3800b031a06242c285a30b4a16847288e091cd20234697805307e612c4241811307a621543e687b90ca2392c03d805b00b210d2258ce5d1a5e0fcc6978e0903120864109817d269e04746f1829d039e1fec90884b0839306340c593ad0b6e15940068d670382389c4b683ed1caa1b1492e82c71bc639946ca8061039125b60df81c10426105e0c4841714e9245e0c5818d0afe47da412c5a3081a19f622483dc8beb127424d8db9055639a22dbc00b001a39740c6818b275200a42b7857d06760d340df82450382389c2da85b70aca17d41f683df1caa130c14d45f5837e07041098189082a29d22dbce591ace141c27b8e5108a60fbc7c2866d0c7900360c5818d001a4eb40058599069a0cec27b81bf0afa09142db86ab0c760f5638e83d48b6f003400585991ace141c27b8e590b6e39442298433139116de0df8e0906760d2491284131b720f7c24d8e69058a0aac0c789168b1f0b4c4ca45658316063492244858ae2190221acde3269e389a006c00d086a39441de802b002e006400583490a0612140268e090376165c2c78e650e3a1c4439491851cd239b472585f50d7616dc32887b90ac91216005858f0909128e0e9863c890b10d47328db91ca20cec27f834309ee0d24281871d0e461c443948e69094639c43a68e6d1c960b0424287550552313a21ac00b069a0cec028804f048a003421a8e590b1e17bc7328db91c120cec27f834306921c7473482c50e461c441558e710e9a39b433e875518ad163e00b80190692140c269c5fb230910d619d84f70d56112438e863f07ab1c8c3a541c98b724432006c5c11ca9002e4b6800d1cc2359c0e48e5100a2382411a804f1b720114697802b039a1fdc3fd87d124220f5472e84d31cb210d41fa80b1001601ea269ce09039a1fec9088d2f09a6395415cc6c50571134e72e8e09039a45ac44685910b5e395492e8e65098b19bc2eb43d580a2359c027833b069a092c7048e61046a36e419d84f706921c7439187511cd20b1473882ab0e7a2eca15cc71f1bc507260068d671cc225b42c78437039208d470480431a5e00ac15c83d110aa1f340268db9008634bc0c581890002055c0ad8de3029a12e472a42b987da0fcc4128e5c839313dc28383cb08b200346b38e61086e25b419d834d04960724021804d1a5e36e415c8e4b02d228bc1ea81d717510f566dc8abb09a6041c5e48bcf07e6131472e88bb1ca90ae615c8db9056e2ea410484d31cba0fcc5e442b99b720f2c27b85031cd2128c78841c989ee141c1e58459001a359c730843712da00ac19d834d049638240e4805317620f5415c87511cd22f5439e87271ce12ec670484370b1e07343fd821910a60f441f68825a2ca39521eac17d086e163c08e848307aa21543dc81cc83932aec020818f1b71003600681c91d85102e0c48a74839300344b688251a8e0724047926e839300344b688251a8e010c70d939d03923a946bc8ef720ba102c3fb882317623b9c1f7867b1db64ebc06e8da4976300344b688251a8e010c70d8d791dee48a4205c1890baa3b9c2058a74904b00344b681c91d4a35e40158bb11c3601344128ee707e621447618dd31dee3ccc5e9888b0b9e19a49d98e3a9ba74e641368dd31c752f4e33d85b11f0a3b6c20082c6904b20941f691651d8520967528dcb104a1f148a2826b0e3a3bea5d8cbd31dce2ec47614bd3a0ba1fec90883f31e0a01ec2ea8da500b63bdc9cc826d1c752ec682e87fb10a648449148f052402369496c8eda839300ac0288045009e4e7470d8d471b96072438f8df9176201e402d8ec3242a38ea5d8c18b0312055c0a684b91d85209638f8df91ffa3b0a38fc05902b601e20e4cd790f8a45ac8d692eb039216547738e870e3e3bea3e7c09d016100364b6808d01d6209419d834d049625b400687cf0466141c27b8bb1079610dc22c8189168e2aec19d8343034e06945e88bbb0aaa0eda5d8c33b069a)) (q (ReplayFast.packedGroup 6 0x5e61a6893f11c200dc006800b068609bc6ad8179274a15dc4b28035045e359497587f70ff61f4442987ff232e4e8a3ffc5a3008a02641ee84270f9e366402285650ffd35966d082531c6d259670382531b2115de2fd922e82f300346ad8343069a09bc19d893f048a00dc0bc857712ca244c11780af1c26260c3ff91ae82f3238401b8507031613dc0c68d6108a605e44d44d61831606341e180450051356e01b8c571add346e3c3874a98af02342b2809922bd26a60468028931f0d341a1898e927f23840c6818b22ea141c27b8453037e00dc0218179005124ee47e89310346255a0bcc3c5006e0cec1a181891ade3a642198923129e063c0d181a51b8223c44d481790761238601b818b031a3ae41e288e1121f06fc021802891c335cc01b800d069a062c19d818d03120914127822f011a02544708029127e24440d188e291c3062449d890f0346238261dc2450c792fd62cc85fb0d3a0f5431d4037806e03aa233c68108cd2f560ff8e2e97a71b3c3a54bb18d9e08aa537c07b239e1c924cace3307e238aa2b1c05b24ca1c9215ccedf07e23aa201bc03705722f5201bc0370ac63af24c9c18b009a0ad40be81188ac7158c070498f84e24e623dac02d006635b22b1c33b069a158c12282b9031a0d341a1818901ae07fc13845638572158c2f9800d069a0d0c0c493b704e209d40ff92d904061ed4391846d14ea06249df8e13045e262c4c6cbc31572069c5a2498b874a0eac74a47b586760d0c1d8456380161aac251c3d50c7d02c68d080b087ab0cec27b83d4887f00c40168d60860f0fb49378ebc857300dc15c925d1d790ae6388800b0d4217ec27f834305721c8c3b442b98b7a198201bc00b069a062c19d818d057200dc183843f22ea0914258443f87da49bc69d83f3179d0c1e01b82b907da0c1c4ca8d3a860f0ae401b83ed07ea265475c40ff81fe0fcc1fa8e9c81ff34fc1f78d36806f03ac15c83ed001a002c01b80ff07e610fc6b08d6d1ade00c42d1844922120f6420b8d5d0936356c6c08057060e055c0ad8bd2887f03bc2e985f481df141c27f84f70a06481c0778ec681ff00dc0068d1b1a9634a4077c67b0b6216349cf92ea806f0ae41f6800d01fe346c6a5867b0b6234ec20b8d1d031a062c0df83c500520134690809d22ea34dc01b858b077a48147fd916122be354c69284a50b9e01740778d2b0bae0b6c2b140ff831a062c8ba81bf07da0034005834d09fe0d0c1f98d6d1d523a64016867b078a00a40268dbf082e09d46cb80ff013a015c12b86ad0e9a3ad41e292051ff63ac46f487550e3e03bc4c9898f2319105e1a68343031a062406b915d058d03fe0268dbf005a3aa41a6834304ea365c04e805704ae263456a898b03ae2fd407f81010f6a1f1403c42b9801a2ec420b84a314de10fc15c843f082e2f561a68343031a0624200915f0b9e09c49da41339b4e373c6fe888901de056c71f8133059245525d9c05700b21b146c642b9805a06340c5917503123b1c74c8f330b162234449914524220f4c000807b0906055c02d8059057238bc6f68dc1029605a49d3443f882e06340c584a322ea2f3c5d8800d14de00b4005843f176649745ea85af0b9238bc02d92db00f636643e1866911112f562c585fb0cca213c76785b3243e00b4782807b1b32016c1368e2e976706340c59175179e162c2fd802d0b4a4974769868f176616bc2da86651c5e09441368d991e0a1f143e3914510460f44141842724592f3e92e8e9894df2f54006800b0cf62f3a251c417001a128c33d8a6f17ab35f492e8d6e8963168c2584a6f801a105c5d88a6f1c45128e20b800d1762174c2518e23080217d68ab8212894735842c680311ade49746be85b10bb249a45ea4417801a2ec400584a31ae61a446b78bcf1ac216340188bd52422224c2ec85af0b6617d420b44a38ba6062c0c68189187645d42518c4f883629d2251c50709ee06340c58c3b22ea114c00585a5037e10fc1e28029189e17ec2514c4f801a2ec461d8c4f0d223592627c18d031645d476f8e9d0cf636aa61dc00d1762388c61d92eb0baa1fec62792110d22315c76f4c3b801a2ec4711824f0d2230ec70f85b11f0a38441fd840a987700341278bb11c46315c3e29145232e38441fd89958832039221fc00d1762002c4ca843f1bba30ec711c5d30a0e13fc27b8503240e3c0c2ea805b00ae01647638e2f1b3237b48fd82e5043130ee2e98507031613dc0c6917508a6106c74c8eb9037e062c0c69197086621544de8b030f9a00a40eb8001009a30ec0808dc09bbb002c0068bb1132a10fc3368189189e37747118e1f049e16c47c28e1107f629d2711c995001600345d8843f1bba19b46b2cc4f078a062c0c681bf22ea00a40268dab1d5236fc8c1802d111a224c8a2921100021c7c0ab81551ac936ae1e2802d1c4622344499145242236ac8cb80010e3e055c0aa8df09c473ccc8cd85af0b6617d47864ddd8cda180c62b4dab831606340df9175005201346e291971b7d35960c5818d1bba37c48ba91971bd1315e01680011e0a01ec0ab805b00b205546ef8bad1b19313e11792eb1e061fdc3fd805700b2208c9088283000209440ab81552732363221fc66d1ade2f3c6b0803117aa4844449843e97ab000403d815700b22f4a5e7cd6f078a062c0c681bf0b4a45d40148d6d0056) (ReplayFast.packedGroup 6 0x39741f98e50921f16e439281eb04ba3652062c343001a01bc1a6807504de01cc02a80770016085c6008993187603147328e511c4e365472e8d6707e64b72062c0c5121e369c6d08d9324f6365a487c90f0f86484433488931a8e222492d8eea9a8f38dc71f8f331c5530ee1fc8970932717ec2e386a10cc9031600583ed12e21ed461d80c507e638ac6f48993111236fc40392110e3d031661d87b51aea37d471b8d65018930ee6d083f31b2d300603b800d139301bc07240c5813a03143e189930e3e371a2b2cd9d1be235cc719890f005a02741298564921f0004782890e92e3112445549578bf61a7491f4953808e038a49fc7210e4e1d2a487c15f1abd20264a981a512511f563ea81a5035a24c23eac91f034e26ca2bec94d121a06cc4ab456f831606342b743fd867613dc31f863d0b421d2a060c18b031a15ec2be8028806f1714332400b8016030476d84011d85002e00580371802369201bc7d507fa3a94005801101823b6c0428037255620242d58212806f002c04280368fab35840054565818a1f0a1fec18914ea0ff46a383f300663b9c761800b00e637e40108011100638ec0378da500aa39842b287291d0d1596129816305a2405c8e781e687fb2724005c00b07fa3b9c0608edb069a062c19d818d0312037c6a38a7507e63a948ba804b08961f521fec0c11db6459c76140c19d8603044b88d7900960ff41ff80690ac90ff61fe845d01d1200e0c5818d038201d401440c18182117427b850708a20ff44b88d7901d20d3419d818d007e1f5612380bc8e27165c01e91cb23590ff673080c11c3625c46bc845d0a0e0d340c5833b09ee0634123871301b2351c0188ec300de200c05e802908a2070471d83fd07da1f5420c8df9127e3bda1fec05b0182386c018818914ea01ec1fe92111dce224c25a48039d8601bc0608e1b12e235e406c8d470062062402580471d4a372c1f8816514ea00049088893080e3b9c6e98f331ded1c4e27b818d00324e4405e40c192e235e40c5818d037e012461d8ec300aa03044878e3b00d201bc0398d471b4a37e44018ea50066398412991c100f63b9c3e1866903d6079c2dd82d11e021c4c743480380e601bc0348d4700aa36946fc80c1121e38ec4b88d79009235b477385b523a23a1c730825311121a44401880710464844141807b045a00bc88e82b51b9535b66fc8da51c760d341a1834907fa0824730826f1d0e0bac12982d117f503064878e3b1ada01546be8d4707ea0fc43ea8ec31dce3a946fc806f244a36946e5802f04121c7c0608e869afb27246b6c9711af201240df818b031a30ee9d08028921f30ec6a380672742243a61dcc3b031606341f88ec31d4a01d48ba4c3b9876358603a8ec29ab7058c0004c3b92e235e402481bf08ba062c0c6917500520f144e181fd03fe106a4b8c9711b4a02a40058c0180de3b0a5e4c05b00f527361f78f84921f062c0c6890e92e32f246a38971139301a476149719792351c22e850709ee02a422b818b031a25c47528433139227324b8c0a9069a062c19d818d1ac245d449289c9049a02bc4b849cd939a2c3c0148041031e372a5e4c0bf08ba02a403b80e48fab0fd47618ffd1dcd04b612e85b90fa903160de87d30cd207ac0f380c50abe04b400749a987ea16d422345658aca457a4c8c99116ce068c5304991835e0694510498980de4e624c3c5870bb1261603680d6930703fc5e48e9c92eb147c1b4874292d704bc3748e00927f057c2b1491780d23662489d2eb110e0a0a470c84f024519f66958d2f069a0d0c6a5827104aa493c60083a70d52355a2bbc25524c21c92269c01f00420d2428185bd09a5024e00680371a3a01bc69d4037817e0382006c0370132002c01b8093001a0d3419d8343031219f42bb824503aa074c3178623037e07f42b289170b06037447045778cfa002c01b8093001a062c0c68577037e010c0fe80290aca0d341a1818901ba11bc470c46d04de48c49d2898910a724540d389428aef00dc0068577011a15948af87fa8f7300f42cb885320b919f601b808d0316063433e856f8ada15bc014467d801600dc049834d03160cec0c6867d005215ec3dc86ab041630ea3dcc7b9031a062c33e80290af60f1400580370126003419d834311c201fc31e86ad122608040fe83b30ff624fa4b4c3a7134d24fe4c5896a92270d341a1827101ba4e9448a8969015e2612470c18d031619f40148565001600dc049800d069a0cec116824503fa244c1a6834311c238dc1a6834304e23bac12a898692270f1448980dd1c5e36647638fa70cf646fc9d749138aca0d341a188e18d42037413792308f7306340c5939b0cfb002c01b8093001a0d3419d84ff068606fc0e0857d048a18f403f86ad0e9a09c406e93a512d226444898983015e35f46c387551ade45f46c244118b460114208867c82f31e7c1db4093806e05e40e08093031606340468029078a3ae2049c03702f207046b0800d03160634049820503fa1ee41e289a88f731ee475e4853a2820f423dcc50709fe13dc2818e99232e21543dc92eb240d1ffe1f78e98812700dc0bc81c11ac235b40c482051aea0fbc3ff809314e91ffe0c5818d2735122e082848a82f305e44c78179001a00dc49f833b069a09142bb87fb013210623fdc50709fe13dc2818d6f045e481a2bbc08d12e9)))) (q (q (q (ReplayFast.packedGroup 6 0x11c0c18dc684b72eb40744183806601ec7f987c51d02451413587211ddd04ce0638ea101df165c019818d00f61c4c3e2822d228a128405e40c7801606341e185a30096113c1f080bd045a090c70b80c71c6e200c75e40c78062016c03d87c522d646b42ca849b1ddd005e06280770016063406383c5002e04cc0158033006200bc4018d6101de02f425a82430f9504ce00b80c7018a002c099818304b61fec0c183c51006012c5e78e9c84b703140638133078a096c401804b008e01247288ea90cf626a212dc0c5018e005c09981830016062c0c6825b22ea12d41278edf1cb238cc2c685b684b7394471583fd00b6096c03d44b58b464b5212dce51274a1fd20c1c00b1ac202a40c1818d0022015403a806f017a20dc12183f91c2201ec68c8e2b04b6365a099c017018e0314005834d068606341e58133096a004402a806f04de20dc2268993017a08b4121807b0e2638244b287f4906f39644278e32896b04cc00b80c7018a002c25a87fb906e38cc02d87fa906f0d341a1899301b609ba3fdc8370b6a1fec96d884f9b3a3bfc44447fb80160d341a187fa906f002c1a683431c4e396402d85b50ff7264c96d826e896b04cc2c583cb002e031c1e280c500ee12d47138e5900b61fec02482128ff7002c226818b031a00a405e81bf045a1c4c70444b587fa4e9425a805700f61fd63e192110cd2224c8e28d46896b364c25a85b780b622ba1fec077017e12d406d85b10cf638cc02d89828267031406383c51006012402385cf00ea162c00b800b14de04cc6dc8db11b8a3ccc2268dcf0bf62eb43508d8b00ae10d43898dd7045a213c1fe4133818e0f1440180c5008e01242c58a6f00ea005c03b87fb0f8a1f0c8a2916b0cd21f6c1e98133175a4974074413380ea0f1440180490b1616dc0238077069a0d0c41b82751fa2086418a82e50266382472c81cf0802041c50241338b9e1fd403a8f331dbe04cc20084a5118d20de05f84b51e66036c72c47fb82ca00023fac0571766367225ac50709fe13dc281917101b63b7a00bc0c7018a1fd43fd80110096011c0248017096a1a4441b8bad1352162c2ef8a6f80222234449914522d648441e9807b000201640ab85b702aa36ba2dbc5b71c1926a60c48e111b7e163475485b10bb22234449916b2422467c000871f1cee055c7468de8906f117403b80e88b6f04140e744b58ff616dc06280491c12012c72887f5008e36e47f98e4b02ca00043e2914504d61c8473440178ff600443fa80c7002e01ec000805b00b2055c0aa8dde802f03143fd8049008e012c00b87f5018e02a4908889314de20dc02d84b4906f484444987c5228a0f140058e271c56351c6da86910bf6171c135919b1c8216cc2d08e450d7a160a25ac58d0f8a45ac0e7888106be484444987c30cd2060c25a89a9238a345c33c821d04b620da537ce111c12381c2c586910b6a17623fdc7f5018e0f14062800b031606344018d5f084e113c6b68d7300f61f143e191450cd21fec8d18e111c5606fc444802900de29ba6b9c18b031a015402d8029037e381a6b6c0c7078a200c6b2c077038e084a6afc0c7078a200c062807700160634627c0bd0486084a3fac0c7078a031403b800b031a00ac0198031005e111c401869101de113c05e822d0486381c92591c714de09444c440ef9c2236fc2d2824303c60ad410b40c7818a01dc0058189018e1fd40158033006200bc627845d01de063405e82431c2236c42d1849d07c1313e03b800b031a358405e82430f96209470847f5989e357c005818d1d72113406d80bd1b3208b412180571c2601ec3fa8880989f357c62787c500f6000402d805700b236647178ded1ec60b940b58e7a989f45ac627800b0a0e13fc27b8503031a113c05e822d048622049034c4f88ba01dc0c48c4e9abf0124023804b0312357c3e2807b0002016c02c81571d3237047098e2f1bda162c7f98e8d1cf5357e74c91450b1637047098ff304d639ec3908eca8ff7109c226844f1cb2468c7284447831a1fea063c0c50316062406381c11caa357c76385b10cf6111c799858b111a224c8a2921107a601ec000848300aa01640ab8ded02960b9473d8169233a3702223c00b0316063474c83c3009600a43e98055088d3586226844f1d39357e005802b006600c43e9c50709fe13dc281818d240e1f4c74c4a6f831a365c3e98d908ff700ac3fd40c7818e39523fdc0330062394470487d3889e10fe12180bc818f38bc0638ec681df29d4227841a818f16d402d91c2818b003406280c700da38bc00680c700da10fc00580c501de1f4c3fd802d1add1fee006805500f61f0c33491c51d8e095472a47d3801a015472e8d751c6e3bac0168a6e887f0314005843f01df03bc3fd8ebc887f031c21f800b0bf60034035806d018a015475e8d6f1c5e37b4016807b0f8619a48e2921304a200dc767443f80161a8475640c7818a003402a800b087e3af472a8d991ade02743fd8f050f86484433487d311263e9c71780c704a2095c76385c924621a846af474789fe0d0c1a4850304561d1c3b44d5f9caa4a0475c47fb87ea3ae41f683f312e23a62258c58b07a110fe062800d00aa002c21f80ef00f61f148b58ebd1caa1fec4408e1281df475472a8ebd1ade0fd41f98eb91d3212c407740c5801a01dc03a80c504250fe61fc80529803) (ReplayFast.packedGroup 6 0x1940338e2f1ade37b403cc5b500f1018e0318916802f005c75e4079813a065445940578132015a029c011007e003200fc26b05564afa00bc003067613fc1a18349003e005c0ff83d50e3a081410187110e460afc6978d4f1a52355c699876907660a9c1d38c3518721dc461b4017803e002c27f8343002e17ec2de87110e4625b200bc01700a5015e0018d3a80a7000c3918052803f002c34e86a90006005c00f80539caa263c1a6834304e200340c5833b031a34ec9d2803f076e08344c5897f130200a200fc2051a75005e00180851a75000e00583490a06005c062801f07da000c02981c10b86015c35581330786462c993861b09361c4411540578016031400f8003002e014c06380790b3201dc27f834307aa080c388876d00ae07d4036807101c213fc3888503097e0cec1a1872307660fb441e81331cf6113423b84d9131605ac20b405787da00340608056818f0fb42cc85fb0d3a134c1ea800d00af18e441e844d0265014e005801700ee014c2698bf509460032029c00b003e000c76383ed00f2005c03b8053026620f4912800d00aa039403580c7100e484402b802d005e3572063c7251c5d015e6e0871f1bd9014e00580c500063b1c03c8017087e38bc2b1816b0e5239ea001c003001a01bc4284003803e0fb400b800300aa4592001c3c5018a200c00b807703160634001806f005206fc905400380160f140628803002e0d341a1826f08ce0f140628803003e0fb4005883d002e000c97380528007000c0198e2b1b2e04b47544053878a03144018079274a0d0c1a6826f003e0fb4005883d0692014c4ca82b90ac6481417a805707e237a4758808185b62ff202bc15f1be1014e00583c5018a200c00b8077031a12d200fc0170312020400f840314e9007e0058017018a020421f80530d5601e42cc8e9900ae0034010801f00aa01ec3e287c3228a19a4063806d1c5e1c9476385fb0b7a19842c18665081e094431c83fd03d5031e27f84f70a0e140c0058017018a02040298e9900ae35bc03c843f001a015403d87c522d6417490387c30cd20c1c763890f17a9015e005818d089a036c05e8d990486015c0778e12810301e4062801703160cec0c68189088e031c75c8081038207fc709803102fe3b1c34081831d3203bc02a80570052366406b820323b239ec53a83a50be226d20c1c1c10016062c0c683c3089e00a405e805500da08b403d8d990f8e095c24a417f818e002c00b8447010207fc70985c3038201e406285990bf61a740bf8e990786113c2c181830c7105fe0e0818b06760d0c0c6859701de015402c80291bda080c1d88e7b074a05ac7f988ed02e23702040c079018e3ae422380c50016005c2cc833b06860634717805b082606fc0e382430fa6082405e80331cf6109c03d87c50f86451433483d10e4a02042c98ec71d9e3b2c0bf85fb0d3a16f435e87050d260e9c2c183b31369104e0638e2f00b6111c062800b1c2603bc74c84131079119e2e0923a888f01dc00689c9018a01e4006856508ce015400f80210016005c2cc80771ade00b403d87c30cd203940368e2f0e4a3b1c2fd869d0b7a111a2b2c05500423ae4401807300de1592233c427001a01dc4e4800d00aa01e400b800b1ade134c016807b0f8e218423344138826005a233c4671d8d111e3308639081e160a21fc0310066063402987b51c22113421f41838b7a1a742fd857f0b02060a207c5fb067613dc3a3876102450c1e2de85fb0d3a0d341a191a9001a007c2cc85bd004217ec2c1869d0692140c183822b0d9e07fc8ea863a860f007c2cc85bd0042255a03cc0791ca9014e207805280f3111c1f6830700de01cc6f183c5018a200c713805b002e1704005818b09a639944878807242216dc6b3802d00f21c7c0ab8db90236130c1f145b7878a200c03b818d248239441f88e59096b113405e84a38e52090c1074447860e01bc6ca83c5018a200c713805b002e002c2698e6525ba243c6b38807088e49aa183c3c5018a200c00b800b0316063400680290182490472883071c4e0d0c1a485bf1ffa101c73682f51bc60b6c4cd43078b320fc472c86ab089a0f5431c40c58016005c0628307002200340c480b70172128c2f68a748947128c00544a1836606b44fc44178312294c50e8a6d12d629921f0c1a714050c1e008800d009604cc355844d07aa02dc31f4183867613dc33088e10e8d04ce74c83f11d71031606280c7802e06242038a74818b0044914801780ee002c062801707da20f460080c707ea0fcc07f8d611d3204cc0adc011009217d2099c3c50016063440180bd1c56036c11682430b6a365c70888830062441c44040c7802e031400583ed107a300403b818d1d420fc475e8ed7078a11340638803189d031e1f88ed71d7a00cc1f6834d0686004402383071b8e3bac20b8da104ea015c06380790ac61f0c71b87db0b9e231c7e886c5094a0b249238df4818f055c0ad81551be9005e00b8ebd002e060c71b805b018a39740638ea10066002c0c683e1002201bc0998da100f6385c3e287c30486451433480bd24460ff6213926687c30f1400b80c5031606341f08e17037e012401443e19aca060e00b80c5018e3a840c48ebd078a200c02380491b8e385c2cb8ff303063a0402c8df502ee3a320c1c017018a031c7508ebd078a200c0248e170b2e)) (q (ReplayFast.packedGroup 6 0xca4999475f8a6e1d7a6c2c31706da4d4a594c105165136061b185929afb44ac20b4d7983a6024410c4d758f3e4bf26b9c529259935be67a8c170c9a33c2331c5670cc535b61c791249acf0db48f04d6582560cba6b0c36d076d357e1bd837f18f5357618b82ec8c6314ac318447b842211ec10b46318c62355e36b83e8877714ac1dd874b0c3e18c49524d538b82160a6a7c33705dd352e36c83e89a8f19143c38ff69a871e1c48b42a1854a0a849508236853f0d7c14f4333904e0cca151c2a3046d17ce2f982169a6734cc0fa4d3f872e1be43c987689a770e2c3c986f921e934de3cb91ea9a670d1c1ea4d2f861e4602695c78f122d09a61a980a384d2028a694c3810c9a14dc965429f8fba1f8c41a880f053d11ee02184ea853f0cc414f8236865f0e1437491e5060d099e14c86d108f5098e133832f04c5349628f8107267934861c683b28dbb1b742c1465d86e64b3a11cc359047116e632e85b89a3b17243304d1b8022046a68cc2c1009a0afa68bc43923ae4cfa669c36b23b131d66a8873d1a91315e3098cd2824f04ac0938b8c989f47fc11e4c3783e609ca3afc6e90ebd30d62b8863a828b05140a080288bf31cdc2fc445b86e61b6c68d40a38146116a23fc47f0a1130061cb934a97eb14dc6744bd580e605425e8c2110432019c8aa4bcf8082046a5d9c52b0c561d4215cc387102a0ae2440c11511012eb63c9891694df170c8aa4a05870e193413249c9871e44024e1c52708a126fe1c88797076526d62f786b893530e3c891499b8cae1d9a4cac5452231264e2ba857b0cc1263e2e4866293171b1c15f471388fa1bc436987128e1f3fdc38785be931306740359100930f22dc87b8306829701940a545e38bc6160a4b6c2cb12d9260e464830693031204284497f90561f724b6c38105a60964958496b85221be4176496589024e5a4abc06502a1077e0ef80fe922f1be40bf490f8a6e1252470c2b5048913fe31484fe80db15141ce806c918f15147fb817f033a440432286e7024a02fc88748c583fa09ba459c1e505e122be1b9879b02ed227e1ad835915852226316879b02b5220e36f81d9058503067fb8653018122060eb82c290c30794428c0bf04bd05de31583ba821f05dc0ce41098bde1ada002c10f000a0422427c65b1fed20de45c931e900713bc99547ff8e7208941a947fb86e2077c36f82be85730ae413043e582720f923fac60f043a08e234ec21d0d391f6e3c7917e8fa717bc0e882108f9722e43a1474181aa1d023dac1c705791d862a2910a8eb314b4284406d913e01b494447478ace494233ec34706720d3433e474181a600a2398c19d2236054238fca5918ea04a45b14713852a08aa364c1ef05d91af63078bd08d570a5436991888d531b7c395469da68a1f7233ed121253e0d4a32ac37d06f62ffa2fcc29506a517d601181508be305fc01b8ff685630ac41a945bf8a8a0e743b645b98cbe160a2dbc80f26f1164e30693508b031914130457f8522111a2b2c6c91109158e37986fd0b05141e0e8821889ff0dc40ef84e98442091a271c6550cb2160a269c387262912d61b4930283071de40c144a38b6a261a214c4e3085112561c39330891714c487d44358b1210d200fc595003d119e1b1848a876b0dbc1da444d805e1c7a223c37126350b8607b82e080bf017c911443f8e6217e2181c15d06050c1e1c2830682b70dcc0ad415580e6055220bc5170e8109ae1b79354807700ec135441380ca4092027c04f24f9103e1c79162810b169404240538b4e014a205c075118d100e028911c87fb0e3c9c243d583de47e2183c537256d0bd629e83970ed10b663c78ff6857343dc3ae875909d20b6441a425b86820cd412342038f4645320fac39321ad060e1bf864d04fa23120bfc545073a1da20b6c13b072a0baa0adc6db0e9104ce1b7838f076904b68808a7481ff0dc497a931a81df01b48f840e58c6e0eea063c39b0cb61d9a062c6f5247903061ce85451fee1da432b923c81270e7490740858092090c0f140818b420722031c1f90339017602392372419015e02d91c480a7013c94d402b80ca03c40b68150803f0aac0e7401780d6035a001c003002e01a462b40038006014c1f6801707f634dc2038d430b160f1402b88030056024c0238d21009234a400f8d4f1a5e01746a58f33111a45ac8cf87211a650176001801700a6015c03a840104b5015e1fd8d37080e350c69784011a7e1a441f68d2b0b6a47048cd8d1d111601bc33480570b8e26248a98251097207ac0308d2480af01bc4c74053800634bc0498017078a002c0c58343069206340298d431ffa349402b8d29037e01240ff8243041202f40148d2b17ea34cc175844d00aa352c1688d3f0d0216e433e4057802e000c0298d432552000c005801700a6350c7fe8d251a5e024c1e2834d06860d2468e805717ea352c13a825722ca481403a8d5305ea020469540579ffa349402e800b107a34dc01e8597078a08b405b91ad10061fcc695866924461c942dd8d4b1aa6134c2df40538816000c049800b107a34dc6978017078a063407f844d01b634740298803017a34ac11682431f4e34a4400803d22d62202029c0030126174c0ad8017800634ec00b80570016014c0318085001a20f4060818b031a26fc4e1802881831ffc75c4063802e037c00680631caa) (ReplayFast.packedGroup 6 0x10646ff43f9a2fa37ba0f5c5b50e721cd403092c3242607ac3928e8f1d26094471e413d83fa38c404d84fd068a1024763409b83fa081c44e8e2907f222348a2809b0b5e16d409e8eea860b12e4853413d86960d140fe820722fa0bb41e287390e6e06fc6e285831c5a16a4721803b1b6e12e4015409b827a0fac09e81fd040e227471486690e721cd418284c90136095471e8ec8813739f419e834503d20b241d883a50136059c6e184bb005513261a78737068a1cd4128827103d217141648db4860b07f4718409b980a026c51d413d83fa081c44e8e2907f222444198669008606fc781813d1c623e9c6cd413d9cfa0d2c1a282ed067a1cd41d883a51e22391c18289a7027a026c53686e90992299209eca75190a2974374813d18fd269e032815702ce36dc01581170132269c0648146860b316c18281671e1a36da788ced105a6316c18281671b863c36264802a8e7f1b1c303873e9e0b171c3354e298cd238a4727928f1bca395c781c409259122760fe820b1116227472f8e290b6a4a0c73585db0b16485c7294f018cf23bfe72b85c71ccd227644581fd04160fe444e8ec09df70e940b38a529def1ce439b81bf1b8a160c75185a900763bc271ec5c50cd5371639c8737037e0f0c2d58582913b082c44e917d1de5227610581fd040e38f475183bd078a38e474187390e6e0d1439a834b037e1b9c2dd82d305da2fec2c185850b4a16a47748ef10d763714776889d1dbf0944335489d9c720b4c2dd806903d2201443b889d0dd9371612a85f71b892fee71c82d3069e0d142e382711dda09542048bfa9c7b0f1471c8e830e720d3c282873706a213f41a284f5069606fc2d583ff0b96160c77982ed0b8e0b4c1388eed04aa2fea1fcc0430e721cdc0df8edf078a38f42d585830b5e171c45685df23061a4477c83f91dc138f61e287390e6e06fc71e85830b5e171c94391831d5538f62d285a91dde16d471e8e430d0e463a777c8ad25063bf276fcedf1dd64a0c74d8ecd23361a3c38c8ed49dd716d47184ee78bbe19b43334edf8e721cdc0df83c30b56160c2d79283242e3b32757c58b0b123aba3d2c36f0f493b6e1dc8bbc9daf010c1084ed3910e0a1a767d00d0a113b2e08d935f02411d6e3bd875a9a431ea418f8d2092a701044a94ec7833a29d2761c3730a4a4cda75ec53f071e067275cc37122261ffc332486f90de12ba75ac77f0ee23272758d07907524362756c39d03393aa61b58e3b0765346e00e8d1a9d4b0dbc3a447a58f4a1d2a6b2c28b1ac93a861b787a5076d3a761b692a29c7f1b6c71f4e9984fe0eb274ac62b1ced3a3617c83ac9b971e7c6e54e8787361d9a740c5c107c539ee3cd80e49cef1e6c294461f8c3e4b82738c72f043a479c24a4e6d882e1b2c99a4de9a0820fcc81a496b861a25aa3e9c3230fa50e0e1ba8de8832f0e0c0cb4bf58a662fd2440c3211101007e01c801e9cd30db494b4e65869a000c303833b0495398629d90e09cb30e149654e558bca4612728c38517f1237e728890d0362237a728c1a70356236a725cab1036228aa0efc59b03bd01ce25c807298070dfc1be837b180525360d5894c9c8b151c72247cb86ba1f2a14dc4db099a0a6a00dc01b002202f2722c7d5129a06cc4864b918a6614d42988b9080e701cc14d4d8b8b9e160a14ac2951b1539062b3829a9c7f0dcc3a84e3b867e0cd415f4e3781ea046a719cfd1042d38be45583d9200a169c1614e2b8b3a0f7a16fc38526460b7a713c5130a1e14345884e238a561142552c1bf1549387e05c8028890b159c2424e1b8a22144c2878b18892f125c95c4e178a22144c2868b2c954b070410743e189420f842508a1d03622a92250c1b509410f860d583e09c27168c1ec42b386b60d641ae8ac685630acc15842938526044407d4e118a22143c5bb4e0d80d203a22fac01b0be9382618c80950bca1c7a0cbc539025e065a36ec6d10db920369a1880d0929352e04a80e88a5314a46a54e079696068c51a4e01892a44a42c94dfd972e068c59e4df9a2521d0a6fac28b1b551c7e0fb8216824f049c38f47b3862e07bc3d981f49be3100c0f185a508a137b6173835291070c8c44144e5873a245c13b815085cf0b9c27245e98a8a0e742f44d61872235826f4c63310331b5c3a444e581ee1392361c32103ae024410744e58d860712132c28b06c2061410e838104ca1f2440b881909ca1f7c8a1882d032208dc15282dc9bc70d8428c92ac9bbf06140c38aaa9bbb136c53a484b90960c1a6ebc35d05f2105c6e9d1112365373e10e8d288543261c426429f830a0a7c15081908ebf0e143af4b2982022ca20aec15d1fe935d61b7838b1ae9372e1b78d729b8f097480d42ad86ae0ab21eacd91188d0a5e14b83d49b8b06f491a81e89b832fcc17c8bfe9b7f0d743a14db9a26a1d126dac4bb0e0536c626186e48b97172c8db4daf88f20f342434dab843a0d7c3d8474586c61d1262bc5670b4a2f421eac31707a92f9689b85fb0cc51af635e8cd517ce184468746bd97ca183435e4be598ae2f92072c37501c9049e0938a8697a70dd45e94da783aa09126d2c37506a5368607c85089b3b075412445e982ea06722f1c5e90bc536661968d978bde085a6cac36d260d364e1c090c69b230be46364d8d870a478c16f4d8b8e1a1c641154c818d96145c0828c809b0f))) (q (q (ReplayFast.packedGroup 6 0x16240168ecd1dfa0fd42ee83fb107a360a029c05307ea17643488f0080a7396c75d85c700a63b8202bc1a10e420024334888b100e48440f68eaf00ae045c1fa83f31d3d045e2da85d9026a394c3488e9e80af068439080090cd2222c40392111002451402d81ed0b6a1ce4399805707da100472b8e9b0bba131401984b11ae23b1421385a500fb090c32040579d5e045c7578e531d360fe475580538cf6175a004c05b03da068400483ed07ea0fcc19180531ca6014472d40539f4e1c9402980511d360fe4755405180a2100a029cee11d7610646cf405180a20d3c19e82da805b161c2c48efd1dc630ec766400983da06840048053006600b2004c1ed001201f44499211026a014e02d81a103da0024029872500ae09447558e9b037b1ce439a8f04826b00cc5e4407d9d5e04d2029c5b500b6394c019858b005a39ac2ed858b111a224c8a29211246600ec03e84831b76055c02682b5023e03c40af8de4805b162c39b8733056e16a4372848307a644ec09a400983da068439c850506a213f427a81bf078616ac6e284110012395c2e385cb1cce39bc21a8e6b0e3645ec73a40099b8a3bfc0168e5b0cf20022016c8932422016c03d802d25a235a2004c8932422223444c85ab0786016c2da81bd0e7214141a884fd09ea06fc2518403045a01ec004802d005e35a46dd80851cc6161c2fb8617110a395c21385cb00a639bc35d8e6a89470ad49388dba8823016c0f685b503420824392841109923b8434884a3056e0ad47858dd10b1200bc09ec13d0bb1128e02d87250b560f0c39c850506a213f427a81bf09463c3c2e58ec88947016c3928fa71b52371437392130ba237fc03784a321ce35fa251c05b010a027c77c9175094603c44498dd1242249c2264c41103da37142e285c71f4e366c7688ebb24261a446f7860300d6016c2ee807b1ae200bc04f8f7f1b8510460f6805b0e4a104444992110bba132402b825103420d3c19e87350cce1a84968857784960c8c20144c9a5a235fa208c05b0e4a371402881ed0342082426284110b8a209477c4411898a016c3928dc50992171c20844c99b8a174461d8ef8898b1a1c25144119b8a015c12887351dce17421fcc739069e0d1439a85c7083209bc33541ed8342082471c8043082237dc0f683f885b74b44412824a83db0fb46a2805b1d821c9c38a87211dea3bcc77882db0b761aec0f6880510ee1bb437584a50eaa453c77643f986460cb410480431a8a016c72f87390e6e06fc1fc8ea3006601ec3e287c3228a19a43928eed1d820f142e385830b0a169491983d11dd2120c2188ed924ba3bdc0ed801d023e37221fcc3f9080510460d0831706460cb41048e390086351472f84111d4600cc76084c509922f241e280431a8a016c39c8737037e1f143e191450cd21c9477685c70b063bdc2c281db1b9248cc07892bc89930fc476c84b90d8a2f542b3801503c5131602181a10412351476083c51c72016c72f87390e6e06fc11681d50b06171c77685770cfe1c9c77a4411880638e41fccec1045a371402d8e5f0b8e3bb41fc8d7704863ba433a857687f337142e38eed045a016c72f834f067a02a4125857718761a0476c41a18086068410b430382ae413a0d0c5e5037e167c18181a10e721cdc1a287330e6a0d2c2c18e310e220bb476882d3134226942f78723133e1dc476a43b3876625a476a43038e721cdc1e28d5285d7224c90891de834339f439c8737037e0f140d08e830b3e354a0d0c0430ba6085a09ec05b24d9045e1f985da80fb0fcc03e409b8b0e1312021c043027a026c1f6820703fa0cf41a287330e6a045c77581a104e239f472b8e311bde3a6c947858b0cd2222c2eb866d0d1e3b542aa83b10f5d06863279217093a39f47188def1d9a0c0c6e14117808604f404d83ed040e07f419e84fd068a06841d8819d05d60fbc1fc85ab237201a404a83e122c2130408b42eb9be6396c71a82eb1cfd0fe66f58e2d1cf2394c175d28f05a2058491541eb8b56013a0d0c345040e010c04d83ed067a13f404a80dd03420ec491c84c703cf0f8408bd0fd022e06a40d18afa822f2da40d78aaa8087026c1f6830503fa081c04d813d07da079c08b864f09761274021411780ca0cf41a2834b04e205d425d81eb05da0ec408b8e7d1cae38c47688dc305a63bea0f3c3450696079c176802b02ea053c02181eb04e33aec1f78e9a83d713f41a280dd2201010e1f68043069e0cf41a585ab07ba485c16081e3261602ec1258411067a0d2c160834505da39f472b8e311da2370c7668ebb05a60aa43488c2a83cf0d3c1a28e7d1cae38c40f585c504e23b2412a8e571cfa0cf41a2834b0e1a1c1c37e83b31daa3b3401583a71b860b040f341eb9b8a3a6c38683ef1daa3aec34783a701ba4aec6cd413d841604f476041e785522fb209ec20b1cbe07f471c809b07da081c781813d04aa094c77684191b4504f671c8e831bee0b441a5834505d60fb41a781e7083209c409e41e79c723a0c6fb82d106960d14175834f04de04f672f8e83067a0d141d883a517f1026e10381fd04160d141a5889d0cd2026c7418e391cbe04f46fb8ec122fa102477982ed17f601ca09ec7390e6a018496182d10e4a16bc0f38edf1dd9026e44e8669040e07f4714809b027a3e9c2da81eb1bce363c1fc8e0305a607a46f782550812) (ReplayFast.packedGroup 6 0x39a446d844d126112f626b8a7489770a0425d88fd035e39a44d944bb836606c473488ec89630e3c9a644a392ee006401289cf017a02bc7b4449b8bda1ae2226c1b5123d10c605788e2883323bc49081b11389104645c8416881b0e5c4b544018a661d6a1fdc0d10cc90fe68c3854a87db1c2c2df43d3878e0f0c9ba43d1a4c626ba1e7c929135e06bc47b43b387662744309897887671834307896e86a3410c7fc82351edd090e117824320b90c0e1a0824486030e3474842eb9d3a4552174d035074a418a16dc3a9075640aa15bc39927090ad64c889288503237c49d4243910e0a02116d10725d508261b6925683ff0dac4df41ed86de0e440bc41bd88e606f20f5c399220107a6291939083b70fcc7a341d986d634820dfc1d1049106f61e283c3275506862a9854f223105f63f08867091105ce39a853d223100160c78167000905be0d581a7142105a62fd85ff04e9058e2b385710c79017e02f855d0c2d04f61d292ba826b0a74180413182e6255a08bcde91e6901f61b3860f0a221d0a03ac4330f7101862ca82a7074a3b4c0e5405b88c632da02bc45f08ca333202ac7d50af901462fd86630c71010e29287a4807716d4348813c806748641fc402f8e7216f439a8660805b172433540098bee19bc30b40078012001c1f69219000e00240ff80431a7a3b041fa83f31d76014474d4007801207ec0ff8007005a39f47608033005a002472b81ff1d821ce439a866d0cf63474764402d837e002402b85a50b9e001c0fd81ff005a397c7278e6300661ce439a866d0cde1984733402d801207fc0fd8007005a06fc02b85a50b9e01d4265802f09fa0d142008ec680670bac2ef402f9db239fc76e8df30d0e47ca016c007001207ec0ff81bf005a16a402b8e7d1d82395c34880331d3600bc2ef4033837e002401685a900ae00ec76281ff1d82395c34880070e721ccc0198427086619041218d708067162c019929d07a100ee00481ff037e00b42d480571d82395c348845d00861ce4282873709ea181c01d845108363a6c21889bd1972474c359403b800e00240df802d0b52015c72b81ff1d8207ec73e8dc50b5e22b4017c8932422356c0008def02ae05a46e1849b0ff900b6003800903f607fc0df802f005a01542e780571b8a16148a8805b0d0a17644468893228a484401d8e791ab637aa02dcea31bee00cc2188059239101560168607005e001c00481fb03fe39f47608e5705d63bba01dc033252900b60178007001207ec0df8055005a16ac02b8e7d1d9a0bac941402d80aa00bc003800903f6016c2d281db03b23a2c7538e631dfa3bbc4468893228a4844016803b1ab600042418dcd060637ea02dc055005e001c00487390e6606fc02b8e571d9a3a6c3489283006627344468d71228a468c213807d1d89015e39c8737078a362a02ac00903fe1ce439b81bf1d823ba41e285cf00ad00be003800903f607fc39c8737037e16bc6e2802f00aa3b0477483c500af16942c14055801207fc0fd80070b5e371402181bf005e015c22e87390e6e0cf41a285b30b62016c02a85a50b060f1473e841b1d92271c34f83b280ab3a2c08585df112648446ad80551bf5016e39c850506a213f427a81bf00b5015e39c850506a213f427a81bf00ae1a442d9805b9cae39bc73183c50b4a172a02bc00903fe1cdc72f8ec11dd21a041e285a503923bb2017c02f0d161a1472f402f80ae39e47518e9b0b663acc2ef88932422356c6f584bd005d015e2d78559006610c41e88855228a1f3444685df1d063b0403a800102c6132c6fb4007801207ec0ff80430e72141439b84f5037e351469a8d311a7a0f142e780751b8a160c69c85850b4a16a40ea81d9077a35246a886870bbe223444c91451152015c6a6925d1a82114494a8431000e0f3c030861500b631d42d98d590e1a3552030c33d068a1ccc2b080610d9a336414d931114fe0bfc64740618d96182c5d4405b9132159430a40579a6235146a486871a72141427a87330c8a4b046a086b308a210c46208cd90d960f3a02ac4bb005d014600481fb067a0d2c206864f09361274160805080a71a4433c8e66805f1cdc39a85cd05d21c0a004c043034207b40048d2d005e38b41f980330e42390c38a8e47086a22344499145242200b401d84831b6e013415a817d023e03c40988de0805f010c0048d2d034207b41a7833d0b5638c40178e3518764b542bb402f89fa0f0c0df85ab09ea1ce428283510b96391c1fa872107f607ac7218db7086a00bc4499211089a01ec6f0805500b5002600480431a7a01840048043034234c40f68053111619a47d38d1f00de0c8c19485b500ae0b24446914504121c8439387151aa235646aa868f2426349c25c816f1a4600ec69c83ab1b8a0fec455840300a2320c2e392a680c300240218d3103da014c44586691f4e347c03783ed0832353439280611a4e016e25c916080af07a412882551a7a06f46a640538012010c0298d390b5634c40f685b50e721ccc02b921d0bbe352433686910c7211246a040578012010c0298d39034234c40f685b507da015c2eb85890e42354202bc6910d0e35044b88d4880a7010c0048d3103da16d42c585db0bae34f41f6867b07f23532016c58b07e648ca004c0090cd2222c403921103da16d40d0872100ae3714016805306460142016c05b0b0e)) (q (ReplayFast.packedGroup 6 0xf4e18f8cd287a30ca499c43c785c20d4a1e2c3871ce109b619393328033498c19380950ada006413693410787078c15ac723043109b69318723064e02542ba856d0042006410c821703c64b8c8aa41e991ee06c449441bd8a66279a0d0c34f0dd505ce1fa8f4282431e9c2ab40558a2e11e40828e6c804f01544ee84d9037a0684013805513ba11ac0f485230c0e000c0b98121056906f60d0802700aa277423581e90d3e47aa013c0270342015423a89dc804f068402a89dd004e1eb42bd8575037a4c646b0866a837b06f4013857b0ada19040d0805513ba1eb435c872922b106f60d0805513ba009c3d6857b0aea0dbc96392570cd5009e4d780271012048602a89dd0af615d493f866a804f01544ee84d9034201544ee87950a7a009c01085cd0569015602a826d024206842da857b0aea006401285cb037a237c33580d101ce03a433180bc85cb0e3c10141bd837a09b60d085b50af615d433582e504da0ece04a8d9885cb04846a54131863a0ee2090c1a10b6a279c299812100aa1654098845d0a96191443e90f705c90486090836b03421a9c2da857b0aea4b1c335412183421a9c09083d1034212f402a83c30b5e04c422e864507650f0e09881a10d421a9c22e86450a520f0c299837f0eba06cc467892b10d246521e1c5b5036624e2090c1310342117402a85b50c8a04840da88f11212143c1d9c53306fe0fe43ae412180aa048409881a10d4e009c00c81190a8e10c2090c13103421a84353852902420ecc46d892b1232247c0828d751d4a246c39082fb1f650ece0d086a70b6a15ec2ba866b03624bec4764131834216d409889af0ef6279a0dec91f036223b2098c1a10d4e47aa02ac1a10b6a01542ae9309076501560d0855d034211bc0d0813107a610441e1939108aa13bc1e386a300aa176c0d881b30a8e036404a855911d901561e1813107a6104422a9391078a06842a381bd00aa10621e3c131034210444da4061846201821e2c13103420f141e3869f0d4242e21e3c1a1078e0f0c22843d3826206841e383c307a61044228c46f138510460d0869f0d421aea1e9c9370a2206842da89390a6604c420883d30c0e18bc4888367261e1d0a208c46f03410f4e1e383c308a213bc4958937034216d449c86450af615d4208413183420f1c1e1845d07a604c422889c308aa180c30b8928882319ac0f58547121a391414093572682232420889188c2f13bc0d085b50af615d40d981b100aa237c30b88ec80ab06842da84ef034e02a42a3857b0aea19ac31b805503d703440f54637871a4d0431b895f12aa251c6be8de28c6f03448804617871e4404068866a8c07068422e83d30c061dcc4f14603834212f62da89e687f737e49ab4131826224a21d9c3b313ee1e044dd43b38ef61dcc4db42e58eba0dfc4d7413183421a7c1d9845d036616d42bd8575004e19ac0688399220206640748543135e0ee4963813106720b9413743b383421a7c2a38e4524c60a020d0c3b313261cd401380210dda14f41fd8189073a06740d087b887f711749b683fb03d213643018617097a248a30bc45d03d2185c25e894e8c2f11740f481a311e212f623084bc8c0724cc4ad81a3120115de3c8855687f715ec2b686070c72148c00181728767264c1fd83b30e36185a1d9c993073a15141d98027004206743dc86168767180c1fd86fd13261d8c1d985530c2d0ece39a85772232002c31b83b30f16015231bc3c7078611442aa86168c07264c37e857b0ada18ec31b85ed0c050fee4c983fb0c2d18de2bd856d0c6e18f21fdc3fb0f4a1d6c4c983910dfa15ec2b6802700320f0c0128ecb0f8618ec39285230aa202f41d98f7b1f8a426c0c7892312560f3425e47258af6264c29e87350e491f0e2bd857525f619923dcc4d909c91e963c9899287670ecc4f8897b0c22274a3adc9930bda133c4ee47258aea4464332833b258d0fee1fd89928dfb264c30b89930af615d437e866524fe1c6e26c82b48dfb0db497946ed8c2e264a301c9dd0a7a180a375c007048d1b3653a88df012e03a235dc3c52171198e1808201200118de295863a8c2f17b44ee461581a24a2a2f6c5ed0bbe17b42da83fb8af615d41fd928a8bdb17b43058615270223b230ac1b51299182e3c991ea87db0fb47fb46038f0e1cd488c834306761da4383874a8bff256c0d389328bdb16d42f6854700aa17de3c992628bdb15ec2ba928b07f6177e7fb870d0b7d1776391871102fd176e1e283c30bb3422c0ed90ae8b6b16d42e8c1b3125117362728eac8b9706d40d988da8aef06242bb45bb873a09da0bcc36f02f116d669b89ae8b5f144428789d28b570e5c18986f91a9e4bfa2cfc30903fd1656289850f1245161e3738585872a04ec96f457d879a40f22bbc735132915961ba862d0e9115861ba93128abb11bc1e9c52b07a512ee25d906e899302642644269838a09a2090c0270032048426a81188ab32724140444d86d61132265c39d27091326239841a898b1b6c1b982c089773cf41f9906289470f1c1e18637017644fa226c29106120b02218c57b0ada006401284c5086224a40c784bb017a19047c0844d0362238c3098904889b27b43098976886313142bd856d086224dc22686411222184c7e54431898a006401284bb094602f40d884311ed113164e78923036223c2226c2810976) (ReplayFast.packedGroup 6 0x1427e8345009e05d4763404f800a00ec19e83450762445a004c167106100160e68059001200ec04d92190ba61ce439a8719000a15543d384cf1cae01cc4c791bb0b46014c0304005867a00ec1a283b1000e0d2c19e803b00121c6415f870d039a026c90c85d309fa0d142808005023205ec0d0807301ba00f688081e6800b073402c80090076026c16a85d3243201cc022804f1cae1ccc39a87af0cda001417686b2800b174c039871900ea1c3400387330e6a00f4993883d042a120c24e8d710bae22343eb916b25d6383c0028db285db1ce439a802c85ab002439987350f5e1c64003834b067a00ec15f86ad000e0d3c19e824701be00cc5d38ab503662eba0e6c03b0136174c0e64061800e39f470a8ecd00c23b12154c4790383145c73641a1893a45e426e80f1097d0166004803b013607cc154834f068a09d416a85d3000e08641a5833d0e320afc1d8805902f6034408e84cf03cd016600c834500760cf41d887370e7207042c180070696002438c82bf0136486428284f502320bb426781a10b46011402c83da8343174c0d042ed8032002404d92190e6e1ce40e085830ba61ccc39a87af0d66168c0d042d58ba6001c06e82188553006439b8739038207cc2c181ef1ec6001c00484fd068a1cd489687a70f52440499d81e684e313540f34235808a0f6a10ac5b30b623c3a096c019154a178a04dc09b0e46002208cc0070232383c71082a91b6504666ea82a7055636f2019c0070066382c6b482351cc5026e01d81cd0232026c6e4800706960cf415e8e5f1d060d141d883a502ce0254522409b82320734003821102f6397c74183a5068a0cf41d88041000e38641a784fd013604b406f80dd1aee0914880822f157228b40d18b44825b3a8c72f8e83074a0d1419e83b1000e38641a7850509ea3b6409680d91aee0914229822f08662eea096ce8309fa0d141a58da3025a4404039840b096e12e477982ef1bee0b54417409b9cbe3a0c1d28345067a0ec40038e190696013c8b982bf174e0854118809a8233001c70c8e83039a0a946e4833d068a0ec40bd8e5f074a001c70c82a51b92010414e84fd068a085406c80df1b46440408c80f11bee05840ca8a1c842b397c1d280071c320d3c19e8d77048a08bc3218a2d02c237da0e6c007043106860398c3c813720f4774407b879e381c5614075800e16342c48e2080e709c4760405981b2115a029c0530d0e3b72019c00700b200cc70e4059846208bc6bd404f800e0d3c19e8245107a068201ec69f17c900ee3938008806708cc6b1403199de30543268cea80133b5401880090e523bd2004c2151e2e00c40038e250b1a16cc01e8ddb00b245ac44680091dca175c3488e74801300c401d803d1bb601648b5888d0fee226c10a8f1700663c4c027844b00123622027c5b3000e38942c687390e66175c04d866d25223c22004c0071c4a163421384491e1208d4004403d800e389401d804f093a159c2d190051e12109c01e8d89006a08d40e682c70fee36b43e887ce807b00ec24e9005009e159c01e844b1dca0fd4176403d89fa0d1401e8ec680b3001c712801f0e423c5201ec03b042a3c5c01880071c4a01cc2b38721009e3c546ed843522de007a01dc595007600f47fd8e04807b13f41a281251d8d00ee01d85b51de900ee03a8d591dca39d42ca80071c4a3adc2cb803d042a3c5c2d9803b0d22466c72488930816484425c807b00b2381203ac5951d6e163c77a85cd1dca39d40038e2509fa0d1403a8d8901b204b22e6c0071c4a49cc06f8f131b12175473a45959d6e001c71285b51dea0fcc1f78d591dca49cc78980df1b120f9c2e78e491cea19ec12a85948b6b1ca4018458f841a00c2176c3e71ab1085638a80318b9a00c400382ed042900c62da80191d2e001c71282ed1ab200c439c834b0a021c7478a86510fe619a48ed8e4903823952176ce97068a0d2c2e885db0b1e1c4410282ec8bb7001c71282a70e3a3c522c7c5d1000e3a5c19e834b0e3a0afc00c87111e2e1ce41a58501040a39542c78e488ba3172c2e6d2191da9172e00382108b6b1c4478b45af868e0ce415e4595845e244a21ec43d131a2b0c0d28b4a8af7006405a8e1e8aeb46ac78d81591e4d04664a981188adb00642d281c880b70054904405780ae016c65c44a3884e117c02d8cbe88ab2b0c3088b38887b10f40d381ad157110f654f81b316890f3e1e78a9f0362285a1e7c1a7035627ea010c0e50e32225200cc021003217444ee42eb81a24e2200cc4d900310a060688399087907a61cc9254837b11941fc8494804f150c0f540258a7a1d9200cc019079d00864d78019a4b227742f6801924b227740de80208033006492c802723da115406882eb050100860f493690ada008492c89dd261a17fc2bd84a310fa43dc2ba8495034e24e2010d25913ba4c342ff8021004a117423280d70d99128e92c89dd0946152a2b6c56d03d115ee00c836d24b227742bd8943122a06c46b688e48af749644ee819310a515d64b184951285128e00c925913ba1444289850f1246128c49b44198a8a10622b6c0190abb0db46b6430987160c222acc53309290bae00c836d26c600642ba802105d512f67c68dc720c111561c6913088a30db49b144318f46498a20cc78d1955006600c81e9a4b207a44ee44118f3e056a184c30925bd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x324014448787764882226c0cd27050fde4ea830713390c260348e41237101de03b89da85df04949104077924e1f4403b83090a720fdc22682ef0252241a177c79500ee0c241fb8539089a04bc4d1838b024a1f5c28c81850f960c448409361066e27d43fe82ee889b1f5c28c81850f2a0ef41e084a90f1a21b4396886513ea1d8c24343f78a721f5c28c81850f2a0ef41e087090a821b9c25387a510da1cb44328767120612249b5810713310c264a8807713ca1e543eb8ebd024a14641de83c10a821b9c256886d10ca1224081810711ea4dac4cb40778f2a1f5c1de83c10e5e1f4429b8927030a14643f2886300ee1f3c3d28489090e049437480fd020e1b1c75e8949089a251203bc4d7032629d449387d10a6e1cbc3eb8519030a068c3f2886310ae13b43ca83bd07820fdc3e787a5091201dc092812f0dce03f4184832b030113b627687d70a32249a276c7950f56135c4e0845d0f2a1f3492f89e508ba1f343e8872f0aae14fc29784d909da242c46c81870fa913b639787950fae061427687a50f1a0e2c18992ff0dce04946a744ed8e5e0ef41e083bf030a13b43d288670dd2122408188e88f9b1f343fa43098f2a1f5c46c88e9020e0c2447347fd8e5a1b9c3d247f58a46272c29287950fae118449389e513c2277c1c88209076e25cc1b587e7132d1f363e684c70fea14dc4ec47f58e5e1e543eb84c7077a0f041df84ed10ce12243fa81251d7a1ff4496890b09b204a446c47fd8fae0f041de83bf0e5e13b443384870d8e122407e87950206041c3fe87a50dd21364473844d11d11ff626384d911f11fd63eb84c70f9e24b426c810311f11f961e083bf0e5e14dc43947d7899e275a3eac1290f191e961e087a48fa3131c4ec47cf8e5e14dc3c647958f2a26b23e6c185124d1f2e3ca87ab13591e361e0878c8f2b13643ca88f48f8b1ad436781a08f871f2c46447b9800a14223d6c79d01c91e960ef92e48f330ae440546eb8dd60f6a3cac1af124d1e360ef886d0951048629181208f1718344ba47678a72061c0ef872d034624d23b1c6c700851d6e86183f3212d077e1df83c1107103fe2f281d121de077c07f82250da6013a3a0c4491c251cc61ac8e988e4b0344139471b8f220092089c5a10bfa013a069c11301a5138e08984e28033044c00c450582261412029c11300a515ee089857a87cb044c1f24145822605121ddc11307750bb608982ec85ab044c16a421582260852060c1130181031608980c48343044c0d0417b822605ea0a3c113028d048e08981228233044c08c409b8226026a03ac11300e901ce0898072809f044c0274029822600a2386c6f70b7d18161c391048b7311a407541138b72044c4d545b9874218142dc46ff8a7e149423a920281630874502409d813a02c2235c511261e105a090c53f08d6048214bc6b70bf61ae206ac79d2525034e06a80d30052051414b46fd8bde1bce76b82168ddb1bcc14c82ee8dd700448b046dd8c26345a00ac0150022054236cc77b0ee629aa2d8c107055113de07e819089c71e1c2d886d909c512fe00384f68947151425f40578946015a258c36b096116ae3c985aa83b70fbc0ed466385f635922acc27b0cc511163bb8558841f1e24107413f863204fa0e6c34103990bd63c882f4886b111421a4405880a49ca03ec77d00f91b361c088c6853f0d9414f425d84ba25b235dc9890e610ae639782b88d470d7c6e7469f8a6e396233ec59918ad198e1b387f483bf16640ef42b1800e0ac2320c3131a7507361a781cc81831e3c060463b8716080a31bc299045517fe1c8879304ed014e3c5805284ab09547cf82532051172e3998da4816300d405891ac8b7316e42ff85cb11d50ab617c828b0559187e36d88948c371dcc18346178f2a05fa162c2c50e420af2302c4d9124a06bc47946038a7e06722ffc5cb11ae06cc47d45ed851632022f1c5330eb9176e397821d0c9a0ae212ac645097a095c12a8f868bab08748da45d18fca14522e7c0d104dd044e19481128b9b3ffc818822f1ee5044e93a81128b97172c0da81b11239172e49781af136115d68d5857502c2059c78c45b9865a025455245b58f2216ea2d9cf1f1f760fc47da413f827e1bfa2d8c6f50dde048c73b420f8c32083c3a684ef09f6451c19c8604841f0cd41a0914709e61812048c09103a6083a2cbca8908c629e22cac38f1d41163e29f84b88b1308a430f4583873203440cc45778a7a15da2b6c2792365158e110826f223e15b412245418a7a1e641c8876880a714f4292876900a61d3227bc23f04820d4a04fc74b09de13dc3b491210189006604f8047003114161ba8bd30706451c310804e80a717148a385fb00a50bd637c82f489eb01bc8b044e39ae639dc19b833523121d9c32b812282131e9c08444bf8e6a0e7488d44b98a4611b42ab44b78b4e1d4221ac5fd0142109200cc0191f350f9600c86dc828b00640a243bb80320f92176c01907750b5600c85b8842b00643a041cd803219f2060c0190181031600c80c4839300640e44081803202020d0c01909c505ee00c8562828f00640a3412380324e3a08cc0190c35026e00c938c80eb0064997407380323952030c01923b9016600c91d280a70064091404f8032160a014c019005100ee2a086f70ec90016002809b0ba600ec2e540058136174c01d80070432) (ReplayFast.packedGroup 6 0x2d343098b9891e71dec3c18cf891e32bfc3b98b0091df038404c847691db2d0c3bb8b3e8d930cdc36448eb836206ac55448e988c621ea01fc0e701d200fc05e4841912217fc420443b88c610ec40893429083210453c81b110822c3a473c86901d6222e22e854a9083222c51f81b1159910ee2878869108210ea445c89111ce222c47484ad1121222e44588eb11ba27e2475c1a711162882474c88b151a14cc472ca89151628241b488309117361c47481b111d62c9c4728b23164a2af4231864d111523ae1c7836d07620c7c593853316462c9456f8363106123a60d581b10a8e2ab45588aaf08c618343bb8533088a1934418888b11920d54454807b117243cc0e8831b23620cfc4c548e7a61a2242472c7731649238e0d38a1291bf28540d38a2a91bb069c50443f98a660fe43ab48db8c224bba46cc46316451bee66d877d19b9104636d871308220c7c09185ef0df61caa46bc3870e5e37d2469cb99267e2d32463c0850d6522a61b48363154507863068611169d018603a855b04960924112806103c2013a418c7711c0103fe19180fe905f1dfc45448258d1620c23fec789104918ce3c3863283bf0c7c0ef40b184f602c23a7c7fd0e9d0ffe1ab882e86130ffc184409f8f0e027a01dc78f0075054e3c48152877f0dac1df42b1a00208841c68e6506da0ac2366c39d0d990976397825c916702fc30248b1990e117c63e48ad9932118c64348a98c1a36fa44ecc67267e2eda44dc279146d225e10e85d0912b040c617449b88e6126a449c6110305051e0a3819c9123221c447c1b5111b06cc504456d86b215b2276c35d09d9222e1b3827b1161221e530888583622bd22e8c365030a0a2c2e8487783562d9243ac64d193112f639387230421095612a84bc90c70db4431486f840e218e8f48244864f0c9c10b42b18562091207dc34701f6018242bcf63042d070e0e881c2880f101c2048e3290ab170410b48538ee6336241dc567253120e68258831219e19ec86a48318cea1a1c868466b8d6e0a5c335482f86c60d8457f47458e8a3272412c03b0e12013a404c7810ef633ea3fec7fd0f061dec3c08d14900f1e0467b4805993220063bb8c9c8ffb1ff43b9877719611ff6659877d19691fd605285088fcb144c2868af68faf144c2868b1c8fab1e3c2dd47d18f0e16ea3e7c62d1ced11fe0c5847e8f9b180431ac0a50849188e31a8623009d1f2e1bf83871ca11ede0f082488eb71d6c7a947a588be46523cac79517361df45ce47958ee61ddc5cc478d888a2a222f6c2fb0bd91d163b98c9a8b5f14cc2228465230e46520e1c5af263a0b0a079c02301e6070a31bc3751ae5083e3c4865b041e4dbc27780c70dea1bbc2eb81231aad18ce1c180c48baf031474342a3a2860d5c1be821d054636aa2d3c78707063fdc0bf857f8dde0b522afc78319d5156e3198621009d07c618b86db0afd02260f880891b3115262f7832d1af114e68ff88968a33193430244f18c021aea22dc5ef0e5501de3ba877f1a15003e03b800e87ef01dc43a43eb80ee1eda1f2c38d06da088492190008783145c3658744877f0e443c9934c877b22cc12f42ef815e4de2029c37500a50a6630382bf038e08f213ac5c52462056a101c1a104e9077e36d879f1d5103960e8933a81270dd407283d91c26169c3a44077924e01dc0d989ad0406077c49380770362024c4f0813311e9024e10181df124e01dc0d888f50e5a0e3c049892700ee144c0c283c1077e4e149b2832b0532277c177883b119e2304426855d012625f424a896685df01dc298853313d50a661c793850e5a024c49380770a2606141de83c1077e07ac2c1900101a20bac2978139026e20ec4678d4b012a117407080a90af627644b986dd07ed077e4938077036206cc0d380930a2606141e083bf1296258446e81df06561cbc299939510762324460849512820e3480083b5127a21344ae4203924e01dc0d881b3034e26b44a888f5072217fc3c983b5244227640bf89e1024a14c437385388127249c03b81b3135a249c03b81a7036606c404982990eee077c3b983e5071e0bbc101890285df249c03b81b1034e06cc04982990eee077c3b9936507c9077e4a588dd26ca2562049c92700ee06c40d981a70126252c46e8391076a4d944ae877d12b1024e3b78077124e06cc39a817f073a3fdc910928b012626b425889e105ce0faa049d221024a1dbc0bf86e700ee249c0d981a703be15243be809305dd0fae0c4836f06a639a405143e591fe04cc4f742ef80ee1df429c89e88533249c03b81b10366069c4dc8961120e04cc9b289f50efa27ca0efc5ff0b76252a049c7530ede16ec0bf80c10dea17ac04982990a32249c0c280770a26077c436876f02fe1b9c1e082ee8533157c2ad872d0f0a234c44785d71d7d024e8a983eb00de024a133c72b0bce18dc027422b87ca1cac2f38267009d054e37c8c0109f208ac0a9917f0cae194c0918d57009d08ae14c8bb0813f1ccc22d815b06e61b6c27884ef0c4a186404f80c5067e08ac3b2865702451db637d86f1009d1d9e11381448ec7181c73b44af894e4402177c2ef095d1c061cb87010ed91c26329820e8a73249c28f872d030a0f041df886e8a331e3c1ce827713b112368de848c89db4cfc13c8dd28077195c01d44ad871e05e2253c0cd094d12a69c4844d094f)) (q (ReplayFast.packedGroup 6 0x417a000c00119e1030e1d49030815b0e948414001800202ae272861516fd020e04180288003305c00085e70caa03dc219863f0d7a02ac396835d0a361dfc6df88bf11860cb4407908317b64d0c0578f07043a20fc57582cd059e0b2c7fa810b22ee409a055c43319e500062f3865501ee10cc35e876f00022e8c61183590a3636fc46187c10b6e0bdc6e08095001e2d54945922100da03241dd872321fd003e0d28ad280031dbc2f3865501ee10cc31f86bd0b2633cc0078bdb04fa0d743b7851b1b7e230c3e091b3117e203c9a18559015e02b40dc87ed0fde45ac3e381cf0ca2163434d8461000202547b087171eb1003e0d28ac304fa1dbc28d81a5030e0d746df88c30f8246cc45f880f116e087c40a872d043a4d0c2ac8835015a02ac0dd8aeb059e0a3414782cb0216098412f870b0e0a192c061800f07d61fcc1fb86510b1a437a2c9c27d06ae164c28d8dbf11861f046c891b28b27195463c82f9065a3a2474285928bcf03dc3b0841e8b6f1cc41d6827d1745164e1ab827d2366211445c859317ce37d463c4433886616dc67a45c5812200a22dbc41f04eb1e1c1ba818904e913960d28b20886710cc678426584f221e4132882d0c8a211c3a6876f0ad910fe04a80e0886710cc20f861519e910ce07b841f164233d42a2928b22162f6c60b80bf0caa02bc13f861126f2202c40a8d4723f9107e5908353834a2dfa08ac111022a00a210fc41f0c8e182410f843e81ef014c92c8a8680a7298453c8a8700a611d407b87a10b8a1e9c26b84cf0bce1dac0608a8b10e211d43d384d7099e179c06084c7151a2a0c53883cd207a0e948358715062e244c85640f7950e014c2e286ff01ee0eac1d4835310e22a2a1a9c4c708ea133c26b86172516488417a87150192005405e83db086503de2e286ff24fe28fc5048a3101ee2a2a06ac61301aa4cfa07bc613267e02bc06ac5b7117d014e53c8a6115120354543871b24fe014c51f871b24fe199c42980f70ef20ea43f084cf142a4c947618a930e42047452881071f6103de263827d24fe199c42980f70f3a418207bca8d150a14dc4724053950e49fc0c48735251648841ce879105ea03340298ff702fe139437a803701ee3ae4112835306aa28fc13e8a5714920be4366877f15151b368d98843102a20ac36640d59512298453c8a870e360354518927f147e0d743bf8593117e203c306876926f10356544927f10ce297c5178a7f147a0d6413f80d506fa0874540864d0ef221ac52a82b910862434398486ba4fe28f40a4839514fa458c29b88b290cf2984545927f0a7e149406a879d1d86155c26784d708ba219c3bc88eb10d628e450a8a510c2247d2433d27f01aa28c413f88668ed302bc504473f8c9a0fea38dca610b8b4734510431b8636226c534431b84fa09ec51640d58f2214f418d833520221da42e287072462035218dc5250f22451c3a581630e0e48c438d425b83a20c6c879825b0e7e38ea48cc78f1801051e2a18146922b2a34489ca570dd22a12488ca010dd228322f3c5e70c521ae23b5ce130ed61ae2438c77515192076438881c921b0be47618a46849b4ba4126490ba2be0b1c706486790ce28fa477c853147d23ae5318779152521de5018a63020e2912435ca5d0ef229da433c66720c2214e3268a8c886740ac81684331ed91f863f08a6d15361dfc54e47e18fc21dc43bc8a6a8fc329a43ba8a988ecf146c41747658bce013a37ec76f122d19062888dbe8c6706d443b45a78b4e2b740828b108b4f04040818c3e895708ac0d88b0e85cf1ddc429412b860e04ac255422b836a08aa13ac5a7073a3fdc0bf922104ea00dc17387fe8b572bf43be8afe89d31f74435848a899306c4556447b86d64bfa214cb410ee62cfa20cc12b02522d8202dc4e900b5101e09586e921f508ae1158884810317bc18b86b70d720a5c312817b0e561b3c040847a87cb1b6c0ad830d0c4a18640bd845a83bf05ec39541d98c76372c0ec831f03be4ba42f784dd080e13221e8c7dd0fc210a443943c78c5a26d2115d309036a08aa1b7c27d15890c0638487890ac2159427783830c661b3c3b2826b8cae013a115c8eb0dfa221418081b107ca14c4420822b0a1e34dc46c854b10fe22e4592933f1579099e231930e845715141ce898924424a2c0c4873506de106413580a3078d016e69f83130c821be43ed85ab09f21724329805b0456099c26e84eb01320f4237ec8851b2a0f922e5c46319d513a61b6879325fd0f960da83e4868f0a441ca81890b96088c1b887ff09d10b061a383390581034e18b81ef0dfa034c0fa87671a6510a6433842889571ba425544e9861a1b6c3fd8d1902f6051496f43e587ca06c459343e5860223ac48588850a62143c0d883e51646118c2a5887d21ee24221f2c5310312143c59184630a9621f443f90f71172111456681eb0b0613f41f28abd267e13a201fc0150bea02f4477803e89d335d45924301908206c458f41fb81a20db480091ed060244bc89681c903f613a2485d30d110924261838ae8920f17e40d049058a6233ba3cfc79f0cb9240e3bd8cf8920324043c1877714d9240654d877b14d123fe3088cb083af075c10c48fb8a663272420c8fb0a8607ac42048fb91f623f64758a2091f723ac46e48f9835a298223ec47d176123de47887811685196632c8c3691eb) (ReplayFast.packedGroup 6 0xd43cd808108de014c0308c9681cf0e5422681990472039a14cc21d04f6181405f84d3101a11749bb40e3812a038a147c36526b907de0fb8cf4847305042bd42298a561e7a01acd87006907de3268c16806b00d464b403782fe3fdc377803709aa259201accf1006a2f6a0fac1af1629073e30a81b981a207bc0fa87b30e4a08a4899403580c20e840008035051e107a044c09708d2038a01ac29901120a641d080010a56139414f81f7113e0a6c1ea8c1706e60a741d080010a562a1c14d82f704fe087467a864d0546202c4508e3f0db6181c9bc82390d2a00d40e3858d1c760afc0e7938505121fdc5fa87ef078a06140dc429b84fe0a6c4218c1719ea0a8e13f85db18d907de6af827f113e28946ef8b9716aa2d8c39787790c9a07dc10e85db06e6202c42188a105360bdc71f86db012a181c9bc82390d2e02a40e3845d057e038c14480bf0f910a7e14c8a87083e022460b910b0a5e4e2405f827f043a146467a429b875a46cc1bf8c248533107c6a187d1244215140c483a1000214ac14c81370f0e1354318817f1fee1bbc4b280c485330e742a2852b0e661aec21087870c6203140bf428f81a20e645438199051b04e409b82638af610fa12fd0130e0108ee1cd87870c6208ec176833704be0b542c4804e84bf1e1c3679188847715c432f85d6846f0c8c0a941f784be2d8a044c77919e901860d78b2080a31134148830b00c207dc0b64049801e000431680f70f3618dc24d85610aca13bc28586c7164206940288ce1020e31b4156882910ba13340244051a2162dfa024ccbd1b5e33a2007c00101ee003c028879b09ca4cec024865d09de07ac5bf404996b603440f5843f09de012404284eb07d10146007800100a203dc6c880951b3207cc14e933b08060cb42f7808909b60a6c25d8cbc82a70a24198837305321d22028c001001e03dc04a85ef0c4d003e60b80f7000201440a9800f175e0dcc3cd83251ae6136c5f08bcb1c5e0f3411b80950bde36647e88117074e1d6a11bc2db20d5003e07b800100a2054c11b835b0a3a06140078cf50e5e0df413c821d015e1e6c623832502b6181c11d8fc910220a243df84f7098908de561827915c20dcc3cd83251ae6136c5848e2f012a17bc6cc8fd1022d054e5ed829d00a20df407b8001001e09e410e8b210a3a02bc131872f02a60a7c40b88450ada1dbc196823684c702bc0c2821d04f20d5c1be800101ee31ec14582f904c617447e487631a01098e1968e4c80a303dc000800f1642014413142658f360f92131c79b07ca311a130c0c9012a04540c0405197b60a7428e837d04f2087405780510e5e0a7c0a98817108a15b43b78319046f025499d85ef1eda366404281e50b021ac20a9c27906b606143ef82a30321014613c821d015e0d6c26a80511a01003e60b8bdb001e054c32a8237013e311a11bc21d04f20d643c48b21015e0ea40d284e304c609845c380518a2a1f8c4078051046d098e5b18c7325163fdc28a80bf0c8a1a72130c545251648841ce817f017e0494373826480a3071c99d400f8f12054c007805116aa2ffc5d1922102fe2b4c09286e709c6307c130809f17e5098643c897f0a29014604f8153001e014409f8b5a80a31e240a9800f113e19540288b4b027f4a2c910806d01920eec0458d9880a309e410e80510a3a02bc09f88450ada39cc14f413f830a09e43ef81911ce60a8a028caab15d60be4366400f801e014404f81a515c101460a98655113e061c0c98789034a10f45758279043a0be414591b3108639cc41a40019996325c0008753027e1ebc3a780f709ca01441308d0f1726146c15b82eb043e341463b86bd0f860c1a130c261043e2dfa130c63f0d7a417c13f8bda80a3014467841f1865a07561d2908680a300043a9813f0f5e1d3c0ea860d182e1d4c13e811100a2417a0eac75303aa308a0e1c53b070e04bc374875f1b1a23341989300827f04fc64b418386fe212a09fc0f7000204fc2728b7f01a207446a5413f99e204fc2728c17065a1de41ba80950ea609f4326818316fe199c088903303e203340648c6d05f2311c08a81c283e307440744183865a1de41ba80950ea607c470484cd0306442c09d83950cce13bc37681110ab61c643a8418396b62e34555864d04fa1de41ba890f119a206c3de8183017e098c0f285f3042e29d42e984610d31060e3bc890f11921f7c29b80e901c2117405481831bc6181c8c98b8683ab199c088413f83aa33c409f8c17113e2c846368bdb0c9a09f43bc82b8827f04fc88593890a5e02fc1468c16827f1de444f837f16aa2d2c555827d0c9a184410e80af051e20344058537102a2e3413081e5027d0ae610e8799051f1844177428d8ef209f43268605043a2f6a12fc77906fe2d545a58b5b04fa19341ac821d05f20ae442185b683ab06940ea8779167107560d28b39034a14ec0c98095113e2b4c21e845504fa193410e8893101a181422e80a926e5074626d84768223193413e906080c30c541ba81d10522111c15e86d502220182055c5eb03aa0862000cc9701ee02ac00040ff864a025407f40ab815633d210fc58301a204dc09c8075087d06ee59c81a5172502ae05584e5065a2dfc94592210ec201b406680c9026e171207fc0ff0a0d0006219863f0d7a0004688874f0f5e2fa413f905e81870eac06140ad815a))) (q (q (ReplayFast.packedGroup 6 0x325207fc325012a03fc1bf85070b86188a21dc051087606b4262c1b3155112fe54f807d155d12a64fc8a17109a28a222ac5110a1a2e2a21dc05108732d9c219c1a715e910c630783670e7d10ae05d824888230d9430880af0875101e2558a6487ef01441fb43f9812e16e21fbcb53034e2b321f5c77d11d10dfe04a932c862b144403e8465261d0b5e11484aa859b06ac0d88aa084cf2acc13f8ad482ef0dcc0bb40ef84ce1e2a028c05101de2fbc1b78c088567488409b854525161cd40c48793233204cc65584d50f9a14b44c040378a8a062401b424da4424a2c06483bb011604dc2a2839d131211bc2bd80ea81df03bc30582b281df03bc62682b3059a1574077824d05660b3456f8c4917561ddc22288c9117221340998c4a859b03bc16642cf86da0e3c8f042cd949206c456f41c5838a12fa159c0ef00a230b2126c05101de30b419480ef00a2460461640ef81de0b3c0778051077e29841df888481df01441bf836f01de32720adc445060e31920a9c27b062903be26680ef04c22bd42898c5f192a326437487770c9a0fe423284db18f903be64e8af501de13541f5876f070e1cbc0c283250e8a324c5de86db115e056c1b2821d09b6321c3038c7d116202bc0a940ef87ee2bd4266938b04c203bc3cd832509aa0b34126816c81df0fdc57a84cd2716098426a80ef05662224166c51318be324c6438c9b060e11e446488cf272a22e443489750856152a077c32504c20e1c3978513030a317c6498bbd0dd20c1c1b2821d1192232c46787b10f7621a4245854b05ae0b3422e9089203a03bc6a543f7899a32520a9c3cd0872216442f88351026054a1f5c8890e890f9643e887f21ee22e4183889d18b90dfe028837f06de2bd21eaca79267e28c21e2c44516450dfe02881b114c20dbe1c790f286b7052464a40378f0e14ac01b435986ee023a1a3c46f0f3626d2028c05103662b7a199c46f01764dfa18ac5330c9a184498b430b8c5626d2177c4ab147d014602881b315990bb646c8b0e85ab023407542d18a662c9a028c051111e0b3e910928b01920eec045876100da0c9414cc5dd21fd05ee255888c820709e41b740538a622a12028c05302f623cc148817b02060a6402881b30a66187c26684d50596389c59188cf10d24c8458742998366187c1a384ab1082281c4888a110a1e118c32683f882f72224081c88f020623cc148829903662af4591817b0c222c3a165c44518de0c1c59942998a5638fc30381b3157a05ee29983591646193404a82988207040c3bd82908207223c45781b3064a135426d8e2f157a1e6c13c8b0f163a15f458240538742014c3bd81b311ed014e08181b3111e2c9c1d0854701ca1ebc592835d0a66199c0298b2310622c3a029c17b099a02ec1b8811100a631bc5998607060e44a432042b992122c7a159c0bb06e218bc0294103874206cc081877b11ed040e0d98103164d0a460d98b26849b03240668115049a15ec06c81370301040e0d98abd0366223c59282b3099a0c9426a810282db11bc6a54103843a09e4288853303660df458f8b1d0572232c46688cf11a21eec40d88690f82152c8d9845d02062ba4148816d2711040e10e827906fa1ba424582d102050ae6200858712110936237937e82db21840b642398dd20c1c8f7848a846f2b241838ab682f70dc41928189072a0a442c287fb0ffe05ea111d30f105d07d6237862f13690776321804700820382047c1890e6a0e747fb817f2516023c91041318a7604bc37482de817b03a4070846f017903ce28f872d06be02bc098933f116e230441a87bf09cd01360698317072a062404a910b02764cec27e8181009a12a40f1856901e507663c7865b0d6d04c630980af189e4cfa096c80f117e213207dc00119e5028e38a872702fd023e0518dec810f404c3a386e480c3023c043802880930b3c8f7875e8003361c000400f9c260932000cc9700c2003c0008e7b000203dc218800f0002222402440538492092c0ee834104460eec0ce819909f2033408a80fa8093325c6238049199500d6027812d0e3d00060008021001d000607b826d0001003e01a8053115e003a081c8511a95003e0298035001e055c08187a308220762081c00f020608e45e14103806a1e6c8f5800f020607d464641038596003c15c80350f36014c1b98d731642040c0d78c9e820702bc1b2818502620e1439780350f36014c32e850b09de1b6c08181910fba1f8c40781af03d6302c10e823710690b3e29b84068597003c15ec15703cd04c601a805304ca31b2007c0350f36014c07b81311996003c64b42b9806a014c04f8b3d05720af417281af195d0af604f8dfc8573014c01a809f19ae1e6c07b8131001e32ba130d389027611341858260855b11cc0744053806a1e6c02982a38c5611bc4da40c58a561e6c31583e90d9e05dc19a86310e1203144cd804e81031e6c0404053806a014c9b28c9700a600d49b28157001e332a14dc0cb2725014e6c38053178628d411cc1af1585014e0298c330472292a029cc9703ce014c01a82a300c21e6c145837b06be03dc507852b0c5618c474a829b030a0fa40608a8f14821b1c54b8107043a0ab43978332854729640d78aea853f086c13741238c321894091876d08f9014e01a863b00a50a6e3cd852b0c5611bc31887c507d108e60d78ae080a7) (ReplayFast.packedGroup 6 0x4dc566837d02062ba414582f9075a210c41582dd0dce16fc0c1d01304d1038e04d818303660b04071415b8a623252071c15b01c50b0e62f8c9511ae260a0adc62b068d038e47d80e3271202fc6048c9d070e21d43ae88cd10362ef40588c9881c723ec02881851812038c9c39385017e0de464e88750eba2324466881b0595038e64e8c0911f606140ad88c9119a233c3ef881b10d20b0c6f180a901c602fc165cbbd11ae02c463240e39116038a161cbbf11ae31820adc8fb02b6125467541838136060c160c0c52442132c09b8036851b14c458f4183813602240c1910b271213ec05f826708de18ac71184032675099e5938153119a206c5668b2301622af20c1caf501362c9c0c18acd04f22af2131c909099a2b420c1c05115d20d5c17c8183099a2c7a11bcaf500a2300c593815311a21f0411b810304cd08de1ab83ad05f22ba20a9c3c51599026e2c180d10519022604485130a1e08dc0a9809b0a8e079c14e82ca82a712ac503409b853a08dc11483d3046e022428985110136054c0da8afe81370a7411b822901a2009c30a80890a26138426f809b0372223c5718a03160204ac57c4237811213543eb41a181a2160c05ec399002a17d405e802b064619640d082c305822312113c4ab0407223c5304089811203fc4484089853a0224028858301a204e409b826309aa0c94044829d00a20bac0688615012a0e649c280ff0a8e12fc11380e908ba11cc717820306e2152c11b8c7d03662c2c43d8b028407160c0b88399270a160c04a80d101d211cc853832505ae17bc44181a104061d6a113c54701120a7402884bf064a0bac30a8399270a03fc11381b3052a0bb411381b30c7e151c3d783710a963ac411b88db161d0a562a381d0844f0dc4456854b10fe08dc45c822707ca0a5465344bf81a2352c254c1eb09de19743cd81d0846f21f487b84a9036608dc56044a9978e0f945e044558a620c521fbc3f716dd022604480ff09890fde0d98ab087d72ab40d98b6a86d72db40d98aae863f10943ac40ff853a03fc165c3d304510186053806081ff0dac14e80ff26c6014207fd365077e0a749a080ff07ee0b2c0448095063e2e04298807d0a32230405488e6863f14c45a68b51037a3772165c29d05960f4c02842cb877e022414e93411b0e4d9426a83f70ab6377214acca507d6322a044c1ad034e2bd41df81ad034e2bd41b5829d063e02248ec822881134d9422a81a7053a4d0426a83f701122cac55f8b2f08622cb2044c29d26820fdc07f836b08aa4c1425281a70952022414a8aef116e43dc1654089834e14d40c984a1168616045a08a7500fa14641f588b701522c6c3f48089017e065a254cac9156e1286097823888ab361c21dc1ad0865108e2328b04852b2bb403e8c6e844f32cc03e8cb4842b1214358420391020c941cc813702e208541609101040613e414a40cf94521e0450e40cb89a61392053c2270196108c05a80a680c311a403080e901d6033c2bd442991ee1dec47843d590121d121b9c6d915190dc6299890486cb10946d042d783e6179410b41cd91720b5a0d0c6df0da607340d081e883af02340eb431d84e609bc2de81cc85030e640c4822109fe0dc4483828085af0f54545409b88de0dcc3158bb30dc21b540d0858904e61acc2e1809a84b703441cc818904420dc414080bb0bf2158a114c0ff07ee014418e92ed063a361c11481a7077e0b5c50a8a110eee243c46488b902a6284c03e825b13f508a616b822925da289a114c3bf14564c2418f890f119222e44fc8229143e1e2c9998a28845327e418f8229145212a44ba80bb0c0e4ad218ec2d711f20b5c2508a1c84471e04231822285af06ac1f082d725da132216bc3e105ae06ac28e83bf03622ac43b984e7121e232445c825b097d0b9e2b585670e05054e2888513142503fe07f805116fa069c58f40ff88760fdc02880ff08aa109c420831d05ce054c2ff8d87034e10a4287857c82a7109c420831d02a60b9e1dc80950e46141a0a9cd87084e210418e836b0bfe1e54173836502a60de48794365969a2d3c5a88369047b14cc4184153830a1e54287821d015e0d940a988d31732230439687bf09ee08f20a9c1530a322e7211ed33f06ce184c11e4455884e4d9442042e7953e2ac4556838702a503fe21d83f708aa15b49b281a701fe1dbc9af839105ce08a421440ff834e17fc07f8b1716364d6446488b91b0e386c58c807d04b62aea07fc71301fe361c26a8e17034e15f22c0cb41062a2d0a2bec57d16450b9e6c382e70df510a6476877d085115f65928b2708622af22b6c455035623722aecab718de0c54572453b8f1a2a3222ac43b07ee014422a853b26ca2dd42ff8b79088a1ddc46488b91b0e38445bb807d04b62d1a29dd3650e2603fc11485ff0f2a14ea2adc79517322e742d78b8a8a7708a42ff828917062e141c385e3119222e45c0807d1691020e045808285130a245c24539897e2ab222ac43b07ee0144986845482331ad435b85e102311156420822908aa17fc264851d1c961df422288c9117201f412d83ce88ab130c22a451d945206c455744c98992289a28cc21d04f614e403e42898c9a2e0211ec8b7117e20d440782890f6a08f2286c78119d913ae42b86b6898b13145b344e78a22144c55744e5900e3262269c77d0f06326a1bfcb7d035a)) (q (ReplayFast.packedGroup 6 0x4cc1118b0e82670ae40a9850f05a20bb42a5805d043e04cc43e42e588ca11aa0a9caf502e2109c15c81530ec2135457a805d04c6087c5918acd04fa2c746eb8ae885bb1dc4218416f82de1322111c51b04450b5e3be8314801f4b4c00741118ef20442095c537025509d6180827485130d5c14442cb8b2e03da161c6f108f908a614e82288457109c11542c182ae12aa0a9cb230586135402e8263043e0ae40a982c08587136c21142c185a20ae4288854a82a721f443f90f71172054c20b8b2e85730ae40d98c87004306cc0108c9a85732c3c592802180420172159c1ad06d5098e10f8050846f06547e9405d89aa017411b81a7157908de131805d899a08dc9b2805c855b0bdc3cb83b880bb0ab411b805d05660ae42fb82c3034e136c29a82c116450b0e0d3832b1c2e2d0c59f84db07120e2c29a8b0b08ca06f42a58ad710fa47643f490f7066e0ce473085e3017e191496242b9846e017426d85f70572069c29a855d05822d0459584a116650b0618a8a748573069c59a8aed1686128459642b3846e17dc02e8ddd00ba0acc5c882b917050ace02e808909b60aca15cc2b9062a2e3c2d88b8885732ab418a8aae85672d645af8b5d08aa2d5a156cd87046d0a3630988fe85130dec746426985122d4a08cc78f08de196c06386ef02310936126937e84cf0254313426380ba2d2204bc0970559093699d85ef118d08e60d38b66846f01740e0c43902e306b426240f389c603ca09dc28b05f20cba099d0f702a62c9a081cfc504623eb2079c7871fee17c42fd852881c708740c280f2816302bc67c85191839017626a805c813706cc64e405d8136017426580b101c606cc2a382b31925038e58e80b180ba132c04d8547016206cc07182b31929038e30a876100da132c2a380e305662ef4604841107663262071c7612442151c1598051020e11e40e08185024a31745dd8c07191e0a2c1c0878702fe1b9c245886d1b5605c46ec40b180ba1854265809b1c4e0a343b0854701620acc57a40b180a20d5c0588abd15d22b3417c827909da1b343c38b24816301441ab83a115962aec573823704f20be44248dd70d9a21a458c878905da152a02ec05d016206cc0718c9307fa337a071c0b10366017404d8e2719ce331c649818501c601445eb8c13070e087420880f319c60b9467240e38a62025406882eb01d211742a5887d21ee0c1c63540b1963a017604d8e2700ba06cc05883fd06e2038c08183fd199204cc2e58bd905ca1f9c67641338a9621fc3ef851517b1040e1fe80891889038e1fe837108f2038c08381c1020608e409d846302664d9467b413b820e11e40e0813a84731cbc0838479038206142a5887d10fe21cc3ef88651bc61224216813b8266333a081c0e3020e11e40e083fd06e2040c43f854b19a2118c67c82e519f5040e1c787df020614541da8bea820704cc66e40e387fa0dc41c7808900a202542c180d105d60494074845d01c608e461340e381122ed4621887b076a3162058c0b1193a040c1ad808901c6321c5de87cb0e5e317c44b8c0882070adc64a40e380a20adc61840b18162022461681070e5e11e4298818501c6321c5de83d10a29038e2a5887f190e2ef43ef8514816314c40448c91178e30e428a87df10fe1e9426d8c8480bb026c713808915be02c4071810300ba0b441268b2680bb04ec188845d012a4dfc02e8180849b152c43e90f726ca054a081c09b1c4e02c41fe8b1f05a22c9c48488cf10d2152c9b282ec81c70b4404a858301a20bac09280e908ba038c1fe846b02662cd2071c38f08d6038c11c83b515d9038e0998b428163026c71380e302064e2405f910b0a5e04ec5938abd01622c3c22f84db160902c62a5887d21ee205405886e7159a0e1c10e8af504f20c641de410381c6022456f8b27157a040c42190f7099a0ae2081c35f15ea2b340818ae8846f0d7c5658af315ce040e13c82f92365038e04d82b7012a03441758b1f05a2389c074845d0a9621f487b8909164d026e3eb809a8163100457a409b81c617dc07180b102664d94081809b19ce0ff41b88ce3037a136c65d409b8206026c02883fd020e098c88584ef049a0e1c1b8823708f200c43ae88c91172105c6764237820e070411b849519ed09361fe824c84c7041c1268371030a098c675810708f2070467b4263892a232445c841719da2f7c3518c70849b33ec0e0847919dd08de08388c9119e1f7c432939510d2378c244841d0a9602a41e5845d08a5040e04d8c130266026c02883fd020e306c1548c148163038c04d805107fa0e3c08180b10a8a4a2c91081331312032409b83bb0af6022c58e828d164a105c47388c08163026c1fe813326ca2c9c1e288c9117202c45958abf00fa2cb2058cb27078a233440d88c91172014411b9389017e105c56380b1167d08de15c88c91172105c592410381362b32071c09b00a2038c08181b3046e132c1268c92846f026c0718051020606cc604823719260524126c1b3020e326c1548c94846f01441ff81b3099a324c0c2823705862ef211bccb518d22f1c396841707020a2c2ea410395ea038c04d810327121d8405f826701120ddc026410381c6026c0288103049a2c9c11b8b1d164a2af457482791bad08de0288ad7159e105c45b90f704c5040e044837700a20ffc0c482370e6a4a2c910839d024a) (ReplayFast.packedGroup 6 0xa8c26d80cf0ede2bd40d38081076617bc049838306ea159431685610a921b3c35884ef00b2089412580b301b613141dd819a81271f946498c7d177a05e46434081819e1dbc0498095065a02042f784eb1a9505e623c83cd185a041c0be851482333d8c12640cf811e0f5204fc101020a2bda047c09f011e064c1f0408f813e05e404780c502f5023e0bc8781013e1dbc08c822903da096c0fa8377011e06bc067425b82f2027c3c0825a83db284c55781ed0581096e1608a8a82f3027c0bc80c500e905e604f811904521dbc0bc81f506ee2d9c047c1f5011d05e604f807482331dbc427811902f2033a0f6c1f506b1027e21d809f03da138c180820f0ede0eac0d983a3098a05fc7fb928b24421b9c32280bf024a2c7455e8acd036f122c40e91fc813f1d4c33681ed0e761e1446a87f109c60314180809f02ae1dbc0db8203990e2d9c5de8c93185a05fc91085150dce049427441ed83da06b421981ed8ede07b44278202847b48e48b0822b80de03820f6c76f03da080e5b38781170507b60288133053a0d6209fcd2b027d05e61158632816302c405581b1164502ae00780ab00a2292401f825b011102ae0bc86150156080c0f685b1001e2a0a0f6c03f0a4e07b40bc839d0a8a1cd405884a5001e298411e8bad02f108f635d84210f2617c20bcc1ed01560d8c39d872d016214c401f800f040606142d8825f04d205e411e826d051e28c41448a56851f003c5498a3908aa134453b4289930e01f2136c0b1047a1cec01f800f01ce098c2348a3308aa29ca134c583024a03441cc8a6915362a441318a5b05160e1418386e905be23240f2829f0f61098e11e81eb09f613bc2c180a7089a4c140a08145067215ec1eb81e92272116212fc0ab03da080c0c283630a2202c401f800f04be29845468a3f0a76232445c807d0e8628c4303836d1b0a02ec1258a57043634a212fc0b1001e2a22101c00f141102ae055800f1b0e2a2a073c0d101cd07b6007888c81ff00fc007854703ce2a8c07f822881634c3405881cf836206d457a41cd835614720bcc00f14c103fe07f815b81760ac2077c22901de069c4ff40b1a61a02ae0078202807f00fc00782c111b901d61608a6080a7284c0d98a6a807f003c1608a2101560734007884105820e3c029815b007e01440bc83d313fe29345238075149d00fe00788410a8e02c4068803f0b0502c60078841071e151c05881ed2516488406480cd04be073c1c7818906da1ffc17083b084bf14b42a287350312109418f86bb0946097c24040b1801e0e3c25680b0839f0b04165884100a6098c0e78a8a84c70b0453d846b14fd073e235887b1465073600782c102b607340558a210b06034400788410a8e00fe11e81cf007d08f630a81fa839b056c0078841058203bc0e68a1f1446289c50c8531047a372c5148d81117e203c4fc8361106228ac3c98d61051e285a11ec00f07c207360ad80ab0c16003c1c78dcb016308f40e682c11502285454e80b104b3359c51c41cd801e359c160878d039a232211ec00f05dd089e53281b31419088e4fe81b31475056e98680aa81df08a40288a1a8157089c007c0ab034e0174010836d06560ec41a0800f0176092c303837904da17dc9b293631ada02ac5c18975116e43dc13485e31709003e010805d06da4d949318d6d06560ec41a085f726c6199c05581a704d2135426d8547044629d423b800f213a133439190b321a248e41f98f54804300840d380aa81271e6c1e340758a2603ba02bc8751939008602e8021043e0962010c09300ae096402e82632516488426582750192033409b83bb00ea022c075845d0512056c14a84d507f208f4649815b0156041c01082e5055231fa11eccb108d6328202bc05d00ae02ec04983f9099a0dc41448c09193a02ac2898c7d037a326202bc093015608f426d84cd0a8e11dc02b8371051202ac02e826306c2144c26a854b192621fc08387df032202a49bf409381260174099825985122d9a049c05d06660964049828909b602ac26688b111f6144c2a5887d21ee327464d8c950c36317a049c289012a1e6c02e862d09361f3c04983b30bde48643ad8c7c84b3096414484db11f601744588b6709aa326c649846b04c50a260d980aa84b302ac02e879b0ac213bc885823d83662d9a111cb7308be2dc20c3c8751811005e1dd801682e3069c1f5413381824a2c91080cd019218a409b83bb00ea1eda055c4db02664d9402e80950766152419680ab0bde0ccc90c83dd160a2bd40a9c4bb074a045a099cb23030e054c111829d00ba04cc1b68d6d0bee05c411e853504b20d8c4188b26847b2abc55888a90479061e111829d02a601740998e9d06da0cac6b685f702e20a240c38aef15ce2bb432680bb0a220d8c95a860707f5061e02e813302a6088c14e832b06da35b42fb8171051209642888363057219340c383fb0c0e4ad405d84cd16250ae62fb8b2684b3054c59241878c9a0a2c0c38d290262096487c4289955e139c5538ab1115202ec22292b5106e23220b8c1711599088e56f805d02660db419583b1067e498c04a84470e2e141a0b8c05d08a204ca0a9c26d02672bd40b88af5164601740998761043e098c0a98275164a2b343b388c30f8209f41448ae882a71d8402e821f04c6054c56582b915ce09f46eb84d5162104ce59182d102a6)))) (q (q (q (ReplayFast.packedGroup 6 0x488430a928b0192005c04581370ec201b41ce81890e6a00041bb818307da1c3c10b416d801e2ee43748be282b7003c5c68b97121e2d52043c00f09b2013433680010f5e1d3c0438133801e107a043c00f010e04cc623800f0cda000410f858301a202540928137027203842bd86bd0c7e417c13f816f17d104ce007866d03ee199c0f89060810f003c336831905d607dc33381d520c1013600784d9164205dc007804d09b200040438119801e33c2043c78f02660d62026c00f09b2000404381191676343c66a804d034a2e52026c00f0002013208cc00f010e135426c800102fa046459c8d0518a21d3c2d88cfc8233003c26c80010232056c66b804d86660ddc026415b89b21dd40ad800f012a0cb499d83b30bde486c26d864f02a6330c2d88cc08233003c26c8c46809b0ccc23783b3009a04640b6417d801e13640dd84d5012a0cb499d83b30bde486c26d864f02f1021e00784d509b200040be8d0f16723414628874f1a2233f4396851b030a14dc043417d89b213540078427012a0cb499d83b30bde4ba490d84db02a632f20bcc15314e905de00784d906a505c60078b2082df003c5f1813b177103ee00780fa82b7003c26c8b20810f041c23c8417116e230443987bf010e378a091c61116c903fe22592d281e7003c65e40ef8f3a1412067c00f188d032e0078ce08163003c5ed40ab801e31b2049c00f16fd023e3bf8775173502269868020810f145c365842d085e12341e0405d8c1e18345dd4051801e33ca01fc00f182d00de0078cf48043325c007c021036606d40078a0880430084007803700a206c401f80ab012500fe007808f00a10086065930d00a206c40078a3f007e003c02881b1006e02ac0438a850292008407781850f1a232402e8a5b11ae28da02ec03f001e01440d8805d010e03bc1b48185024628c2043c0cb059e00fe065800f007e4c340b7403f801e01440d381b11432032c0108037007e017422288c9117225d4426860702e20f3a010c00f00a206c40108a6d261a008400780510362237c536838f148603bc02e8369030a2a6c091825880bb014400781b1010e032c16784ad00b9021e2a381e71b0e03ca028c0cf001e2bd4028808715be00dc01f815b0111021e0288a090162009c58f803700aa021c3318ae900424c340fd82d1006e00fc39d80e704c611a45958abf05ae2c1a058ca09035623f203ec339260901462888037141206ac03e805101fd01f69868acd141205dc04380b106c60b042888037078a232445c84170e86181c0b88b1f09862cac03e8abe816300dc0588055159a00841688511006e06f458284d1163905de1b18a0903560b04166930d00422ac429985110e7600dc5568495119222e43a185390c0e05c605d83292569003e01b800e819f2c946c380cb806e003c4434093804e2a12043c021164d014e3c786f90195008601081710c2a0142010c0210c16073a010c60b006e05c42a2928b004207ac0558223044e1bdc3ea870d0fa205240678f6300a6130c04381b304fa28046eb8a0a810f294c1458a0300a60a7401b809314c6047404386cb1a4a3f3c1698fa88043182c01b802082e3182c0e0411f81ea047a09fc30f268e4c12091c03701561cb403e821d116e364c542814914ad017601b805d1515032e1cb87db081a1aac32985ef0d520162062c31703bd026e032814c80eb04bc529403b871e0a1201bd30900ea00ec01b88f280eb00ec4028037806e1dbc2a385bb03ce133401bc0370076157c04d403b80761dbc03a80c5108211bc1858373036210a2062c4cd00eb00dc01d809b0ef606cc59b403b8ede00ec01b937d041e01d201dc0370ede032c09180c50076101c0da82268247032c3b78547024616ec0f34123806e01d2065c0370ede04fc065837f007700ec13b833f066a0b0c09188190ff9032e09f80cb0f020aca065c13f0871026e01b8c9480eb143464a40378ede47ac01b80750f06200203ac075006e240c64c4037806e1dbc06592fb00ea026c0b881770efa06c4545417783622a220b8c76f24c6032e01b86150136032c3c18238819700dc30a809b00ea05c204dc0370ede01d406587830efa05dc04d92fb1649026e501809b04760b020bbc76f24c6032c3c18af481e70734471851c806f4c2401b40cb80ea2c8a01bc037019601d4252876f0a8e079c06787830eee05dc0d88901147609d448b817f1fee4a2c91080f3145a0c6c52986e70c8a02fc0928a63070206da0bbc73314062c0416089170a8a3fdc1ce85f10a5613c2067d00b036206d457e403780ea00dc3c181b3164500de2198b67019e1ddc065803704ea327201bc075019e1ddc065876f193a129491084d5026e00dc028829d04062bd2067c0751931032e03a80ca813716ac3c18781167d023e0d388fc80eb4c2403a40818ca61d9203ac0cf00ea12942a382651112020411481a103cd020603a876f019e05dc047808101361dec0d38b67053a151c25f8050810302043bd8af481031dbc06780750dc605dc160808f16022cbc50a8b1b064a136c7178b0d08be0f34192829d0a8e06b41d483f720ca12a4028407580ea1dec047829080eb020406781791d2a01d20bdc877013e22520bcc0cf02f211cc040876f061601d20bcc4a50a8e020426e409390ee027c0d88ada80df4584853806f0331020626a876f019e) (ReplayFast.packedGroup 6 0x69c0d781a316d5061e6448c5d19220124645416d811e2e620b4c5d9211a0fc47a44057830e015c6064105894e4922081c4f324f1039e29184b9100613ec99440ad818602b2053cc49020a2caa045c79d1ae501f60d7802080df0374945403b800201443bf9309004100260008009006e1dc4028400984fe0e3c1d082b7016a03cc336803b01a207ec013858303ba07dc03781b900fa0ca41d88339258a09bc896912f039208140fe80a70116093c1188103219e002483c408b816a0adc336827f007607ec01381b9014e01f4068838f06520ec419c826f03fa4b14897912d039201bc06f831f0115029e12f81ad05c20a24331822280fb00ec15b827f01a219b405a80270b0606e400a838f03f647ac39383b10cda0ce41d792c5225a0f0a037c0f3016a0adc13f803b03ee03442c181eb09f613bc33681fb071e00040738477014e01bc2268141028a15ec070804508b205a41af866100fa07a2037c27f007601bc32281e906720ca48ec406f81e602d415b827f007607dc0f5852f004e19b40fd800100de174c34c88a1114643dc45c816d036607c445281ac82db1d743ab838502da0a8c42682b281cf03442c181dd03d613ec277802703f6000417680e71f5a00546f88329049e40b40b382a504b507de013845d06b6039c0e68037019e0a1433180aa80df09fc01d85830cda03cc15b80d1071e009c03780b503ba07ac27d84ef03f6000433690451f5640fc8968477226e07dc06f844b022d07de7b78459031e100c1a88abc807709fc1c7866d03ee199c167904500de0c1401d42cf86de0b3c13f436f807e09ec05842d185a209ec17042b786de09fe05a81de822306bc0e6410fa0c2043c08841df804204e60e68137835e05c2088c2d7035a0444101410f84f609fc0e740b58cda136408780b50cce160c09c813706ed02d605a89a9012a077a05ac09509b2043c33680b503be199c15b808683bf043c33684d903be07dc1cc80d10b064e4c07480e1077602e423b41df821e136433680010f5e1d3c0798f6703be42ac1f883f321b6439486592d90b824e1c1f141df821e136433680010f5e1d3c8308f6701e6077c87283f50d0e436c874844908ed077e08784d90cda00043d7874f20c216749128fcd06f203847c1818f03ea07c408880d103bd0de641e864921d21a2c86d40b589b2043c33680f3071e0ff403780b508ee0d6c07480d103ee199c85940b5871e0de405c80bb016a0eec93b819d01b613bc27d8df105690de633680f309b20ff41c7806f021e038406881f70cce498c3918299065613543278218856b0cac15a926285333d3485e83f32121043e26c84cb021e17dc043410fa51603242438545073a043c2f486150ec201b414c437781a210fc6a5857b08ed0d6e23082c082570dec07b40f381e604ac58281af14e103ce079925918f904ae26c80f280ab3d6c0b28fc68063133c93f8c1306f216541bb858f0cda39a431f927f02560d6c26c80f706fe1d4c02a87710cce43a426380308703036c7c0437f86f20ddc734858f025649fc1bf84b107020e0c2da8ad117421f9c5f8438395b22e943f38bf6870330442da8c0e86ff49fc09583770b1e0de4734835b09b203dc2338c1d077e2fba1bbc7ab06f104ae93f83790b2a306a02ac37924fe165402a8771183501561bb847902560de42ca927f18362ff402a8bef0f5611ea1bdc46d22290de61bc84d924fe0dec51f437d8a7e14943ce855686f706bc5664379a4fe30221bbd27f1825087e000821e86e711d45e243718c1a2f321b5c2ef07f50d7e2b38c3486b7183c3068b9e82bb3f2c0ae908286b32aec3078b1883c307845a3860f16ed0d4e47a8b74868f2b1446d8b16866f0bec14586cb1b710cce7d781651e6d0c9625880ce863f02ac0e682fb019d0bb6176863f20990c6e2ce85a30d710c560e08265034a0b0a148c82510721a0434890dc837b06f41e6829086230f8c2058854861707d43ba81f086031bbc369845a801f003c59442ef801e35ba0fbc00f03ed0006007800081ef003c07b4127801e049a176c00f0d790b960078a2485c3003c51a42d7801e2e8a169c00f16a90b460078a40859b003c61142cb801e3352161c00f16750b060078cca8573003c5ff42b3801e2baa158c00f18510aa60078c628547003c63c429f801e31ea14ec00f151d0a560078c9e8523003c67f428f801e3402144c00f17c50a160078ce884ef003c5984275801e328a136c00f1a0d09a60078a6684cb003c6564263801e323212fc00f175d096e0078a4a84b3003c619424d801e314a11dc00f18a908e60078a948453003c52c4227801e2a5a112c00f141d088e0078bb8843f003c5f3420f801e2d2a101c00f178507d60078afa83e3003c59e41ed801e2b820efc00f15a507560078c20839f003c60541cd801e2a1a0e0c00f172906f60078cc48377003c65741b7801e2e5a0dac00f19ad06ce0078d128363003c61241ad801e2fa20d5c3230a0d069e57e81a9155906863148d9c8333326c0d481af155d064e93f85f083072db43b88b6a82fb329c3b88ca482df1e440b7817681df149407741778736127a0b7c57f26e1024619a92b28117173411882331ed5021e0108017801e005c26c841e809b003c0d28b54802f021c26c804d2442185494580c9002e1d84036866d01160cb4048408b801e)) (q (ReplayFast.packedGroup 6 0x414c06f8f7d049208bc03d4311a11e42ec12d90b0861f19d481f42eb85d63d52186d0271f3a3e0480c8253074a090c85442eb85d64272185c0010aaa4a4a181c3010d1619cc81d82751e710c0684782751e950bfe26a80f685fb092c85042a5854a333c3088bde824707743088abd035e068c09142fb9d6a326c3bc8cfa85f30bec17c827504b63d0217dd0651e7e03cc83b42f99e76093c83341a983920a340d48b7285df3fa413a8fdc85db057c7f742eb84ea42ca170c77917390b567a98275212d044e08990b4854b183c1b84123968a048c5b54113a12609d47a7404998ca015c6508ca5009232ca045c53f031214943ce808b228e1d2c0b186cf022622d214acf5f02d641fa146c1c9190d0a0e0ab81da84c70d1c55e861106b1017664d805d04c62f1209fc13f02ca0564798413f827e3e92131c60f051a3332130cb7b034606a457b4149a5a608d40754133852a092c131411182e205240888132829305c40d781cd002e0524099411184c20442029c02103220a941418053002d0a0e1418118854b079c69582d480a70c340294269801234bc08c4097812e0a9413442d581760462167d25903990b0e114814e857741248208683208504ae546812b03990ade19a924c854b025c15482fb04b1028605082a4856b085c10c81fb881607ea159c73d19350ac6649824b190d0a962208424843748e427a80e8838706bc587417d8c9a070a03bc07702fa1de410d40779a1a01dc654429d863644b2148c1a502e10a0e004813285030a3c3ba829484ef009c04940f387e603ca13ac3f101e5096e1f780f2849f0fd407942398f1e0c02101c3730405005e1d08016846702dc16a4229a4b20022018c0310011089e761800080b71e4c02d422182b2059c7eb421d814e18f210dc0771a11064626385ff043613340f340978322025a10dc0090faa04620fdc64f02d107de01d811883eb133c2a8854d0575017e118859104a60a0c410881f113219a402f41e183c20d4a077c291107203bc10e412d825a1562077c8390cf21a1482d40a78002136400080a708da03dc0778d8703b507c60b381611f4503be0fd8375014e00042aa91470c42153423680ef01be399406e873322c6066c1ca8175098e07bc2fa836483df01944ab9169029903be0f780ef0002029c23681fb06ea1ccc2aa854d228e1d2c30386210006029428484970d7e0f2424080f5030215d407b41ef898e00020f6c79d000103be0fd8375127d029621a8425014a038205ec0bd01e5035e011801d01ad029e1ba81fb127e00043ce86370f5a0dd407787a100021e740fd85e523d6131c761879d09b2135c07b811d01e607dc05392390621072623080f2820f041c347868d2059041e83b8693205d029e08385a7014e027c23090b9207e0e9c836415381e6072445d85b2827704ec34781ee82773f5433b8fd2822f0cd418140ff822e03ca069c5a32375027e0ab809e81a308bc1199006817b41b45789062812f08a417c825a80c30c6c1ef4027a4fe002408c930d24fe00842c1802724fe002408c80d100c2025c85380f3012a038407481f1017a03fc2f78152817b1354030d27f001204640308281004e03442c180bd24fe0024069811880c349fc004811901a607b42c18125004e0344945927f01f6018412d8269044e08a411c8775027507b6013927f010d018693f802124fe0344945800103da06bc03041eda4fe055c0688583024a009c94581ec83e30c8c013858324fe002408c80d304420344092928b000207b410d806101d211bc03ec07d01ed07b60f681f104b609a41138229027608e20f8c1af0377096413a824f037507b60f681f503e20acc09d82768443009c93f8321010d086e93f800107320344013928b012a002408c80d30646080407d87250b9e191410d8221054a01840c2829d0eea06bc113429d84b209d40dd869f055105a620d816901e50a66815824b879a03ca112d149023901b6036867d042e01bc35c41c9839208947db83f51f7108961f983f11f85041e1258fba801f003c112825b020e0a72125cfbd07de3ed20e8c47501f502ee00481e681674d94195912707220db48ec82ef0cce498c1588095071e0d0474e8723064e3f4405981d108d202ec1258971053229d2059c0eb01d202cc4c242b1812a0ad2152c35d06ce080a150c0210eea00da13fd30d0231003e00780ce849f198c15441ef8cfe3fc209fc15f1e490406876813f061e07bc08090f1071a0ec4800833926921c2c10886f303c64c34896421da0a619cc82a41fb8a4a0002080c31307261b248ec409f82f6027c56d40a79892040405341f787b2384c25b419185fa0bfc158410f84b2099414a85ed0551018618582c2801300240b881af00c2073205ac66d0f5e1d3c1778667021d018626d80b480130084000805102e200241c78d670161002603080ab00121dc437e803680c30e3c1b481850e5a018401f8191116e00ec4264191843a364c87980ce80c3009c30a8285006e1dc41504009909a23043df851f06d207dc01f90f10c2a160c17580cf001205040e6810100c2064405782c083ef0524142884d116e43dc4878bad006d07ae4778a8883d304dc01041dd961e068c0d78b6483b7264455481a915e905ce204923882d305a42ec81db02e505560aa91a483933c7479083ef1e4506e653a8461034f) (ReplayFast.packedGroup 6 0xa2c098403b807e07dc08c800900020c1c29b88c9119e22e43f5884d041e020412f803b032d021626681cc81071c7415f40818012083c111812f051101f60048001062901ee01f81190002087c13d82cc80b71ca493a8020806b10f40968034807f00fc09c8088809b0024049403f899a00fa010c00901260a44010403f801e02542f783b32676135426d81fa8013002408c930d03be133402d80090232013401f8086809b003c6a580cd019202540138321022a06041dd86c314de075a01fc00904fd00f67158017811a005a01dc0bf06c20614145832f0dd20c1c16f88c903ca097445c826f059a213416b403785aa42e200bc04b01d5003e23a930d03a2005c1508475261a0084237800f01ee11d409b400f88ea003a00bc4750002014401d8475002e008401b847508de00fc16080d5015e05c201bc46f08ea00f400b8027057a0bfa00bc475009a09dc23a80170162013423a807d01f601ec30980370f2e0e440b88093015e15147fb91010d420e0201bc0fb012605c401b8385007e038c3d48324809b11d423781710346013203ec4751a5e02aa03dc47508de0b0201ec47508de00f4160404da6ca03da01ec45d08e6005c23a80fb02e2032c058824b015e1b7201dc475002e02c201ac04d039d003e26a800e802f005c35391eb08ea00d40728090802f4c3400b8095006b11bc07b847503d1005e9868475002e003c16c8270802f17bc00b876f0d6218743148085261a00f423a800108de11cc03d803b062e031401a90630da204cc0408775010500ee2f78171035603ec01d809d03d203dc99d84d5048208fc97b828080f711d40b8930d08de11cc455933b00f9005e2f781ab08de11d4239803d261a021400b80f70002025c03d810f098606ea04bc13701ed005e99d80e5065a22ac83184d5099a005c09940858bde4c3423a82f70a0e0214048c4cd010d021617b8507012e01ee02d81e6807b11cc90c803d1b2e00f4048847324320bdc19485ef1b321f4c18b86b10426074c042807b032208f203dc6b108ea01ec01381e680f7181c0018085000e071c30e847501f611bc07b84730002038416384f5014a15cc04c84a70192150c0a1814708fe130c19f850b26ce03f405d803b0502027403d83368177043c1ae8dbf117a209c06580cf0d960aba04ec23b0eea096204cc39f01ae071201ec09108e611d406e80df007a0db443783b8807b06841f3857324720bcc9298095243200043e98099040e027408b803c813b150c0f340999b621caa048c47308ea1ab404c809501ba037c91c82490122081c9578091224e079a04cc6af08e648643938216810706f41654081851e092c0da406d8b1a072a02dc26902220082007c19101f61cec04c808108de11cc3c780d1001e016c0ff806d013e0082036c00f00b607fc01080bb013a064407d873b0132020423784730f1e0344007805b1c5e01b4060865b07360a6c9b780c709f21c44149808302f103461f1914f1d02085205dc00f00b60274040847308de38bc3c7809900da05d418280bb013e0304063871102f1030606580b1007e0b0413c82988177003c02d81ff0041027e1d283a920910276040847303221372040c00f013a016c3c782390d6a1ae432b8080813b0274007859f00a5027602d800f04721e3c2f781d90d6e0a5c33e826a80b70c8c007c19100da02743cb9263001e0474194805a813b0644036808703cd016e02d8127029e0ab47d0409980da026410481e6813302cc0c880e5010d01b63c780270a8a030448c85ef014601b203dc35706c6099203cc301216100ee1548775053d002e01d86a5001607dc06f820b080a0374394820500f1002e03d803b0416101406e846d012a083410280f70e4616f435285eb099e131c38e830b24b200bc924800b0132198489786670c020c7469982b7067e07d4162815d018601dc04f84191f49026635285bd0bd64964017816f202619943008711099e0644005849f067e0cd40fa82c502ba030c04f8fbe80f700ec352807b005e11b406e800b012a131c2a6855103de008c07c8ece80f700ec10280df0d4a082c20280dd03ee083403cd0710e460c3482f403b813201e420280dd0076423c7ca84052086407c06f807b040e42ec7d38f77045a401a03dc405203e42ec12980dd02ea027420280df1eee41c41d2813d02ce090c3478fbf200e4324020855500f619b423b407b88de11b408c800900f61d1c33380bb256a0e4487981e2813b03dc23681cc80f70adc8ec81e6807701e40ba80df01ba07f4100803b00f640e47c88f75200641a42c692eb045e0e943fb809d1046109c143866d0d1e35ac854407b83fa1724100840501be03742c58f9520863ddc80380d120e24bac04e83a50ff2109c121883301ee09440b38bd11f7e023416481350c8500ee12490531efa00ec80a855521c60eac1178eda80f3101406f80dd00f2019c2e488a71f2a3f8c0ca80951eee410c0fe824901a2285c0b0820120e101e606f80dd21763e548218f77203e01e47f1403ba02a414c01d80dd01be01ec7cc8f7d04920024013822f02320b5c1298257204643743538201077202b4101403b83e60464004803a83e73d6423780f705da3fec85d403ba0a600ec07b821308560b440f982e4807700ec8718f5902d61c9c83e42e59eb242ec16386c505da4d6c172407ba02a))) (q (q (ReplayFast.packedGroup 6 0x37c19983ab1932015c3478054808f0244014803b0066053c281850100fa0f2445a856b0af2031201dc0fd0122003c019805b000200a428185010152037c06d8095012e02ec08390c9027e011c249822501ea0134360848101ca03ec045803a820f025c06f80a9020e036c05d800f023602fc0d3411b8d121a1c86141079e6a020c0af8fd281fb00a404b83e322c215cc00e807d090103ee01280fb2025022e04583ab1f12020c11b408b811606547f080830d1e049a045cf931f121a3c0458f8e8003000404b8095000a47aa068c579043a440a05bc07d007e140c2808119079215d2000c0950052036c0078001014e440c05a819b00fa0f2205ac03300b902c624888b4800300a42808095001e18fc06d8095001e00cc01f805b03b602d4000819a80bb003c0ed805a8053001c0018607000e000c19d8343031202540078091076e451c01480b704c607840d2805c805301f4003818d031600a406f800f0066016c08d91a5016201c41a18349031200fc3888d5d029d02c604b800706760d0c04883b70312037c04a800f00b602c48d380fd034d02a604a80970c924b4c455804b107a15a405480a1015e123c06880078a120cf400340d186760d34068856e81fb0aec343868f00061ee2068c2470035033e067803f163e1ba457440cf964e1b9c067817f0505029603e81570252029406380cb819a076a063c14901960724063905104c200c413e8c928197070c64340c783920bf2052c157014a08a4088814e814b055c03e90a7014a0bec08781da814b19b405280c701a2032c0a7814902fe028c07e85df0bba1c1c08385fb00ca0c441d482b2825308a4876814e8163055407b409b86060bac03c8303061d010608f84a7013500ae209802b0082023e1ca8141095d019685a909304b642fa031cf2d1e52096c7974005813a02440024059862e0052002c1ed1076242c0f6863f046604a439181690162023c393807d006607b431f883b00b21dbc002812d0c7204bc031810901760cd41a080d91b4d018e2d280b1011e1c9c03e876f000a019403184bc825f03dc0ee8261025e092c84540638ad6181c001802700c607e433e83c922021fd40a2412f83720772096c0f70c0e000c2bc85fd0a120f2471b812d010a0ba412d81f120dd04b61108fba8253005c8c541279fb2022e650824b19990006045800082434a4c000411f83de000208cc1f50001045e8a58000822b4a140004111a1d60002087c37d00010416082800081cf039c000410382060002084c603000104060b7800081fb064c00040fb82ee0002072d2f10001038e2bb8000804b009400040d78242000206ac1090001034617a8000819f150400040cd8b1e0002065c4b90001010e02180008193103c00040c7a6da0002060d163000102fe42d80008177492400040b9a2b2000205ac19f000102ce8c880008163153c00040af8a9a0002055c4c1000102a62908000814b14f4000409d8f4e000204cc53f0001025e2388000812b11b400040938f220002048c5550001023e2a980008113154400040878a460002042c28d1931016e02d8a8881073cd407990348103058c053883a80ef17f4052405b8002131c00080f700ee016c236808102d2135c10d4081800203dc236807700b603ac22780ef088602e407485230cda01a401384a70946199a02dc05100b501f6267800080b7000401f82cf01ee11b4291866d24721c6c013803100b615dc33381eb208901ee1678a0d14ca06945114077800203dc039871b0e46163a039d259000101a6167871a80b709f453040598f560002029c05300b23d5c12d8f5c80b303cc13a90d280a742947a2824f213d00ce26c8000800f000427e83450aaa014400284d9000e003c06e83b722c612e4399873501ee069c75a8198800f000401984d9099e04740288555000e1ce427e834b0a0201cc25c821301ee486469e81651b85014626b8000806700042aa80070e720d3c39b84fd068a1ccc39a834b09b2131c26784d7269a0b140028d1b097211d407b807722c2014c0288bcf01be037407882450646066c31f82bf042200ec01986df00b204a409d8bdc80a3014469e4053800e0d2c394808280a305ac1918e7c809b142424c811e807f131c000403b8076060c5b7403b811e0b840b640358b8e00868af80690455002603280e0800305c400081a30099000602d803f0232000401081cd0012014c266803504ce02d201ac08700b602540d54009863205c402d803f03ee04640008101099a17dc0598009036606c40d6812d038e4dea004c00100a202cc2fb8101007e07dc08c8009006a056c8b6820e806b147c9518355016617dc080803f03ee046401a82d70c1e0daa01ac03f02320b740584021810a07340b8805b007e04641968095042e08640f281c7004200d42fb80b306de00ec01f81f70232002403d82d303aa0b5c15c81b102620cc425a407b807e07dc08c8009025a083c11181ad02fa0a2201dc03f0232002400081c1054606cc136807b02fa0b3201ac021065a016c04a8219038e021c0d5807d007e04640b881f7001200d2010c171004202ac142805b065a025410b81e50bee4d0404091d906720e34059803f03ee0464004803b036e06b411d884d116e23043f487bf032e02fc21f80a91bc613541474081807e07dc004800103820a8c0d9826d049a) (ReplayFast.packedGroup 6 0x16c065803300b600fc00080a5043601f40a4800b001e0044006867f0d1e1a2400982b12131004e019805b00021ca400a81611fd63fb40408012802b41ec83c85bd00271664918810122b5004600083ab207d003e000807d018d0036000903e801700cc02d803f0002029403e81c9010a06a406387790efe043c9108cdc8013002406680148013002436b81208013000c06c85eb001216a400587210421002e2b3806700360052004c001000603642f5807d25a60c4489685ad00ca00240fe827304aa3062004c73d19ed000e000807d020644b4001859d0b361ca404d803700f2045409081130172333439e8d03002232c2001d12d23d6000c019805a8007000c02a40079a6638f4699802d05e10016191811c80070084023803a800301f401980030012010c0008007023a346c0df8227001a025c0018009008602541ec8031000a0a940054005801e0014001802f012a000407087cd01221c4401f80230231001e001800f00b6001404a80010026007407087cd00d6003404480af01221ca43888007016e008e07d912e803b000c007805b012e00140398009008602541ec803100020072009c097000a003c00180730012010c04a83d900620004009801d801600d410582490245004e39485748007004c00780950102002400e804f0bfa001403986070006022405780330e52016c00380b70792037405d805c803b025400780d0802702440028097012a00241ec801d0026417c81c87290772030c1584013803a00c404b809500120f6400280130ce240ec39483b920660ea41584013803a004c824401d8062004c00e86890cea432a00ec031012e025400483d9000a007433f90a90e520ee405682b0803b4314009c0050002494c96c80e0800b00c401480050026024400e80218042011c8294013800a00a401880910026046c85d4021808e438c33f90dc8027024404b809500120f6400280290062000482c90531ee240dc07f8013086e037401a8f8b0042015c0114021805203747c58031012241640029053002600d40008f71012e025400483d9206e10dc72e80af0112001c806802100473f4c0ca8b728043008c0488095001e05d40a5805b21da0772002c029012e025400483d90062003c30380050102010c001804920b240dc01080ff01ba02240578f8b009a015c00385fd043a18e202bc175096603e408f404d827602ec0ca8b7b04962dca024c00f012a02040108009008600a401880490cfe42f2024c097012a00148618029812e025400483d90062003c0148607000a0204021806f0042412433d90ca80870254007900f014e01fa014c031012e010c024800b01220074041868f0051012601886830d0e024400e9048808700c40218091008d010e0188091007700ec874867b20bd00ee347867720b500260188001012a003c04b8567007644b400480910bd6011c026804300ae01bc0244057808e438c02b90dc808716942d0804310c618fa026c031001e00ec89680910bd6011c0048567012a025c026806f00ae415486e874121460eac158406f8d1e19dc82d8741207603cc79c83e72089015e33f905720a61d543a0903719a2092c673404d812217ac2b380490042430a024c0310122159c024867b00424122024c00f007644b404885670042432a023c013008e19bc3439060808f004c872867520b1004e33886890d064152004c091015e002419a803b007e0b9c02385690ad6000404a819d011e0f240094047807600fc17381110169002605780890002002400680470ad215ac04a83b7016a03040ce86350792001a004c047076e000400480b4808f00ec019803f0e2a0b9c1dc839500b900ee01d80931fee02cc05a403b801e1d1c0138033012247ac02e4035801e009c0378666802b00cc00a401d8002025c01a401184960b6a004c011003a041425380088043000404b8020806302fc00780258066015402d4013815e02240098011084a00340034015834e016a000c0af0112025c00080a10ae2005401f83e2802b000404a92d701be01dc0548097002a03fc000809701be02a4048809500ee4b5c00a80250053430c84b80f31ea50096012811b017e00a2012c0df012a000403b92d7002a0244054809721924314012867f017e037c0008091012a01dc054809721924b5c00a90c5004a19fc014c3ab001e3262012c08320a5005604880df001e1c74039803f006601f4394871107d2016c01280152192042c05682950eaa327200ac0db012a003c0268027018200c41ca8047193601243068186800300a4000801501be003c04b8091007e00cc39487110e3a3a0402d83b907d202dc2b9857901f6198401d80312196011c64d805702d63d7c39e8f6480af41fc39e9084808f432c04f83ab206500c61dc800f00ae06bc0188b228077009c1414031815a027c3389074803707e40604015807e0244007803300b6000401480a901be036c04b80fd007603e402383e900360054026802725160304333839502a201c4018800f00ab32640d78b22806300c408d8255010619c482a404d812a003c0ee81a70c1a066200dc0db012a0ee405f80c905860b8c0a683b706da006a023c5030a0202c200ac091000203f48648029007603e4007803300b6140c28080db008e03041ca807d002a1b0445a872b00aa0c8c026405581b64a2c00780270cce)) (q (ReplayFast.packedGroup 5 0xa005c02302b20032001c0eb0036086c0014009800a0004003872702061ca4028803f00fa0c2406991bb002a0064043845701c644b407780730011001600387270066001407b80cd00d100160038051003a000439387150e5200fc019807d00e6001404c80a3004e043c0668173001619ac00786b9090a004c00b808f00560c8c0678011035e05ea009c0990212066c00f833506820364470811c800b004c00e8001000e1ca4028803f006601f40028173003f00940ac8010803b0004003872900a200fc10d81688033034c35c4017800e00fc01980588027001c01f8033251900360168f2a800f0004017801700a2001c0b4830500420074028803f002e001c019812b0ea605a420592f900a60bc448a4007806600fc028801702e6007c0038025001a023401880f100810036019803f02e602e4530801700a200d400f4007806600a40958753024a006400b80b900a200fc01b801300b6003406c80d5003e027406b807b074a0a5c50e800700e900de0148019002e00cc08b8103013a016a014c01700a200fc0b98161003d00760b082f880330064028803f00fa00dc00e40198052006201bc019007e05ca00cc019005f1c8c05c802e804b3f7c0128fd8803300040288017003e006401980f7017201f40b08fdf006e02747f383a905623f6201bc085006b0e94006401980020062018c1670021006600c803f0062104c04c802a8063005c05c8051006a00c400f4035806603dc00b80b900a200fc0b380111f561c8c1d280a50bde3262018c723005f01442f7800a803300cc07b801700a200fc05e80eb01d20064035816702a500b67f0824f1fbd005e000802d0132005c0178395011e0672017c02d00a201f4327803d0036159c0138bd0805b02e4028807d002e00b4030800a805b014403e8149010e038c00b9327003600f405c8033013a016c89680ef034d00a601f80511d01009612d8fe080473ef478f824f1f75000e41e804b00c2000a008c0111f75008603182ef01e6093c7ed401f803e41b2006c00d206a096c820401fa0c6096c837401d80020ad200dc001002e0f7a00ac4150469004e000821a80233ef412d8fb4801f43040078001216e096c84a400f8022011486092170002004c3279327021642dc86690090d0a003c83982a7208e08c41d28ed300d9003e0229327046a193c10090092042411c08590b70d0a109c02f800f1f2d004e860849d1f8202ac2418011242e01140ab815902ce43347f290730402081c02090212012411c07682ab0072007c3f987f90cd21f647d3810d1f2e063c06c8f78802343040008f51049e42da007c0d9097a039a005c0250066) (ReplayFast.packedGroup 2 0x1f401980070e521c9c0008005001204ac3a9800301a646ec00c829d01de2a22001c001000e1c9c019800902561d4c01f805100fa000c0024009800a0004003872900a200fc03e8009001a1bac1ed9005002e002a006c009000a014400080070e4e00fc03e808701c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29931 : (runProg 6 (evenMask 217) (s29931,get4 s29931 0) p29931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h35 h39 h72 h78 h80 h84 h88 h103 h108 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,Z7523,(R u1 Z3 1)⟩,⟨(R u84 Z1023 84),(R Z4909 u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u108 Z1849 108),Z5528,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2719 113),Z6286,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3762,Z7725,(R (R Z167 u8 8) u20 20)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5028,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2133,Z5712,Z2133,Z2133⟩,⟨Z2850,Z6510,Z2850,Z2850⟩⟩,⟨⟨Z471,Z4108,Z471,Z471⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5147 u78 78),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2323 109),Z5846,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,Z6682,Z3038,Z3038⟩⟩,⟨⟨(R Z612 u80 80),Z4380,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5288 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z6090,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3280,Z7030,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3546,(R Z7603 u35 35),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),(R (R Z4929 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),Z5572,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,Z6392,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z227 65),Z3826,Z7747,(R u65 Z227 65)⟩,⟨Z1310,(R Z5059 u78 78),Z1310,Z1310⟩,⟨Z2182,Z5734,Z2182,Z2182⟩,⟨Z2869,Z6546,Z2869,Z2869⟩⟩,⟨⟨(R Z510 u78 78),(R Z4152 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u84 Z1453 84),(R (R (R Z5167 u39 39) u78 78) u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2356 109),Z5962,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6756,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z776,Z4508,Z776,Z776⟩,⟨Z1606,Z5425,Z1606,Z1606⟩,⟨(R u113 Z2553 113),Z6146,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3304,Z7177,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R (R Z7654 u35 35) u88 88),(R u65 Z63 65)⟩,⟨Z1139,Z4974,Z1139,Z1139⟩,⟨Z1954,Z5621,Z1954,Z1954⟩,⟨Z2785,Z6438,Z2785,Z2785⟩⟩,⟨⟨Z314,Z3878,(R Z7785 u35 35),Z314⟩,⟨Z1356,(R Z5096 u78 78),Z1356,Z1356⟩,⟨(R u108 Z2269 108),Z5769,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u113 Z2933 113),(R Z6580 u35 35),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z550,Z4199,Z550,Z550⟩,⟨(R u93 Z1490 93),(R Z5189 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),Z6000,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3181,Z6833,Z3181,Z3181⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4559 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5458,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),(R Z6198 u35 35),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3339,(R Z7263 u35 35),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3691,(R Z7684 u88 88),(R u1 Z102 1)⟩,⟨Z1170,(R (R Z5004 u39 39) u103 103),Z1170,Z1170⟩,⟨Z2042,Z5656,Z2042,Z2042⟩,⟨(R Z2834 u103 103),(R Z6474 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4062,Z7835,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1389,(R Z5122 u78 78),Z1389,Z1389⟩,⟨(R u45 Z2298 45),(R (R Z5818 u39 39) u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2990,Z6616,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z571 16),Z4251,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1506 29),Z5247,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2499 49),Z6046,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3242,Z6875,Z3242,Z3242⟩⟩,⟨⟨Z928,(R (R Z4643 u39 39) u103 103),Z928,Z928⟩,⟨Z1763,Z5489,Z1763,Z1763⟩,⟨(R u124 Z2659 124),Z6244,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3454,(R Z7364 u35 35),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3506,(R Z7537 u35 35),(R u1 Z7 1)⟩,⟨(R u84 Z1030 84),(R (R (R Z4913 u39 39) u78 78) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u108 Z1853 108),(R (R Z5534 u39 39) u103 103),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2737,(R Z6354 u88 88),Z2737,Z2737⟩⟩,⟨⟨(R u84 Z175 84),Z3774,Z7732,(R u84 Z175 84)⟩,⟨Z1254,(R (R Z5032 u39 39) u103 103),Z1254,Z1254⟩,⟨(R Z2158 u44 44),Z5718,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2855,Z6515,Z2855,Z2855⟩⟩,⟨⟨Z482,Z4120,Z482,Z482⟩,⟨Z1440,(R Z5152 u78 78),Z1440,Z1440⟩,⟨(R u109 Z2328 109),Z5858,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3082 124),Z6688,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4404,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),Z5294,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2524 49),Z6100,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3292,(R (R Z7109 u35 35) u88 88),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3569,Z7629,(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),Z4935,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1925,Z5593,Z1925,Z1925⟩,⟨Z2773,(R Z6404 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z247,Z3843,Z7762,Z247⟩,⟨Z1323,(R (R (R Z5065 u39 39) u78 78) u103 103),Z1323,Z1323⟩,⟨(R (R Z2211 u35 35) u44 44),Z5742,(R (R Z2211 u35 35) u44 44),(R (R Z2211 u35 35) u44 44)⟩,⟨Z2877,Z6554,Z2877,Z2877⟩⟩,⟨⟨Z519,(R (R (R Z4160 u39 39) u78 78) u103 103),Z519,Z519⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5173 u78 78),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2361 109),Z5974,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6769,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u16 Z783 16),Z4520,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u16 Z1625 16),Z5434,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2557 113),Z6156,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u124 Z3308 124),Z7224,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R (R Z7659 u35 35) u88 88),(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),(R (R Z4983 u39 39) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1962,(R (R Z5628 u39 39) u103 103),Z1962,Z1962⟩,⟨Z2792,Z6448,Z2792,Z2792⟩⟩,⟨⟨(R u72 Z328 72),Z3882,(R Z7790 u35 35),(R u72 Z328 72)⟩,⟨Z1360,(R Z5101 u78 78),Z1360,Z1360⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z5790 u39 39) u103 103),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z2952,(R Z6588 u35 35),Z2952,Z2952⟩⟩,⟨⟨Z557,Z4207,Z557,Z557⟩,⟨(R u93 Z1494 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u16 Z2445 16),Z6012,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3205,(R Z6850 u35 35),Z3205,Z3205⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4590 u39 39) u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5464,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),Z6212,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3355,Z7285,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,Z7692,(R u65 Z118 65)⟩,⟨Z1190,Z5008,Z1190,Z1190⟩,⟨(R u72 Z2069 72),Z5662,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2838 u103 103),(R Z6482 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4075,Z7845,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1406,(R (R (R Z5130 u39 39) u78 78) u103 103),Z1406,Z1406⟩,⟨(R u45 Z2305 45),(R (R Z5823 u39 39) u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3018,Z6656,Z3018,Z3018⟩⟩,⟨⟨Z579,Z4316,Z579,Z579⟩,⟨(R u29 Z1510 29),Z5263,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2507 113),(R Z6056 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3260,Z6916,Z3260,Z3260⟩⟩,⟨⟨(R Z958 u20 20),Z4679,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1815,Z5502,Z1815,Z1815⟩,⟨(R u84 Z2667 84),Z6254,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3460,Z7371,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3533,Z7544,(R u65 Z19 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4917 u78 78),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1857,Z5558,Z1857,Z1857⟩,⟨Z2750,Z6362,Z2750,Z2750⟩⟩,⟨⟨(R u84 Z181 84),Z3797,(R Z7737 u35 35),(R u84 Z181 84)⟩,⟨(R u93 Z1281 93),Z5038,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2165 108),Z5724,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2859,Z6524,Z2859,Z2859⟩⟩,⟨⟨Z488,(R Z4132 u78 78),Z488,Z488⟩,⟨Z1445,(R Z5158 u78 78),Z1445,Z1445⟩,⟨(R u45 Z2332 45),Z5865,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6698,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z696,Z4418,Z696,Z696⟩,⟨(R u93 Z1583 93),Z5302,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2529 49),Z6114,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u124 Z3296 124),Z7132,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3582,(R Z7638 u88 88),(R u1 Z38 1)⟩,⟨Z1108,(R (R Z4958 u39 39) u103 103),Z1108,Z1108⟩,⟨Z1936,Z5602,Z1936,Z1936⟩,⟨Z2777,(R Z6416 u35 35),Z2777,Z2777⟩⟩,⟨⟨(R Z270 u8 8),Z3861,(R Z7771 u35 35),(R Z270 u8 8)⟩,⟨Z1335,(R Z5072 u78 78),Z1335,Z1335⟩,⟨(R u108 Z2217 108),Z5748,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2888 u88 88),Z6562,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z533,(R Z4172 u78 78),Z533,Z533⟩,⟨(R u29 Z1477 29),(R Z5178 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),(R Z5984 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6774,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u16 Z790 16),Z4534,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5439,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z6178,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3317,Z7244,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R Z7666 u88 88),(R u65 Z71 65)⟩,⟨Z1148,Z4990,Z1148,Z1148⟩,⟨Z1971,Z5643,Z1971,Z1971⟩,⟨(R Z2812 u39 39),(R Z6454 u88 88),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u72 Z334 72),Z3886,Z7804,(R u72 Z334 72)⟩,⟨Z1368,(R Z5109 u78 78),Z1368,Z1368⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z5795 u39 39) u103 103),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 Z2975 124),(R Z6596 u35 35),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z562,(R (R Z4223 u39 39) u103 103),Z562,Z562⟩,⟨(R u93 Z1498 93),Z5221,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u108 Z2472 108),Z6020,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3209,(R Z6854 u35 35),Z3209,Z3209⟩⟩,⟨⟨(R u84 Z920 84),Z4608,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1735,Z5476,Z1735,Z1735⟩,⟨Z2626,Z6220,Z2626,Z2626⟩,⟨Z3375,Z7312,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R Z7700 u35 35),(R u65 Z128 65)⟩,⟨(R Z1196 u88 88),(R (R Z5013 u39 39) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u72 Z2074 72),(R (R Z5685 u39 39) u103 103),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2842,(R Z6490 u88 88),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z434 65),Z4088,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1410,(R Z5138 u78 78),Z1410,Z1410⟩,⟨(R u109 Z2314 109),(R (R Z5828 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3028 124),Z6664,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4338 u39 39) u103 103),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1531 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),(R Z6068 u35 35),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3266,(R Z6976 u88 88),Z3266,Z3266⟩⟩,⟨⟨(R u84 Z968 84),Z4716,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1831,Z5515,Z1831,Z1831⟩,⟨(R u84 Z2673 84),Z6262,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3475,Z7384,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,Z7560,(R u65 Z23 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4923,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u108 Z1864 108),(R (R Z5562 u39 39) u103 103),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2762,Z6380,Z2762,Z2762⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3811,Z7742,(R u84 (R u72 Z186 72) 84)⟩,⟨(R u93 Z1293 93),Z5052,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2175 108),(R (R Z5728 u39 39) u103 103),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2865,(R Z6534 u35 35),Z2865,Z2865⟩⟩,⟨⟨(R Z506 u78 78),(R Z4140 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u124 Z1449 124),(R Z5163 u78 78),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2336 45),Z5915,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6748,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4463,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),Z5308,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),(R Z6134 u35 35),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3300,Z7158,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R Z7647 u88 88),(R u1 Z43 1)⟩,⟨Z1117,Z4965,Z1117,Z1117⟩,⟨Z1947,Z5607,Z1947,Z1947⟩,⟨Z2781,Z6428,Z2781,Z2781⟩⟩,⟨⟨(R u72 Z286 72),Z3874,(R Z7775 u35 35),(R u72 Z286 72)⟩,⟨Z1349,(R Z5091 u78 78),Z1349,Z1349⟩,⟨(R u108 Z2224 108),Z5757,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z2892 u88 88),(R Z6570 u35 35),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z543,(R Z4188 u78 78),Z543,Z543⟩,⟨(R u93 Z1486 93),(R Z5183 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z5992,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6825 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4551,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5449,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),(R Z6186 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3328,Z7251,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3671,(R Z7677 u88 88),(R u1 Z90 1)⟩,⟨Z1160,Z4997,Z1160,Z1160⟩,⟨Z1975,Z5652,Z1975,Z1975⟩,⟨Z2820,(R Z6462 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u72 Z380 72),(R Z4051 u78 78),Z7811,(R u72 Z380 72)⟩,⟨Z1375,(R Z5114 u78 78),Z1375,Z1375⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5812,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u124 Z2984 124),Z6608,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4239,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1502 29),Z5241,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),Z6028,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3233,Z6869,Z3233,Z3233⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4627 u39 39) u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1759,(R (R Z5482 u39 39) u103 103),Z1759,Z1759⟩,⟨(R Z2651 u20 20),Z6231,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3417,(R Z7353 u35 35),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3739,Z7707,(R (R Z162 u8 8) u20 20)⟩,⟨Z1203,(R (R Z5021 u39 39) u103 103),Z1203,Z1203⟩,⟨(R u45 Z2084 45),Z5700,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2846,Z6496,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z447 65),Z4099,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,(R Z5142 u78 78),Z1414,Z1414⟩,⟨(R u109 Z2318 109),(R (R Z5834 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3032 124),Z6676,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z605,Z4356,Z605,Z605⟩,⟨Z1553,Z5284,Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z6082,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3273,(R Z7007 u35 35),Z3273,Z3273⟩⟩,⟨⟨Z988,(R Z4904 u78 78),Z988,Z988⟩,⟨Z1845,Z5521,Z1845,Z1845⟩,⟨Z2705,Z6274,Z2705,Z2705⟩,⟨Z3493,(R (R Z7503 u35 35) u88 88),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z7526,(R u1 Z4 1)⟩,⟨(R u84 Z1024 84),(R Z4910 u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1850,Z5531,Z1850,Z1850⟩,⟨(R u113 Z2720 113),Z6288,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3763,Z7726,(R u72 Z172 72)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5029 u39 39) u103 103),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2136,Z5713,Z2136,Z2136⟩,⟨Z2851,Z6512,Z2851,Z2851⟩⟩,⟨⟨Z472,Z4115,Z472,Z472⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5148 u78 78),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2324 109),Z5848,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3051,Z6683,Z3051,Z3051⟩⟩,⟨⟨Z618,Z4386,Z618,Z618⟩,⟨(R u29 Z1565 29),(R (R Z5290 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),Z6092,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3284,Z7033,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,Z7618,(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),Z4931,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z5579,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,Z6394,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z232 65),Z3827,Z7755,(R u65 Z232 65)⟩,⟨Z1315,(R Z5060 u78 78),Z1315,Z1315⟩,⟨Z2187,Z5738,Z2187,Z2187⟩,⟨Z2871,Z6548,Z2871,Z2871⟩⟩,⟨⟨(R Z511 u78 78),(R Z4156 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R (R Z5168 u39 39) u78 78) u103 103),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2357 109),Z5964,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6758,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R u16 Z778 16),Z4511,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u16 Z1616 16),Z5426,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u113 Z2554 113),Z6148,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3305,Z7182,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R (R Z7655 u35 35) u88 88),(R u65 Z64 65)⟩,⟨Z1140,Z4978,Z1140,Z1140⟩,⟨Z1957,Z5624,Z1957,Z1957⟩,⟨Z2786,Z6440,Z2786,Z2786⟩⟩,⟨⟨Z317,Z3879,(R Z7786 u35 35),Z317⟩,⟨Z1357,(R Z5097 u78 78),Z1357,Z1357⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5774,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u113 Z2934 113),(R Z6582 u35 35),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z551,Z4200,Z551,Z551⟩,⟨(R u93 Z1491 93),(R Z5192 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),Z6006,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3182,(R Z6839 u35 35),Z3182,Z3182⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4560 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5459,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),(R Z6200 u35 35),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3351,Z7266,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R Z7688 u35 35),(R u65 Z115 65)⟩,⟨Z1171,Z5005,Z1171,Z1171⟩,⟨Z2044,Z5658,Z2044,Z2044⟩,⟨Z2835,(R Z6476 u88 88),Z2835,Z2835⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4064,Z7836,(R (R u72 Z401 72) u80 80)⟩,⟨Z1392,(R Z5127 u78 78),Z1392,Z1392⟩,⟨(R u45 Z2299 45),(R (R Z5819 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2991,Z6620,Z2991,Z2991⟩⟩,⟨⟨Z573,Z4252,Z573,Z573⟩,⟨(R u29 Z1507 29),Z5253,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2503 49),Z6048,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3245,Z6876,Z3245,Z3245⟩⟩,⟨⟨Z934,(R (R Z4644 u39 39) u103 103),Z934,Z934⟩,⟨(R Z1812 u103 103),Z5494,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u84 Z2661 84),(R Z6246 u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3455,(R Z7365 u35 35),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3527,Z7540,(R u1 Z8 1)⟩,⟨(R u84 Z1031 84),(R Z4914 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1854,Z5537,Z1854,Z1854⟩,⟨Z2743,(R Z6356 u88 88),Z2743,Z2743⟩⟩,⟨⟨(R u72 Z178 72),Z3793,(R Z7733 u35 35),(R u72 Z178 72)⟩,⟨(R u29 Z1255 29),(R (R Z5034 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2159 u44 44),Z5719,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2856,Z6516,Z2856,Z2856⟩⟩,⟨⟨Z483,(R Z4123 u78 78),Z483,Z483⟩,⟨Z1442,(R Z5155 u78 78),Z1442,Z1442⟩,⟨Z2329,Z5859,Z2329,Z2329⟩,⟨(R u124 Z3083 124),Z6692,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4405,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),Z5296,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),Z6102,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3293,(R Z7112 u88 88),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z35,Z3572,(R Z7633 u88 88),Z35⟩,⟨Z1091,Z4936,Z1091,Z1091⟩,⟨Z1927,Z5594,Z1927,Z1927⟩,⟨Z2774,Z6410,Z2774,Z2774⟩⟩,⟨⟨Z257,Z3850,Z7765,Z257⟩,⟨Z1327,(R Z5068 u78 78),Z1327,Z1327⟩,⟨(R Z2212 u44 44),Z5743,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2878,Z6556,Z2878,Z2878⟩⟩,⟨⟨Z522,(R Z4164 u78 78),Z522,Z522⟩,⟨(R u124 Z1458 124),(R Z5174 u78 78),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2363 109),Z5978,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3100 124),(R Z6770 u35 35),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4522 u39 39) u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u16 Z1626 16),(R (R Z5435 u39 39) u103 103),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2558 113),Z6162,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u124 Z3309 124),(R (R Z7229 u35 35) u88 88),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R Z7661 u88 88),(R u65 Z68 65)⟩,⟨(R Z1145 u88 88),Z4986,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1963,(R (R Z5630 u39 39) u103 103),Z1963,Z1963⟩,⟨Z2794,(R Z6450 u88 88),Z2794,Z2794⟩⟩,⟨⟨(R u72 Z329 72),Z3883,(R Z7793 u35 35),(R u72 Z329 72)⟩,⟨Z1362,(R Z5106 u78 78),Z1362,Z1362⟩,⟨(R u108 Z2277 108),(R (R Z5791 u39 39) u103 103),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z2965,(R Z6590 u35 35),Z2965,Z2965⟩⟩,⟨⟨Z559,Z4211,Z559,Z559⟩,⟨(R u93 Z1495 93),Z5217,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2456 u44 44),Z6014,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3206,(R Z6851 u35 35),Z3206,Z3206⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4591 u39 39) u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1712,Z5468,Z1712,Z1712⟩,⟨(R u113 Z2615 113),Z6214,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3357,Z7286,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,Z7696,(R u65 Z125 65)⟩,⟨Z1192,Z5010,Z1192,Z1192⟩,⟨Z2070,(R (R Z5680 u39 39) u103 103),Z2070,Z2070⟩,⟨(R Z2839 u103 103),(R Z6484 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4078,Z7846,(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1407,(R Z5133 u78 78),Z1407,Z1407⟩,⟨(R u45 Z2306 45),(R (R Z5824 u39 39) u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3021 u60 60),Z6658,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z582 16),Z4328,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1527 93),Z5264,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),Z6058,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3261,Z6948,Z3261,Z3261⟩⟩,⟨⟨(R Z959 u20 20),Z4691,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1817 u103 103),Z5508,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6256,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,⟨Z3465,Z7372,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3534,Z7545,(R u65 Z20 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z4919 u78 78),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u108 Z1858 108),(R (R Z5559 u39 39) u103 103),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2754,(R Z6366 u35 35),Z2754,Z2754⟩⟩,⟨⟨(R u84 Z183 84),Z3799,(R Z7738 u35 35),(R u84 Z183 84)⟩,⟨(R u93 Z1286 93),Z5041,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2166 108),(R (R Z5725 u39 39) u103 103),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2860,Z6528,Z2860,Z2860⟩⟩,⟨⟨Z489,(R Z4134 u78 78),Z489,Z489⟩,⟨(R u124 Z1446 124),(R Z5159 u78 78),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2333 45),Z5868,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3087 124),Z6700,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z724,Z4419,Z724,Z724⟩,⟨(R u93 Z1590 93),Z5303,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),Z6118,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u124 Z3297 124),(R Z7139 u35 35),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,(R Z7639 u88 88),(R u1 Z39 1)⟩,⟨Z1111,Z4959,Z1111,Z1111⟩,⟨Z1937,Z5603,Z1937,Z1937⟩,⟨Z2778,Z6418,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z276 72),Z3866,(R Z7772 u35 35),(R u72 Z276 72)⟩,⟨Z1344,(R Z5088 u78 78),Z1344,Z1344⟩,⟨(R u108 Z2219 108),Z5749,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2889 u88 88),Z6564,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z536,(R Z4176 u78 78),Z536,Z536⟩,⟨(R u29 Z1483 29),(R Z5179 u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2385 45),Z5986,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6798,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z793 16),Z4536,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1654 u88 88),Z5441,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2577 49),Z6180,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3319,Z7247,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z87,Z3639,(R Z7673 u88 88),Z87⟩,⟨Z1154,Z4991,Z1154,Z1154⟩,⟨Z1972,Z5645,Z1972,Z1972⟩,⟨Z2815,(R Z6456 u88 88),Z2815,Z2815⟩⟩,⟨⟨Z340,Z3889,Z7806,Z340⟩,⟨Z1369,(R Z5110 u78 78),Z1369,Z1369⟩,⟨(R u108 Z2283 108),Z5807,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u124 Z2976 124),(R Z6598 u35 35),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z563,(R (R Z4224 u39 39) u103 103),Z563,Z563⟩,⟨(R u93 Z1499 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u108 Z2473 108),Z6022,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3211,(R Z6855 u35 35),Z3211,Z3211⟩⟩,⟨⟨(R u84 Z921 84),Z4616,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1736,Z5477,Z1736,Z1736⟩,⟨Z2628,Z6222,Z2628,Z2628⟩,⟨Z3382,(R Z7337 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R Z7703 u35 35),(R u65 Z129 65)⟩,⟨(R Z1197 u88 88),Z5014,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u72 Z2075 72),Z5688,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2843,(R Z6491 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4090 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,(R Z5139 u78 78),Z1411,Z1411⟩,⟨(R u109 Z2315 109),(R (R Z5830 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3029 124),Z6668,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z599,(R (R Z4339 u39 39) u103 103),Z599,Z599⟩,⟨(R u93 Z1533 93),(R (R Z5277 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),Z6070,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3267,Z6987,Z3267,Z3267⟩⟩,⟨⟨(R u84 Z969 84),Z4719,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1834,Z5516,Z1834,Z1834⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6264,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,⟨Z3488,Z7390,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R Z7577 u88 88),(R u65 Z24 65)⟩,⟨Z1042,Z4924,Z1042,Z1042⟩,⟨Z1867,(R (R Z5564 u39 39) u103 103),Z1867,Z1867⟩,⟨Z2763,Z6382,Z2763,Z2763⟩⟩,⟨⟨(R u84 Z187 84),Z3813,Z7743,(R u84 Z187 84)⟩,⟨Z1304,Z5053,Z1304,Z1304⟩,⟨(R u108 Z2176 108),(R (R Z5730 u39 39) u103 103),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2866,(R Z6536 u35 35),Z2866,Z2866⟩⟩,⟨⟨(R Z507 u78 78),(R Z4144 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u84 Z1450 84),(R Z5164 u78 78),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2337 45),Z5954,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3091 124),Z6753,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4474,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1594 93),Z5309,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2550 113),(R Z6136 u35 35),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u124 Z3301 124),Z7165,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,(R Z7648 u88 88),(R u1 Z44 1)⟩,⟨Z1119,Z4968,Z1119,Z1119⟩,⟨Z1948,Z5608,Z1948,Z1948⟩,⟨Z2782,Z6430,Z2782,Z2782⟩⟩,⟨⟨(R u72 Z289 72),Z3875,(R Z7782 u35 35),(R u72 Z289 72)⟩,⟨Z1353,(R Z5093 u78 78),Z1353,Z1353⟩,⟨(R u108 Z2225 108),(R (R Z5761 u39 39) u103 103),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u49 Z2895 49),(R Z6572 u35 35),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z544,Z4194,Z544,Z544⟩,⟨(R u93 Z1487 93),(R Z5185 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),(R Z5994 u35 35),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3158,Z6829,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4552,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5455,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),(R Z6188 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3333,(R Z7257 u35 35),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R Z7678 u88 88),(R u1 Z91 1)⟩,⟨Z1165,Z4998,Z1165,Z1165⟩,⟨Z1976,Z5653,Z1976,Z1976⟩,⟨Z2822,(R Z6464 u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z383 72),(R Z4052 u78 78),Z7814,(R u72 Z383 72)⟩,⟨Z1380,(R Z5116 u78 78),Z1380,Z1380⟩,⟨(R u124 (R u108 Z2288 108) 124),Z5813,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u124 Z2985 124),Z6610,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z567,Z4240,Z567,Z567⟩,⟨(R u29 Z1503 29),Z5242,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2493 49),Z6030,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3234,Z6870,Z3234,Z3234⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4631 u39 39) u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1760,(R (R Z5483 u39 39) u103 103),Z1760,Z1760⟩,⟨(R (R Z2652 u20 20) u60 60),Z6232,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3422,Z7354,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3756,Z7708,(R (R Z164 u8 8) u20 20)⟩,⟨Z1205,Z5022,Z1205,Z1205⟩,⟨(R u109 Z2115 109),Z5701,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2847,(R Z6498 u35 35),Z2847,Z2847⟩⟩,⟨⟨Z455,Z4102,Z455,Z455⟩,⟨Z1416,(R Z5143 u78 78),Z1416,Z1416⟩,⟨(R u109 Z2319 109),(R (R Z5837 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3033 124),Z6678,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u108 Z606 108),Z4364,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1554 29),(R (R Z5285 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2516 113),Z6084,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3274,Z7011,Z3274,Z3274⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4906 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 Z1846 108),Z5522,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2708 113),Z6276,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3495,(R Z7504 u88 88),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R Z7531 u35 35),(R u1 Z5 1)⟩,⟨(R u84 Z1025 84),(R Z4911 u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1851,Z5532,Z1851,Z1851⟩,⟨Z2731,Z6292,Z2731,Z2731⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3767,Z7727,(R u84 (R u72 Z173 72) 84)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z5030 u39 39) u103 103),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2156,Z5716,Z2156,Z2156⟩,⟨Z2852,Z6513,Z2852,Z2852⟩⟩,⟨⟨Z475,Z4116,Z475,Z475⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R (R Z5149 u39 39) u78 78) u103 103),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2325 109),Z5853,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3079 124),Z6684,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4388,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1566 29),(R (R Z5291 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,Z6094,Z2522,Z2522⟩,⟨(R Z3286 u60 60),Z7087,(R Z3286 u60 60),(R Z3286 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,Z7625,(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),Z4932,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),Z5580,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2771,Z6400,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z233 65),Z3829,Z7757,(R u65 Z233 65)⟩,⟨Z1321,(R Z5062 u78 78),Z1321,Z1321⟩,⟨Z2189,Z5739,Z2189,Z2189⟩,⟨Z2872,Z6550,Z2872,Z2872⟩⟩,⟨⟨Z512,(R (R (R Z4158 u39 39) u78 78) u103 103),Z512,Z512⟩,⟨(R u124 Z1455 124),(R (R (R Z5170 u39 39) u78 78) u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2358 109),Z5966,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3096 124),Z6759,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4512,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u16 Z1623 16),Z5430,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2555 113),Z6150,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3306,Z7183,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R (R Z7656 u35 35) u88 88),(R u65 Z65 65)⟩,⟨(R Z1142 u88 88),Z4980,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1960,(R (R Z5626 u39 39) u103 103),Z1960,Z1960⟩,⟨Z2787,Z6442,Z2787,Z2787⟩⟩,⟨⟨(R Z321 u8 8),Z3880,(R Z7787 u35 35),(R Z321 u8 8)⟩,⟨Z1358,(R Z5098 u78 78),Z1358,Z1358⟩,⟨(R u108 Z2272 108),Z5781,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2942,(R Z6584 u35 35),Z2942,Z2942⟩⟩,⟨⟨Z555,Z4203,Z555,Z555⟩,⟨(R u93 Z1492 93),Z5211,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2424 109),Z6008,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3183,Z6846,Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4572,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5460,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),Z6202,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3352,Z7267,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,Z7689,(R u65 Z116 65)⟩,⟨Z1172,Z5006,Z1172,Z1172⟩,⟨Z2047,Z5659,Z2047,Z2047⟩,⟨(R Z2836 u103 103),(R Z6478 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4068,Z7839,(R (R u72 Z402 72) u88 88)⟩,⟨Z1394,(R Z5128 u78 78),Z1394,Z1394⟩,⟨(R u45 Z2300 45),(R (R Z5821 u39 39) u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2997,Z6628,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z576 16),Z4314,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1508 29),Z5259,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2505 49),Z6050,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3258,Z6878,Z3258,Z3258⟩⟩,⟨⟨Z936,(R (R Z4647 u39 39) u103 103),Z936,Z936⟩,⟨(R Z1813 u103 103),Z5499,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z6248 u88 88),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,⟨Z3456,(R Z7368 u35 35),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3528,Z7542,(R u1 Z11 1)⟩,⟨(R u84 Z1035 84),(R Z4915 u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u108 Z1855 108),Z5541,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2748,Z6358,Z2748,Z2748⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3794,(R Z7735 u35 35),(R u84 (R u72 Z179 72) 84)⟩,⟨(R u29 Z1266 29),(R (R Z5035 u39 39) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2161,Z5720,Z2161,Z2161⟩,⟨Z2857,Z6518,Z2857,Z2857⟩⟩,⟨⟨Z484,(R Z4124 u78 78),Z484,Z484⟩,⟨(R u124 Z1443 124),(R Z5156 u78 78),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2330 45),Z5862,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6694,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4407,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),Z5298,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),Z6106,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3294,(R Z7117 u88 88),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R Z7635 u88 88),(R u1 Z36 1)⟩,⟨Z1095,Z4955,Z1095,Z1095⟩,⟨Z1931,(R (R Z5600 u39 39) u103 103),Z1931,Z1931⟩,⟨Z2775,Z6412,Z2775,Z2775⟩⟩,⟨⟨Z266,Z3854,Z7768,Z266⟩,⟨Z1330,(R Z5069 u78 78),Z1330,Z1330⟩,⟨(R (R Z2213 u35 35) u44 44),Z5745,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z2880,Z6558,Z2880,Z2880⟩⟩,⟨⟨Z524,(R Z4167 u78 78),Z524,Z524⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z5176 u78 78),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R Z2381 u78 78),Z5980,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6771,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4523 u39 39) u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1628,Z5436,Z1628,Z1628⟩,⟨Z2574,Z6168,Z2574,Z2574⟩,⟨Z3310,(R Z7230 u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R Z7662 u88 88),(R u65 Z69 65)⟩,⟨Z1146,Z4987,Z1146,Z1146⟩,⟨Z1966,(R (R Z5631 u39 39) u103 103),Z1966,Z1966⟩,⟨Z2796,(R Z6451 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u72 Z331 72),Z3884,(R Z7794 u35 35),(R u72 Z331 72)⟩,⟨Z1363,(R (R (R Z5107 u39 39) u78 78) u103 103),Z1363,Z1363⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z5792 u39 39) u103 103),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R Z2968 u60 60),(R Z6592 u35 35),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z560,Z4212,Z560,Z560⟩,⟨(R u93 Z1496 93),Z5218,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u108 Z2466 108),Z6016,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3207,(R Z6852 u35 35),Z3207,Z3207⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4592 u39 39) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1723,(R (R Z5473 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2616 113),Z6216,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3359,Z7289,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R Z7697 u35 35),(R u65 Z126 65)⟩,⟨Z1193,Z5011,Z1193,Z1193⟩,⟨(R u72 Z2071 72),(R (R Z5682 u39 39) u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2840,(R Z6486 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z406,Z4080,Z7848,Z406⟩,⟨Z1408,(R Z5136 u78 78),Z1408,Z1408⟩,⟨(R u45 Z2312 45),(R (R Z5826 u39 39) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3023 u60 60),Z6660,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z593,Z4334,Z593,Z593⟩,⟨(R u93 Z1528 93),Z5266,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),Z6062,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3263,(R Z6971 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R Z960 u20 20),Z4704,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1818,Z5510,Z1818,Z1818⟩,⟨(R u124 Z2671 124),(R Z6258 u35 35),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3470,Z7373,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,Z7552,(R u65 Z21 65)⟩,⟨(R u84 Z1039 84),(R Z4920 u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u108 Z1859 108),(R (R Z5560 u39 39) u103 103),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2755,(R Z6368 u35 35),Z2755,Z2755⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z3800,(R Z7739 u35 35),(R u84 (R u72 Z184 72) 84)⟩,⟨(R u93 Z1287 93),Z5042,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2173 108),(R (R Z5726 u39 39) u103 103),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2862,Z6530,Z2862,Z2862⟩⟩,⟨⟨Z499,(R Z4136 u78 78),Z499,Z499⟩,⟨(R u84 Z1447 84),(R Z5160 u78 78),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2334 45),Z5871,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6708,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4422,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1591 93),Z5305,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),(R Z6122 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3298,(R Z7140 u35 35),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R (R Z7643 u35 35) u88 88),(R u1 Z41 1)⟩,⟨Z1114,Z4961,Z1114,Z1114⟩,⟨Z1940,Z5604,Z1940,Z1940⟩,⟨Z2779,Z6420,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z277 72),Z3868,(R Z7773 u35 35),(R u72 Z277 72)⟩,⟨Z1347,(R Z5089 u78 78),Z1347,Z1347⟩,⟨(R u108 Z2220 108),Z5752,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z2890 u88 88),Z6566,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z537,(R Z4183 u78 78),Z537,Z537⟩,⟨(R u93 Z1484 93),(R Z5181 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),Z5988,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6820 u35 35) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z796 16),Z4540,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1655 u80 80),Z5442,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2579 49),Z6182,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3320,(R Z7248 u35 35),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3641,(R Z7674 u88 88),Z88⟩,⟨Z1155,Z4993,Z1155,Z1155⟩,⟨Z1973,Z5646,Z1973,Z1973⟩,⟨Z2817,(R (R Z6458 u35 35) u88 88),Z2817,Z2817⟩⟩,⟨⟨Z343,Z3892,Z7808,Z343⟩,⟨Z1370,(R Z5111 u78 78),Z1370,Z1370⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5809,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z2979,(R Z6600 u35 35),Z2979,Z2979⟩⟩,⟨⟨Z564,Z4228,Z564,Z564⟩,⟨Z1500,Z5230,Z1500,Z1500⟩,⟨(R u108 Z2478 108),Z6024,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3216,Z6859,Z3216,Z3216⟩⟩,⟨⟨(R u84 Z922 84),Z4619,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1737,Z5479,Z1737,Z1737⟩,⟨(R Z2649 u60 60),Z6224,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3385,(R Z7339 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R Z7704 u35 35),(R u65 Z130 65)⟩,⟨(R Z1198 u88 88),Z5016,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u72 Z2076 72),Z5693,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2844,(R Z6492 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4091 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,(R (R (R Z5140 u39 39) u78 78) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2316 109),(R (R Z5831 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3030 124),Z6672,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4340 u39 39) u103 103),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1535 93),Z5281,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2513 113),Z6078,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3268,Z6996,Z3268,Z3268⟩⟩,⟨⟨(R u84 Z970 84),Z4731,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1837,Z5517,Z1837,Z1837⟩,⟨Z2681,Z6270,Z2681,Z2681⟩,⟨Z3489,Z7391,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,Z7587,(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z4926,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,(R (R Z5565 u39 39) u103 103),Z1871,Z1871⟩,⟨Z2764,Z6384,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z195 1),Z3818,Z7744,(R u1 Z195 1)⟩,⟨Z1307,Z5056,Z1307,Z1307⟩,⟨(R u108 Z2177 108),(R (R Z5731 u39 39) u103 103),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2867,Z6538,Z2867,Z2867⟩⟩,⟨⟨(R Z508 u78 78),(R Z4146 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1451,(R (R (R Z5165 u39 39) u78 78) u103 103),Z1451,Z1451⟩,⟨(R u45 Z2338 45),Z5958,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6754,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4479,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1595 93),Z5312,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2551 113),Z6138,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u124 Z3302 124),Z7166,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R Z7651 u88 88),(R u1 Z45 1)⟩,⟨Z1120,Z4970,Z1120,Z1120⟩,⟨Z1950,(R (R Z5609 u39 39) u103 103),Z1950,Z1950⟩,⟨Z2783,Z6432,Z2783,Z2783⟩⟩,⟨⟨(R Z298 u78 78),Z3876,(R Z7783 u35 35),(R Z298 u78 78)⟩,⟨Z1354,(R (R (R Z5094 u39 39) u78 78) u103 103),Z1354,Z1354⟩,⟨Z2235,(R (R Z5763 u39 39) u103 103),Z2235,Z2235⟩,⟨(R u113 Z2921 113),(R Z6578 u35 35),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z545,Z4195,Z545,Z545⟩,⟨(R u93 Z1488 93),(R Z5186 u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),(R Z5996 u35 35),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3169,(R Z6830 u35 35),Z3169,Z3169⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4556,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5456 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),Z6192,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3335,(R Z7259 u35 35),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3677,(R Z7680 u88 88),(R u1 Z99 1)⟩,⟨Z1167,Z5002,Z1167,Z1167⟩,⟨Z2030,Z5654,Z2030,Z2030⟩,⟨Z2828,(R Z6470 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z386 72),Z4055,Z7833,(R u72 Z386 72)⟩,⟨Z1383,(R Z5118 u78 78),Z1383,Z1383⟩,⟨(R u108 Z2290 108),Z5816,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u124 Z2986 124),Z6612,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z568,Z4247,Z568,Z568⟩,⟨(R u29 Z1504 29),Z5243,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2495 49),Z6034,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3235,Z6872,Z3235,Z3235⟩⟩,⟨⟨Z926,(R (R Z4632 u39 39) u103 103),Z926,Z926⟩,⟨Z1761,(R (R Z5484 u39 39) u103 103),Z1761,Z1761⟩,⟨(R (R Z2653 u20 20) u60 60),Z6238,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3451,Z7356,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3758,Z7718,(R Z165 u20 20)⟩,⟨Z1210,Z5023,Z1210,Z1210⟩,⟨(R u109 Z2121 109),(R (R Z5709 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2848,(R Z6500 u35 35),Z2848,Z2848⟩⟩,⟨⟨Z459,Z4104,Z459,Z459⟩,⟨Z1419,(R Z5144 u78 78),Z1419,Z1419⟩,⟨(R u109 Z2320 109),Z5843,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3034 124),Z6680,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u108 Z607 108),Z4367,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1555 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),Z6086,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3278,Z7022,Z3278,Z3278⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4907 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1847,(R (R Z5524 u39 39) u103 103),Z1847,Z1847⟩,⟨(R u113 Z2713 113),Z6278,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3496,Z7514,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R Z7534 u35 35),(R u1 Z6 1)⟩,⟨(R u84 Z1029 84),(R Z4912 u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u108 Z1852 108),Z5533,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2734,Z6350,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z174 72),Z3773,Z7729,(R u72 Z174 72)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z5031 u39 39) u103 103),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z2157 u44 44),(R (R Z5717 u39 39) u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2853,Z6514,Z2853,Z2853⟩⟩,⟨⟨Z478,Z4119,Z478,Z478⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5150 u78 78),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2326 109),Z5855,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6685,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4392 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1568 29),Z5293,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2523 49),Z6098,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u124 Z3291 124),Z7106,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,Z7626,(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),Z4933,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,(R (R Z5590 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2772,(R Z6402 u88 88),Z2772,Z2772⟩⟩,⟨⟨Z244,Z3830,Z7761,Z244⟩,⟨Z1322,(R Z5064 u78 78),Z1322,Z1322⟩,⟨(R (R Z2210 u35 35) u44 44),Z5741,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z2874,Z6552,Z2874,Z2874⟩⟩,⟨⟨Z518,(R (R (R Z4159 u39 39) u78 78) u103 103),Z518,Z518⟩,⟨(R u84 Z1456 84),(R (R (R Z5171 u39 39) u78 78) u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2360 109),Z5968,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6768,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R u16 Z781 16),Z4516,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1624,Z5432,Z1624,Z1624⟩,⟨(R u113 Z2556 113),Z6154,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u124 Z3307 124),Z7207,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R (R Z7658 u35 35) u88 88),(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),Z4982,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1961,(R (R Z5627 u39 39) u103 103),Z1961,Z1961⟩,⟨Z2791,Z6444,Z2791,Z2791⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3881,(R Z7789 u35 35),(R (R Z323 u8 8) u39 39)⟩,⟨Z1359,(R Z5100 u78 78),Z1359,Z1359⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z5789 u39 39) u103 103),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z2946,(R Z6586 u35 35),Z2946,Z2946⟩⟩,⟨⟨Z556,Z4204,Z556,Z556⟩,⟨(R u93 Z1493 93),Z5213,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,Z6010,Z2435,Z2435⟩,⟨Z3195,(R Z6848 u35 35),Z3195,Z3195⟩⟩,⟨⟨Z883,Z4576,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5463,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),Z6210,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3353,Z7279,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,Z7691,(R u65 Z117 65)⟩,⟨Z1173,Z5007,Z1173,Z1173⟩,⟨(R (R Z2053 u8 8) u39 39),Z5661,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2837 u103 103),(R Z6480 u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4071,Z7844,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1402,(R Z5129 u78 78),Z1402,Z1402⟩,⟨(R u45 Z2303 45),(R (R Z5822 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2999,Z6654,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z577 16),Z4315,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1509 29),(R (R Z5260 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),(R Z6054 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3259,Z6880,Z3259,Z3259⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4648 u39 39) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1814 u103 103),Z5501,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 Z2665 124),Z6252,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3458,(R Z7369 u35 35),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,Z7543,(R u1 Z18 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4916 u78 78),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1856,Z5553,Z1856,Z1856⟩,⟨Z2749,Z6360,Z2749,Z2749⟩⟩,⟨⟨(R u72 Z180 72),Z3795,(R Z7736 u35 35),(R u72 Z180 72)⟩,⟨(R u29 Z1267 29),Z5037,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u108 Z2164 108),Z5723,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2858,Z6520,Z2858,Z2858⟩⟩,⟨⟨Z485,(R Z4130 u78 78),Z485,Z485⟩,⟨(R u84 Z1444 84),(R (R (R Z5157 u39 39) u78 78) u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2331 45),Z5864,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3085 124),Z6696,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4417,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1582 93),Z5299,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2528 49),Z6108,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u124 Z3295 124),(R Z7128 u35 35),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3581,(R Z7637 u88 88),(R u1 Z37 1)⟩,⟨Z1107,Z4957,Z1107,Z1107⟩,⟨Z1934,Z5601,Z1934,Z1934⟩,⟨Z2776,(R Z6414 u35 35),Z2776,Z2776⟩⟩,⟨⟨Z267,Z3855,(R Z7770 u35 35),Z267⟩,⟨Z1333,(R Z5071 u78 78),Z1333,Z1333⟩,⟨(R Z2215 u35 35),Z5746,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2883,Z6560,Z2883,Z2883⟩⟩,⟨⟨Z531,(R Z4170 u78 78),Z531,Z531⟩,⟨(R u29 Z1474 29),(R Z5177 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,(R Z5982 u88 88),Z2382,Z2382⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6773,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4524 u39 39) u103 103),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1645,Z5438,Z1645,Z1645⟩,⟨Z2575,Z6170,Z2575,Z2575⟩,⟨Z3314,(R Z7233 u88 88),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R Z7663 u88 88),(R u65 Z70 65)⟩,⟨(R Z1147 u88 88),Z4989,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1969,Z5637,Z1969,Z1969⟩,⟨(R Z2811 u39 39),(R Z6452 u88 88),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u72 Z332 72),Z3885,Z7803,(R u72 Z332 72)⟩,⟨Z1364,(R Z5108 u78 78),Z1364,Z1364⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z5794 u39 39) u103 103),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z2973 124),(R Z6594 u35 35),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z561,Z4220,Z561,Z561⟩,⟨(R u93 Z1497 93),Z5220,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u108 Z2467 108),Z6018,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3208,(R Z6853 u35 35),Z3208,Z3208⟩⟩,⟨⟨(R Z907 u20 20),Z4604,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1733,Z5474,Z1733,Z1733⟩,⟨(R u113 Z2617 113),Z6218,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3373,Z7290,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R Z7699 u35 35),(R u65 Z127 65)⟩,⟨(R Z1195 u88 88),Z5012,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u72 Z2072 72),(R (R Z5683 u39 39) u103 103),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2841,(R Z6488 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z408 1),Z4084,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,(R Z5137 u78 78),Z1409,Z1409⟩,⟨(R u109 Z2313 109),(R (R Z5827 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3026 124),Z6662,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z594,Z4336,Z594,Z594⟩,⟨(R u93 Z1530 93),Z5267,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2510 113),(R Z6066 u35 35),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3264,(R (R Z6973 u35 35) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u84 Z967 84),Z4715,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1830,(R (R Z5513 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u124 (R u84 Z2672 84) 124),(R Z6260 u35 35),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩,⟨Z3471,Z7383,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,Z7559,(R u65 Z22 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4922,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u108 Z1862 108),(R (R Z5561 u39 39) u103 103),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2757,Z6378,Z2757,Z2757⟩⟩,⟨⟨(R u72 Z185 72),Z3801,(R Z7740 u35 35),(R u72 Z185 72)⟩,⟨(R u93 Z1292 93),Z5050,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2174 108),(R (R Z5727 u39 39) u103 103),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2864,Z6532,Z2864,Z2864⟩⟩,⟨⟨Z500,(R Z4138 u78 78),Z500,Z500⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5161 u78 78),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2335 45),(R Z5907 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3089 124),Z6712,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z750,(R (R Z4439 u39 39) u103 103),Z750,Z750⟩,⟨(R u93 Z1592 93),Z5306,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2532 49),Z6130,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3299,(R Z7143 u35 35),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R Z7646 u88 88),(R u1 Z42 1)⟩,⟨Z1116,Z4962,Z1116,Z1116⟩,⟨Z1943,Z5606,Z1943,Z1943⟩,⟨Z2780,Z6426,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z285 72),Z3873,(R Z7774 u35 35),(R u72 Z285 72)⟩,⟨Z1348,(R Z5090 u78 78),Z1348,Z1348⟩,⟨(R u108 Z2223 108),(R (R Z5753 u39 39) u103 103),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2891 u88 88),Z6568,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z539,(R Z4184 u78 78),Z539,Z539⟩,⟨(R u93 Z1485 93),(R Z5182 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),Z5990,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6824 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4548,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5443,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),Z6184,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3325,Z7249,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3652,(R Z7676 u88 88),(R u1 Z89 1)⟩,⟨Z1158,(R (R Z4994 u39 39) u103 103),Z1158,Z1158⟩,⟨Z1974,Z5649,Z1974,Z1974⟩,⟨Z2818,(R (R Z6460 u35 35) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R Z352 u103 103),(R Z4050 u78 78),Z7810,(R Z352 u103 103)⟩,⟨Z1374,(R Z5113 u78 78),Z1374,Z1374⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5810,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z2983 124),Z6606,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z565,Z4236,Z565,Z565⟩,⟨(R u29 Z1501 29),Z5237,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2485 u80 80),Z6026,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3232,Z6861,Z3232,Z3232⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4623 u39 39) u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1756,(R (R Z5481 u39 39) u103 103),Z1756,Z1756⟩,⟨(R (R Z2650 u20 20) u60 60),Z6226,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3413,Z7345,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z141,Z3737,Z7706,Z141⟩,⟨(R Z1199 u88 88),Z5020,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2077 u103 103),Z5698,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2845,Z6494,Z2845,Z2845⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4092 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,(R Z5141 u78 78),Z1413,Z1413⟩,⟨(R u109 Z2317 109),(R (R Z5833 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3031 124),Z6674,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u108 Z601 108),Z4352,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1552 u78 78),Z5283,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2514 113),Z6080,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3272,(R Z7004 u35 35),Z3272,Z3272⟩⟩,⟨⟨(R u84 Z971 84),Z4732,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1840 u35 35) u44 44),Z5520,(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨(R u49 Z2682 49),Z6272,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3491,Z7493,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R Z7600 u35 35),(R u65 Z26 65)⟩,⟨(R u29 Z1057 29),Z4928,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u45 Z1879 45),Z5567,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2768,Z6386,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),Z3823,Z7746,(R u65 Z221 65)⟩,⟨Z1309,(R Z5058 u78 78),Z1309,Z1309⟩,⟨(R u108 Z2178 108),Z5733,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2868,Z6540,Z2868,Z2868⟩⟩,⟨⟨Z509,(R Z4148 u78 78),Z509,Z509⟩,⟨(R u124 Z1452 124),(R (R (R Z5166 u39 39) u78 78) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2339 45),Z5960,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3093 124),(R Z6755 u35 35),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4500,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1604,Z5422,Z1604,Z1604⟩,⟨(R u113 Z2552 113),Z6140,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u124 Z3303 124),Z7169,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,(R (R Z7652 u35 35) u88 88),(R u65 Z62 65)⟩,⟨Z1128,(R (R Z4971 u39 39) u103 103),Z1128,Z1128⟩,⟨Z1951,Z5618,Z1951,Z1951⟩,⟨Z2784,Z6434,Z2784,Z2784⟩⟩,⟨⟨Z300,Z3877,(R Z7784 u35 35),Z300⟩,⟨Z1355,(R Z5095 u78 78),Z1355,Z1355⟩,⟨Z2241,(R (R Z5764 u39 39) u103 103),Z2241,Z2241⟩,⟨(R u113 Z2927 113),(R Z6579 u35 35),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z548,Z4196,Z548,Z548⟩,⟨(R u93 Z1489 93),(R Z5188 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),Z5998,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3179,Z6831,Z3179,Z3179⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4558 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5457,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),Z6194,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3337,(R Z7260 u35 35),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3679,(R Z7681 u88 88),(R u1 Z100 1)⟩,⟨Z1169,Z5003,Z1169,Z1169⟩,⟨Z2041,(R (R Z5655 u39 39) u103 103),Z2041,Z2041⟩,⟨Z2831,(R Z6472 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z392 72),Z4056,Z7834,(R u72 Z392 72)⟩,⟨Z1386,(R (R (R Z5119 u39 39) u78 78) u103 103),Z1386,Z1386⟩,⟨(R u45 Z2297 45),(R (R Z5817 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z2987 124),Z6614,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4248,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1505 29),Z5245,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2497 49),Z6038,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3237,Z6874,Z3237,Z3237⟩⟩,⟨⟨Z927,(R (R Z4635 u39 39) u103 103),Z927,Z927⟩,⟨Z1762,(R (R Z5486 u39 39) u103 103),Z1762,Z1762⟩,⟨(R (R Z2654 u20 20) u60 60),Z6242,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3452,(R Z7362 u35 35),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3759,Z7723,(R (R Z166 u8 8) u20 20)⟩,⟨Z1216,Z5027,Z1216,Z1216⟩,⟨(R u109 Z2122 109),Z5711,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2849,Z6504,Z2849,Z2849⟩⟩,⟨⟨Z465,Z4107,Z465,Z465⟩,⟨Z1425,(R Z5146 u78 78),Z1425,Z1425⟩,⟨(R u109 Z2321 109),Z5845,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3035 124),Z6681,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u108 Z611 108),Z4378,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1557 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2518 113),Z6088,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3279,Z7029,Z3279,Z3279⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4908 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1848,Z5527,Z1848,Z1848⟩,⟨(R u113 Z2714 113),Z6280,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3498,Z7517,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29931 ok29931)
