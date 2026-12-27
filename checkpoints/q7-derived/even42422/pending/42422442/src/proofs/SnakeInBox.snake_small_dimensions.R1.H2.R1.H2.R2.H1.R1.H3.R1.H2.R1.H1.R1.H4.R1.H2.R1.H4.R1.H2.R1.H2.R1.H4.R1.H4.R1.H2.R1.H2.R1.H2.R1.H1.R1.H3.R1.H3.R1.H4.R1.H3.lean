import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s13139 : Store4 := (node (node (node (node (node (lf 155653) (lf 9076653869361651925142) (lf 16443662515) (lf 13422559304)) (node (lf 11476770955) (lf 12027664485213765386246) (lf 3162407) (lf 11476770955)) (node (lf 10537304204) (lf 119311307415701) (lf 3309943) (lf 10537304204)) (node (lf 1433647) (lf 7449927751) (lf 11543085086) (lf 1433647))) (node (node (lf 1409359877) (lf 417835) (lf 16577773750) (lf 7969876220142187741192)) (node (lf 95667109314694) (lf 48933703852101) (lf 3309881) (lf 95667109314694)) (node (lf 1466531) (lf 761883) (lf 107212852936732) (lf 1466531)) (node (lf 12953444525) (lf 13282160193960349040712) (lf 14227767326) (lf 12953444525))) (node (node (lf 2617319431) (lf 16980091061) (lf 2105473) (lf 9445561718239270469668)) (node (lf 10537312403) (lf 119310502109321) (lf 3424597) (lf 10537312403)) (node (lf 8486322024707295297670) (lf 843843) (lf 13423370312) (lf 8486322024707295297670)) (node (lf 1482805) (lf 62129722712141) (lf 11275075624) (lf 1482805))) (node (node (lf 13355901063) (lf 12953575609) (lf 3211529) (lf 891820483728162884)) (node (lf 14563860617) (lf 16040648847) (lf 3309923) (lf 14563860617)) (node (lf 3154485291) (lf 7047258181) (lf 138551552360572) (lf 3154485291)) (node (lf 30239992635415) (lf 13503584177088541573222) (lf 11677728814) (lf 30239992635415)))) (node (node (node (lf 77978150488493595035746308) (lf 1405154423445291048) (lf 1135041812513980628) (lf 14227865684)) (node (lf 3020136461) (lf 1035937878814244998) (lf 3326247) (lf 3020136461)) (node (lf 2080563215) (lf 134154714382484) (lf 3219847) (lf 2080563215)) (node (lf 11142328850567594852390) (lf 6912794663) (lf 1080962874132037662) (lf 11142328850567594852390))) (node (node (lf 4630683653) (lf 1466539) (lf 70926889558125) (lf 1044909887320621064)) (node (lf 106505) (lf 48933166948361) (lf 3350935) (lf 106505)) (node (lf 8412526040113556504708) (lf 8389402717) (lf 107214463729694) (lf 8412526040113556504708)) (node (lf 12953428137) (lf 13282160193960348811304) (lf 8456503326) (lf 12953428137))) (node (node (lf 4764852231) (lf 8523358271) (lf 70927023611969) (lf 1044925280483409956)) (node (lf 1237015) (lf 972888033719779464) (lf 3293529) (lf 1237015)) (node (lf 57727112241161) (lf 1876163) (lf 1135019269370642508) (lf 57727112241161)) (node (lf 93091568025198314593337364) (lf 68726792233005) (lf 810742497369554988) (lf 93091568025198314593337364))) (node (node (lf 2751537159) (lf 1153027620231151800) (lf 3260687) (lf 1044942872669454404)) (node (lf 14564139157) (lf 6510223433) (lf 3309929) (lf 14564139157)) (node (lf 8633859947400709554314) (lf 15906709733) (lf 756690505747988508) (lf 8633859947400709554314)) (node (lf 93696104730988573316399126) (lf 1974385) (lf 819754094670823476) (lf 93696104730988573316399126)))) (node (node (node (lf 1138823) (lf 12953526455) (lf 1135041811574325428) (lf 1135039055815114848)) (node (lf 112711552966797) (lf 57729259987013) (lf 3457325) (lf 112711552966797)) (node (lf 532511) (lf 65426915254295) (lf 3441021) (lf 532511)) (node (lf 11745452199) (lf 15638257831) (lf 12214255646) (lf 11745452199))) (node (node (lf 10000375941) (lf 4094009373) (lf 140754468897004) (lf 738668409583337486)) (node (lf 1543675923) (lf 57730333745161) (lf 3260741) (lf 1543675923)) (node (lf 88859811120682653817520134) (lf 8389369885) (lf 1335326) (lf 88859811120682653817520134)) (node (lf 131953073684648) (lf 1049465172316979368) (lf 783718700582027304) (lf 131953073684648))) (node (node (lf 9597689991) (lf 4228243487) (lf 141304157569216) (lf 1107975676206120996)) (node (lf 10256777044238822162438) (lf 1679437) (lf 3318163) (lf 10256777044238822162438)) (node (lf 15637749927) (lf 1892515) (lf 1597536) (lf 15637749927)) (node (lf 134702591025301) (lf 139104396091597) (lf 1080958476085887020) (lf 134702591025301))) (node (node (lf 13490004103) (lf 1630403) (lf 3162391) (lf 8560262136579375169606)) (node (lf 118759605043336) (lf 1744981) (lf 3244399) (lf 118759605043336)) (node (lf 11068532865973856059404) (lf 15906676933) (lf 810733701276532764) (lf 11068532865973856059404)) (node (lf 135802102669479) (lf 13577380161132323209296) (lf 138550545711156) (lf 135802102669479)))) (node (node (node (lf 1597579) (lf 516157) (lf 16577872102) (lf 90168208523300)) (node (lf 918828892453707908) (lf 44535120453641) (lf 3424565) (lf 918828892453707908)) (node (lf 319523) (lf 1549287205854937160) (lf 3383707) (lf 319523)) (node (lf 16040452263) (lf 16577781959) (lf 954875276826345502) (lf 16040452263))) (node (node (lf 13221666949) (lf 12953559197) (lf 70927023792239) (lf 6789149506826970382372)) (node (lf 1220629) (lf 128107668906183) (lf 3260743) (lf 1220629)) (node (lf 6715398561535624495238) (lf 876645) (lf 954870336271843392) (lf 6715398561535624495238)) (node (lf 3691421747) (lf 16040960235) (lf 900812290222784552) (lf 3691421747))) (node (node (lf 10134610055) (lf 12953575599) (lf 3187075) (lf 9445561719338782097446)) (node (lf 100065692762246) (lf 130305886822541) (lf 3514795) (lf 100065692762246)) (node (lf 15637881001) (lf 8929278100447367282850) (lf 1135039060579942512) (lf 15637881001)) (node (lf 1499191) (lf 8855504637150434525356) (lf 819750796135940142) (lf 1499191))) (node (node (lf 1138699) (lf 8412634141899923931268) (lf 3408159) (lf 1138699)) (node (lf 4093878293) (lf 64327135043605) (lf 3375473) (lf 4093878293)) (node (lf 11611185293) (lf 7449944167) (lf 10469769244) (lf 11611185293)) (node (lf 105015642742935) (lf 17248952553) (lf 100064014630966) (lf 105015642742935))))) (node (node (node (node (lf 548869) (lf 9076626847213796245654) (lf 16577880243) (lf 1080976068271931468)) (node (lf 93468018966667) (lf 12027736542807803314182) (lf 3211559) (lf 93468018966667)) (node (lf 12617752724) (lf 134704470204565) (lf 3342711) (lf 12617752724)) (node (lf 61026049810471) (lf 7449927719) (lf 95663954444318) (lf 61026049810471))) (node (node (lf 2483101701) (lf 94905178124558540946620442) (lf 1024123) (lf 891787498379329544)) (node (lf 1006739465) (lf 57729796874309) (lf 3359035) (lf 1006739465)) (node (lf 29140078370853) (lf 12765696388744587329562) (lf 878307490923020316) (lf 29140078370853)) (node (lf 12953444521) (lf 13282160193960349040680) (lf 704542) (lf 12953444521))) (node (node (lf 4764803079) (lf 12684992669) (lf 70927023841393) (lf 882795692287361060)) (node (lf 12147990677) (lf 128106595131529) (lf 3178841) (lf 12147990677)) (node (lf 1384489) (lf 106994141370981130044981282) (lf 954875284275494988) (lf 1384489)) (node (lf 31339638579237) (lf 68727060930637) (lf 1134999473396383784) (lf 31339638579237))) (node (node (lf 13356032135) (lf 12953559225) (lf 3293449) (lf 7969885260326791331908)) (node (lf 14564139159) (lf 15973531790) (lf 3178857) (lf 14564139159)) (node (lf 11745468587) (lf 7852630117) (lf 918820090991067164) (lf 11745468587)) (node (lf 34638307581975) (lf 13503521126143666995246) (lf 1135002771931267118) (lf 34638307581975)))) (node (node (node (lf 1106053) (lf 1405158271937331240) (lf 1135041812513980596) (lf 1135023662652194900)) (node (lf 5167751181) (lf 1646665) (lf 3375405) (lf 5167751181)) (node (lf 10551816850382935736334) (lf 48934106587159) (lf 3375485) (lf 10551816850382935736334)) (node (lf 11142328842320922066958) (lf 16040927463) (lf 12080021534) (lf 11142328842320922066958))) (node (node (lf 9463472261) (lf 104466222563498) (lf 114852675792889672658288700) (lf 738667310071709708)) (node (lf 663565) (lf 57729259970569) (lf 3178821) (lf 663565)) (node (lf 1368103) (lf 6241820749) (lf 107215269134366) (lf 1368103)) (node (lf 16174817453) (lf 13282160193960214593576) (lf 16107044894) (lf 16174817453))) (node (node (lf 2617434119) (lf 4228309039) (lf 70926889525345) (lf 1062939679261327396)) (node (lf 47832447049751) (lf 1044945627757707400) (lf 3342681) (lf 47832447049751)) (node (lf 57728185999369) (lf 1925351) (lf 131952334995552) (lf 57728185999369)) (node (lf 93091568025196665124454420) (lf 110016824881924623630630988) (lf 819749696624312364) (lf 93091568025196665124454420))) (node (node (lf 2751537157) (lf 565315) (lf 3457297) (lf 8560262135479863541828)) (node (lf 14564139145) (lf 7583965257) (lf 3342697) (lf 14564139145)) (node (lf 11068316684945203691532) (lf 16443580645) (lf 92369446043676) (lf 11068316684945203691532)) (node (lf 135802102669491) (lf 62129856946281) (lf 109963242962996) (lf 135802102669491)))) (node (node (node (lf 1335431) (lf 12953526453) (lf 69826975031351) (lf 16912449632)) (node (lf 774704907278172292) (lf 40136939708425) (lf 3359023) (lf 774704907278172292)) (node (lf 794655) (lf 65426780905495) (lf 3473789) (lf 794655)) (node (lf 11745452175) (lf 16577847527) (lf 918839882200645662) (lf 11745452175))) (node (node (lf 11074117765) (lf 8389107757) (lf 140754468896956) (lf 9076536752677232869390)) (node (lf 10134659219) (lf 119310502125765) (lf 3293509) (lf 10134659219)) (node (lf 88859811120685952352403462) (lf 8657838169) (lf 11275624488) (lf 88859811120685952352403462)) (node (lf 131954281660584) (lf 1080992019110232232) (lf 810740298346299432) (lf 131954281660584))) (node (node (lf 10134560903) (lf 8523341871) (lf 17248944320) (lf 1153011673150914596)) (node (lf 10256777044239291965446) (lf 59928551710789) (lf 3375457) (lf 10256777044239291965446)) (node (lf 101716168335497) (lf 1990891) (lf 138551552344160) (lf 101716168335497)) (node (lf 6936804533563976614036) (lf 139104396091565) (lf 11543511084) (lf 6936804533563976614036))) (node (node (lf 13490004101) (lf 97926681079912863791333380) (lf 3277079) (lf 1044953867785797712)) (node (lf 253979) (lf 64327403610181) (lf 3285391) (lf 253979)) (node (lf 11068532865973856010252) (lf 15906676901) (lf 819740900531290140) (lf 11068532865973856010252)) (node (lf 135802102669463) (lf 16175194349) (lf 918834385984782390) (lf 135802102669463)))) (node (node (node (lf 7158066364012550996100) (lf 499755) (lf 135805928259766) (lf 738665111048454152)) (node (lf 3154370575) (lf 57730333745223) (lf 3424567) (lf 3154370575)) (node (lf 1351843) (lf 1549291054346977352) (lf 3408255) (lf 1351843)) (node (lf 12819226767) (lf 16577781927) (lf 112156629106718) (lf 12819226767))) (node (node (lf 1105927) (lf 16980123837) (lf 14093889002893577470014) (lf 747687703466000420)) (node (lf 46732801187861) (lf 119310502125705) (lf 3293511) (lf 46732801187861)) (node (lf 8486322024707362447522) (lf 942181) (lf 107215269314624) (lf 8486322024707362447522)) (node (lf 12282388627) (lf 15906726059) (lf 109962437656616) (lf 12282388627))) (node (node (lf 11208351879) (lf 12819292335) (lf 3195139) (lf 891803991053746214)) (node (lf 10134659209) (lf 15839371460) (lf 3162467) (lf 10134659209)) (node (lf 15637749897) (lf 1876069) (lf 131954482593904) (lf 15637749897)) (node (lf 31339772698647) (lf 9298240007367613317292) (lf 900815588757667886) (lf 31339772698647))) (node (node (lf 2885804043) (lf 8412670170696942895236) (lf 3440927) (lf 2885804043)) (node (lf 6241361941) (lf 102762974726248130400632852) (lf 3408241) (lf 6241361941)) (node (lf 12684992653) (lf 7986815079) (lf 92365419511838) (lf 12684992653)) (node (lf 135802505322663) (lf 1990771) (lf 12214845494) (lf 135802505322663))))) (node (node (node (node (lf 548871) (lf 9076653869361651826838) (lf 2007157) (lf 13690994764)) (node (lf 1155085) (lf 98531217821732469624815622) (lf 3260711) (lf 1155085)) (node (lf 12617752716) (lf 118761551593620) (lf 3449251) (lf 12617752716)) (node (lf 61026049777679) (lf 7986798663) (lf 11677319198) (lf 61026049777679))) (node (node (lf 4630585349) (lf 1548467) (lf 1040507) (lf 7969885227341442498568)) (node (lf 122893) (lf 44535120437257) (lf 3391803) (lf 122893)) (node (lf 6641602578041397330052) (lf 6510321749) (lf 107213926793246) (lf 6641602578041397330052)) (node (lf 16174669993) (lf 108807456308923179341512744) (lf 786462) (lf 16174669993))) (node (node (lf 1543626759) (lf 16980091053) (lf 70927023841377) (lf 891802891542118436)) (node (lf 14295474325) (lf 128107668906121) (lf 3211609) (lf 14295474325)) (node (lf 31338833174537) (lf 1892581) (lf 1080976073842098252) (lf 31338833174537)) (node (lf 64325255864341) (lf 68727060930605) (lf 92367433236520) (lf 64325255864341))) (node (node (lf 7305658333200028598407) (lf 17248559293) (lf 3326217) (lf 8560181070686570725444)) (node (lf 12416360585) (lf 6510223437) (lf 3211625) (lf 12416360585)) (node (lf 11611234443) (lf 7315693637) (lf 85767678574620) (lf 11611234443)) (node (lf 65424633159703) (lf 16175194287) (lf 95665968119854) (lf 65424633159703)))) (node (node (node (lf 1138821) (lf 1405158271937314856) (lf 1135041812513849524) (lf 786518)) (node (lf 112710479093899) (lf 44535120453701) (lf 3391789) (lf 112710479093899)) (node (lf 253981) (lf 65426915254343) (lf 3391869) (lf 253981)) (node (lf 11142328850567594852366) (lf 16577798375) (lf 98964502642718) (lf 11142328850567594852366))) (node (node (lf 10000343173) (lf 4094074925) (lf 114852675792889672121417788) (lf 1152998479011381260)) (node (lf 1225023080049508360) (lf 57730333810761) (lf 3195205) (lf 1225023080049508360)) (node (lf 30239724216359) (lf 8389369941) (lf 116561319460894) (lf 30239724216359)) (node (lf 16174817449) (lf 1080992019110461640) (lf 16912449566) (lf 16174817449))) (node (node (lf 4764917767) (lf 4228309023) (lf 141304224686273) (lf 1071946878650286116)) (node (lf 10256632915856606773254) (lf 1044953874296258696) (lf 3391835) (lf 10256632915856606773254)) (node (lf 12416524455) (lf 1990887) (lf 131954482479200) (lf 12416524455)) (node (lf 134702322573461) (lf 110016382146554406048989228) (lf 918828888426643500) (lf 134702322573461))) (node (node (lf 9740205152082650513412) (lf 581699) (lf 3195157) (lf 972886377069412422)) (node (lf 101165137297544) (lf 7584096337) (lf 3244397) (lf 101165137297544)) (node (lf 11068532865973856059428) (lf 15638241477) (lf 774704904257503260) (lf 11068532865973856059428)) (node (lf 135802505339063) (lf 70926084202601) (lf 116560312827956) (lf 135802505339063)))) (node (node (node (lf 1597575) (lf 12953526441) (lf 13798732086116386390102) (lf 1032288)) (node (lf 918828891447050372) (lf 48933703852103) (lf 3457327) (lf 918828891447050372)) (node (lf 794653) (lf 53332287348821) (lf 3506557) (lf 794653)) (node (lf 12819226791) (lf 16040911047) (lf 12885426206) (lf 12819226791))) (node (node (lf 13221601413) (lf 12953559221) (lf 140754468831420) (lf 738671708118220820)) (node (lf 12013707411) (lf 128106595147973) (lf 3162439) (lf 12013707411)) (node (lf 100617059360903) (lf 12987084341976316444752) (lf 878307492130979886) (lf 100617059360903)) (node (lf 131954281644200) (lf 1080992018976014504) (lf 819747497601056808) (lf 131954281644200))) (node (node (lf 11208302727) (lf 8523341855) (lf 141304157569216) (lf 9076897052742051069988)) (node (lf 12282159251) (lf 59928551710733) (lf 3408225) (lf 12282159251)) (node (lf 128104447402121) (lf 1925315) (lf 13087260768) (lf 128104447402121)) (node (lf 9002839869819446395028) (lf 9298240007368016167116) (lf 1135001672419639340) (lf 9002839869819446395028))) (node (node (lf 13490266249) (lf 97926681115941660810297348) (lf 3326231) (lf 1153051255569743952)) (node (lf 1286173) (lf 48933972254741) (lf 3309935) (lf 1286173)) (node (lf 11611234445) (lf 16443547845) (lf 109961632350236) (lf 11611234445)) (node (lf 100617327796375) (lf 16175194345) (lf 12214599734) (lf 100617327796375)))) (node (node (node (lf 1089541) (lf 516147) (lf 16577872054) (lf 7305793433487435923464)) (node (lf 9961448981879698046982) (lf 48933166964745) (lf 3178809) (lf 9961448981879698046982)) (node (lf 1368227) (lf 1549291054346960968) (lf 3473791) (lf 1368227)) (node (lf 16040452239) (lf 15503777959) (lf 1080976068271767582) (lf 16040452239))) (node (node (lf 1006706695) (lf 12685058221) (lf 14093889002893577404478) (lf 9445480653445977653284)) (node (lf 10182981046450943836164) (lf 128106595147913) (lf 3342663) (lf 10182981046450943836164)) (node (lf 8486285992611741450374) (lf 827459) (lf 13087801408) (lf 8486285992611741450374)) (node (lf 16308953267) (lf 130857723322538) (lf 918826689403387944) (lf 16308953267))) (node (node (lf 13355835527) (lf 1581121) (lf 3318163) (lf 9445795916415010439224)) (node (lf 12416376981) (lf 13758922892) (lf 3195235) (lf 12416376981)) (node (lf 128105521160329) (lf 7315726437) (lf 16913031292) (lf 128105521160329)) (node (lf 65424767508519) (lf 1957999) (lf 918829987938271278) (lf 65424767508519))) (node (node (lf 5033287691) (lf 8412670172895966150788) (lf 3473695) (lf 5033287691)) (node (lf 103914386137229) (lf 102762974726246480931749908) (lf 3482023) (lf 103914386137229)) (node (lf 15906349229) (lf 7047274567) (lf 11274616862) (lf 15906349229)) (node (lf 135801968320663) (lf 7986913395) (lf 12885688384) (lf 135801968320663))))) (node (node (node (node (lf 155659) (lf 31339772813353) (lf 68727329169461) (lf 1135019264605683788)) (node (lf 3020005387) (lf 12027736550504384708614) (lf 3309863) (lf 3020005387)) (node (lf 103364630315148) (lf 1098997070629994644) (lf 3187075) (lf 103364630315148)) (node (lf 11142112669538808283150) (lf 7986798631) (lf 98962489376798) (lf 11142112669538808283150))) (node (node (lf 4630618117) (lf 1564851) (lf 2072701) (lf 972852292208951304)) (node (lf 122889) (lf 57730333745221) (lf 3506491) (lf 122889)) (node (lf 8412526040113757855906) (lf 6510321741) (lf 107214061027358) (lf 8412526040113757855906)) (node (lf 16174817455) (lf 13282128667113555558440) (lf 138546787385374) (lf 16174817455))) (node (node (lf 2617368583) (lf 16980091037) (lf 70927023743073) (lf 972867685371740196)) (node (lf 117110136348821) (lf 1044953874296258756) (lf 3277145) (lf 117110136348821)) (node (lf 57728185999399) (lf 1990885) (lf 13691805772) (lf 57728185999399)) (node (lf 93089501971846011145191444) (lf 62129722466349) (lf 783720899605282860) (lf 93089501971846011145191444))) (node (node (lf 1122313) (lf 17248559289) (lf 3162383) (lf 972885277557784644)) (node (lf 14563844233) (lf 7583965261) (lf 3260777) (lf 14563844233)) (node (lf 15772016811) (lf 7852564549) (lf 10469228572) (lf 15772016811)) (node (lf 93694038668630720082395158) (lf 1080995317913796782) (lf 7822239241346715402292) (lf 93694038668630720082395158)))) (node (node (node (lf 1597573) (lf 12416639157) (lf 1103514964915290292) (lf 16107044960)) (node (lf 112710479093893) (lf 48933166964805) (lf 3440941) (lf 112710479093893)) (node (lf 6509813789) (lf 48934106488855) (lf 3416479) (lf 6509813789)) (node (lf 11142328850567594819598) (lf 15638257863) (lf 100062001020958) (lf 11142328850567594819598))) (node (node (lf 13221568645) (lf 8389107765) (lf 141304224719085) (lf 9076473702282449567758)) (node (lf 1204243) (lf 48933703852041) (lf 3227973) (lf 1204243)) (node (lf 88859811084653856798556166) (lf 8389369933) (lf 13086933022) (lf 88859811084653856798556166)) (node (lf 105564794618024) (lf 1080992019110461608) (lf 1032222) (lf 105564794618024))) (node (node (lf 4765048839) (lf 8523341879) (lf 17249042672) (lf 1098968476817162276)) (node (lf 10256777031044682629126) (lf 1044953874296242312) (lf 3490139) (lf 10256777031044682629126)) (node (lf 11342766217) (lf 1892547) (lf 1335392) (lf 11342766217)) (node (lf 134702859493557) (lf 139104127639757) (lf 954857685445673004) (lf 134702859493557))) (node (node (lf 11342520455) (lf 1614019) (lf 3277077) (lf 1044943972181082182)) (node (lf 118759605059720) (lf 5839167571) (lf 3309933) (lf 118759605059720)) (node (lf 11068532857727317475340) (lf 16443613413) (lf 783712103512260636) (lf 11068532857727317475340)) (node (lf 101717107859607) (lf 13577380161132323242064) (lf 12080382004) (lf 101717107859607)))) (node (node (node (lf 1335435) (lf 864792845495992488) (lf 13798700558169410289718) (lf 90165322481691)) (node (lf 918828892453707914) (lf 57729796874311) (lf 3391797) (lf 918828892453707914)) (node (lf 794689) (lf 12691792317210438565960) (lf 3359103) (lf 794689)) (node (lf 11745419407) (lf 16040911015) (lf 13422362654) (lf 11745419407))) (node (node (lf 11074183301) (lf 12953559213) (lf 139104597409980) (lf 738672807629848598)) (node (lf 12013723795) (lf 110514274869385) (lf 3211591) (lf 12013723795)) (node (lf 127005875364007) (lf 843877) (lf 13087653934) (lf 127005875364007)) (node (lf 1466419) (lf 7449976939) (lf 864783493874843688) (lf 1466419))) (node (node (lf 13355786375) (lf 12953575607) (lf 3162371) (lf 9445831934216913190948)) (node (lf 12282159239) (lf 59928551661581) (lf 3490145) (lf 12282159239)) (node (lf 12416524425) (lf 1990851) (lf 16107724912) (lf 12416524425)) (node (lf 9002857885867424645268) (lf 9298240007368016167084) (lf 810743596881182766) (lf 9002857885867424645268))) (node (node (lf 900812293645844612) (lf 7822338331541218279556) (lf 3359007) (lf 9445831973799331790956)) (node (lf 1946329101) (lf 64327403610133) (lf 3342703) (lf 1946329101)) (node (lf 130303739125901) (lf 16443547813) (lf 85768350122012) (lf 130303739125901)) (node (lf 135801968418983) (lf 16175177961) (lf 1135007169977778230) (lf 135801968418983)))) (node (node (node (lf 872488965) (lf 516139) (lf 135805928259766) (lf 882780299124572168)) (node (lf 11745222791) (lf 57729259986953) (lf 3277113) (lf 11745222791)) (node (lf 1400995) (lf 14564368585) (lf 3506559) (lf 1400995)) (node (lf 8781505959233624260750) (lf 1908841) (lf 13690830878) (lf 8781505959233624260750))) (node (node (lf 1543577607) (lf 12685058205) (lf 14093884496544902529086) (lf 828752496758816804)) (node (lf 10182981059645083369476) (lf 128107668906181) (lf 3391829) (lf 10182981059645083369476)) (node (lf 8486322021408760414342) (lf 827427) (lf 1080973874818842696) (lf 8486322021408760414342)) (node (lf 8929043885775664726162) (lf 1941613) (lf 11274993704) (lf 8929043885775664726162))) (node (node (lf 11208417415) (lf 8657575993) (lf 3178761) (lf 9445804923614265196600)) (node (lf 12416376969) (lf 1630351) (lf 3228003) (lf 12416376969)) (node (lf 8560118005452542083208) (lf 7852597349) (lf 1597566) (lf 8560118005452542083208)) (node (lf 65424767508503) (lf 69826572574767) (lf 954858784957300782) (lf 65424767508503))) (node (node (lf 9597722763) (lf 12027736550504451858498) (lf 3490079) (lf 9597722763)) (node (lf 103364630315148) (lf 134704738771141) (lf 3252619) (lf 103364630315148)) (node (lf 15906218125) (lf 7047274535) (lf 94564442800158) (lf 15906218125)) (node (lf 7010591510958326464662) (lf 16577896691) (lf 13422477384) (lf 7010591510958326464662))))))
set_option maxRecDepth 524288 in
private def p13139 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ad4036472583ee18ec02081590c7e1ad4120864700da0004140c281016618da140c04103b60c3c068847309e60a02120c1f70c76010435a86e500d907de1c6811d0e4a1914393864702a204f409f871303ee07f4321863704d6009401f806d08c21424256842105e609d432782f106d60ffc20482410d311c9e138838d05730ae41444725823a0e340218151027e07640fe86370e4a01b400086e50c8e0c3c068847309e612e411247258086119425484bd044b0894391c64d0e430e04357471f86660c6a38cc2bf05fe0ecc207840907f2090421a4415875e0ec41fc83f5057e194c326864708720e9418684bb0e32105238ec401045507ee0fb81fb04551c6e32983330872185238cc4d10a011c1e1b481430e0d1c5e1b48143071a1c1a38ac11d027d1c4e1c782b50e230db41d846ff87fa193c15f82ff07661bfc20483f9039e10d235cc34707f60ebc1a183f50d711c3e1fb838f06d205641d746b7870e1ada386c2b507591c2e0f8813e8e130544383c3f7075d1b0e13786c28e0b118428484ad0e0a1c1c0ac85ba8e0f0ad4321826b004a09d417a81d10c6a19440f280dd0c6d074613581d08e0b010408c846108c6142426884ad090e04c41a08387070619443268705056a190c0e8c02504ea0bcc17a84210c9e074431a470582b20fd41d9470383b21c0a0b3c16704551c0e1c782710512107c15a83ff0c86193c01282f28843009413a82f305e2193c1b584208e03042431846ff87f60ff4327836b081d1b0e01c86c28dfb04641c481308dcb007401280210c6a190c180826f06da1b0e15f827a8d730edc32646b588ca1ac625484bd0d610e961368385061a0a12112c1990d4501661128059074a186c02b80550c8a18ec14d864701d618fc0a382c10c9e015431d80530c6e1bec07386348cb7070410443a5814e0a7c318805d0c89016601d80590c36015c029805500a2191431b863b0cb618c408483a5028e1bc431f43a58d86141c27183a680b3192c01d80a70c62016c02e80590c76196c322863702921ad428384e3074a0fa41f5864d0dca1ae237dc1db038a025c36646f9801600541ba82ff04f50f061bf81db0d9a1ab437542258c9600ec32182250c36009415580a70c62016c02e80590c76196c322863702921b541e046c582f605d411542258c8600ec02b805300aa014432d86370c7618c43628001005218d4084822501ca18fa372c6e509111bde25484bc844b04640ed8147019a089409846c58c86015c322829100a218c402a863b00a618dc32d864b00761b140a3863f0deb042437846f389a2121a378c0eb01ca191c31a830f0162033a362c2910d8a0f0608c829104d60e941f483eb0c9a1ae424184890a1212a426e84ad097a09cc36b83c10ca20d0c1c983fb08311ae608c81310db204bc0ec865103020e4c35c835386a60f9a376c17f012a0b4416c8643004a09ca1aec00b00220d7437646ef8dd60e9c376c64b06c205fc32182d901291bae1ae83a68dd3186c373c05901fb029c31840b3804218d405980250c8609bc00f801d014e18c403f801b0242047c07e822b03361af207ec17b01fa1b02179c26b06ce0bcc13a46e5895212f4357428184da12e4140468184e20adc34046e3805e054c03b46e187fe0dd41ac46df85ea09d236ec6d703af075c06842c186ea0bfc16046db807e0344000806c8db30794366402385160acc1d383610c85007e011801f0c55033e1368285019e075e0eb84b88daf0e1418982848dab13a403684d108c51b4e1cc820580ae0a22101c203044e0812368c0450212033a367c36b07611b3608c85128d9704640ee814702621ab41d446c98d0e01b2289c37f009604c2112c48503af13cc23941d583ae08940ea44ed80c613b2208c11b00660492206c411068e1032248c51309fa1242363c37d074d1b1627185070d8712d435846c180fe024a12dc25b03fd02de05b822a87b70dc416c83da8d0b063421286848d7f12a4275445988b2138a32dc37d06fe196a35ec07f01411aee03f809488430ffc207441d883a0d3421041418736050224dc50509351ae61c9841a82cb047c0b2801a8d6f0774098445988b21ad625a86ae8d67004c1ac46b187121abe136828288bb121c22e84bb050d1a1e343845e8d5b1a1c27146ab896a141c22f44c18a0a1302160c26f05821a06017827a81330d8415383a6812f082424085070939003604b800d01310cbe19783c30d011aa630784430c2909de01c82768d4f04740a681ef027d1a961c8813e8d4704741c8815102791a861bc83ed07511a7e20b833b074d1a760e2864e8d370ffc20f4699832a064411545ed838a17b234bc39b027d090e121867a8d2b04741ce8140895f12c4279846e879709cc25783ca89db0e7409f44af89da13fc257448d8a1e1232349c23902091a461a184db89b612aa347c4ad0a121392346c24702091a2e1dc83d68a2f08f41f743b58932141428843b387660d141da423d8a2e146427c4231846208f20cfc229033d02de05b801a892f143c24b433187fe103211ec331078a10b20b1c163047a08aa344c23f0186040a343c50709011a1621e86838a3a125627e849489271464249468187de10b427d850d8a1e143223bc51908ed11fe28f84d908fd19fe28c851689b7141c26d467d8122090c082467b818a040a33cc07501e1) (ReplayFast.packedGroup 6 0x7041064087861e021a033c6e90c3619140338636810f09b404340ef8626077c36e406780ce03ba043c145010d019e31f803b0dca016c31d814500da1a1c033405b80b603f2043c38903ee019e0ed86fc805b1924033861b010e0e3c15e802d02ba1b3c03b864f01be03ac072802f005618dc32386350c8618ac131810f895e009a016c38f057a056c03b802d07620dac0aa40878c92019c30d808702ba037c07581ed00ee0b0c08741ed80ce186c324808701be03ac017810f821e190a043c645010e0b14161807503da036c32386430c6a082431d8389009e0bd4140830d04e60e34328428184da0a1425a850709860c62139c647061a194413986470c8618d417a863f0c9e075418385ec84e70ffc20c420984da04741c8813f03b207f43288385061a085a0f6c63f0c8a021c03a863704120b14323830f009a09b40f6863b07120a1425a84b90a0e13cc261847301a60896089831a83db18fc31b82090c8a191c187804d03d908260ec81db0449021e043863701b6056c03b802b03a318d431580f7020215d20aac6350c7e074432740878c7e055403b802d0c6a02c4015862b005e190c00e804d04da0ecc1f480a50c620fdc1fa86a30c96193431d82d706ca0edc08c8273096612ac268850709de115c1e6808700110556026814302aa18ec08c838903b608240984279823a13b20e8c1d503a1098e00e802f05e6190a112c63b023a1a9210bc2f500520c6426284c90a121344256850104ea0cec20b419b809e066a104c6b10911043e32380670c36191431b820907120c3c136804d050a12d428384c3096e142423680e50de218d4058802905ea02f40878316841319143238637061e013432480670c360574136863b023a0e4409f80e503b207c431a865101621b72013c02701620bd407b80bc83ef108414241ed844a1a8c25c863109e6042423980d283d71af431841d1838a17aa0e7c39102aa05d6161871080d300a417a80b104ea0344255850708e1019e324817500ce01a4387864b06ca190c0ac871282eb18fc034806702ea0d0405386310e061a8c036863b08c6134424381cf02c618dc0e8865082eb05140ba863a83a30d041c78271067e0cdc14482b50c860d9c32783ff083e07640fe863b00821b220bac38f06b60544384871302e9073e19f8337033b076c09840b785b209f2035c26f006a0822033c645008601a4033806b028609e431d81450c7e029c05486310c5601fc0ce864703a219441d2830d039e07ac25a8637069e0d4428384c30e3e194c1fc8267076606cc0da80b70591074632381430c8a010c1ad833d066e0ce41c68717075e192c1f483f506c6193432783ff03a218dc0f9841a833b051431f86450086067410b41eb8286010c1ad833b066e1c1c20a817582ea192a0cec14306b606720e8c30f050a12ec26886bd09ea06041f1419d871a1c5c1d8864b057e05d61b2864280d71914021806906b60cec19b81750de6000400f86e500d6191c31d80a7016618c431b81cf061e1944067838d0b6d01ae3728647004a190c021839100d61054328417582a2056431d863f02ea000437282810c8d066e1d2842102c505d6021872882c7046435b406b871a010c08e813f03b207f41128637096a12e4187850709e6117c23986da80d311840fb806b02861c3431d811902c60e3c389864300d219441c382b9014e18c435e86470ca206743268175075e0fe438d417584d60dac1b4864f0c960ff417983b70d2101a60fb814302c61c4c321870d0c76051431f80690e2e1c9c325864703a212cc26884e1090e05d407e417b83d607b436241758e26190c135838f02321af40c0819d0c9a0e0c35c813303b2107a0b1c1f70e1a18ec0a2863f00d601a40a180670c8a029c318807f02c619440e7863704c6191c1d2830d096a141c261871f0ca60fe413383b3032606d40d982c9069e0d4405bc17b02ea066c01a80b684c7191410bc651039e038c31b41cf871209b408c81e50dae12ec26884870266060435e416382c619120c9c3af07660db416441638e2e192c1c681450c7e050c392816304c6098435e819305a1058e38b864b071a01fc13681450c7e050c10b86bd033606740c9864d076e058c0da83e907f2194c0e782d18e5a08aa0e7c23f039e0034049864f05a200d421483cb0c85058e1c681630e5b100c20f472583b207ac0f686c50e4a098c11581930d791c961c6838904da04640d781810266120c28484dd0d721062386c1f7028604741c88705848204f20fbc1f70e07010401e87030c751186054862a83ef1184322834103ee194413c863b070e046415c864700da118c268848702620774382863e8d931b2409842b9871e09c415c4341871e09c41a047038c621a8e0cb86a288c3010c0fb865104f218ec230863701661bce02182790e5218ea230c26d03ca1b5c37e84218de612ea13cc6a30483065c07e420985b209e20fbc1f70c76010412086450e4e191c21082090c7e1c14036442184e20e341a0c0250c860ad414442098e4e191c020806d08c2118c28484d1095a121c2508703008204641c6813104120d041c181c10c9a10841fa864306da1c32120c1f70c7601041c683890e4a090432386b5014e02a4318862b00da000401280b30c8618dc1b6830f019e16de1d7811102261af40d385b68e5701b401086348e53)) (q (ReplayFast.packedGroup 6 0x2fe1a98418816700e401683a70dd60d6c1af864b0c9e0ffc18186e104fa0f3c20440018c3618fc3228043000218dc0ea808780da1b9c05940018c3619140218023005a0e7c1668647010e0c3c31d80010bb6065c102406783be06941bd81ae8047073c30d802300ce01040ae814d0c75019e033863701c6008a033c0230c36098c0e7802d08ca118c25484d109d6121c033863b06fe1b64366865103b20e6434d864f06be0e9a033c465095213ac01181cf04e200b408e8063073a053414484ed03e202fa011c0230c36010431d803b007a18c40cb8150804700b431f825f0ca20dec0e7839f00ce0e7431d815f02c6122425484eb004616ea12fc61b04be010401f803d0c7618dc31881970281097e0e7839900cf019c0e782710c3600b403680250042007c321863505660c0413b828905b20d7402c4067839e09c430d802d08ca019c254803b008200fc01e84eb0c7618dc318839d032e0a240a080be80cf073c138802d08ca118c25484d109d6121c12f806100ce19441bd8163004609ce31d8267873a0a22033c02d0732019c011837906fe1934104863a84bf118c268848708ca12a427581cf04e200b431b819d0c76018c1ce825f051202fe05f8650833b04641bf819c84bf073c1cc846309a2128423284a909d609c401680630512008c19b8379075619340cc869503b2082c1f4825d04be033e229865280030604016837d04da186c0218285096a141c22f84b70a1212b4036801d0002007c06781ed013607aa131c0e90e55073e322861b039e12ec26884e904c611820e7c61b0086073a131c02d028a1b1c32783610c860bfc05bc035016d083e09c8397032e0b8a104c199028108160cc82e28283017c08e81fd028107de0cc872283db186c016801106ba1bb402c40b784de00b41be86c70dd60d6c05b864a83af076432d41d588ca12a425e81cf805a0df4357413186fe04640988489095206be27585030d3d0696254846508ea1b6a0acc11d02b1064e08e84ed03e2194418885be82f702cc0364175861e0a120aec04102ba047431d415d808200fc31d863702b307bc276414586be1b1a099c39b0e1503f6010806c817f0dec01140a58d7e1192038c0b101a1019e138806105110146327863f0c6a075418381c50bcd00b60288649071e00b41458271040a186c028806700e101fe145828880e31924016828b00a20e3c037c27105110146038803b0c8a09b4324806f0c36014c02a80510c6e18ec3188119071201fc1c5838d0c9a19440c2831303ca029203fc02d0c9201bc30d807f02ba19140ba8643051e02be075864680ff01c4037861b00aa18ec02986370c7e076c322807100de186c02a863b071204640288631007600b4145864902b60ecc1f483f507ee19343258185076e02bc099406f80e200ec322802d0516192414e82930c8e190c37c806f0c9e18d405f8391071a18ec328809700fe18fa04bc1c5012d02fe322802d0526190c14e86470c920db414583ad00fe01c43248645005a0a4c321828b053a191c03786350df2193c31f81d5038a0fdc1fc864b0862194c21485f0814b11740994097828a077404b816280e31914136802d0c9201c405f8647053a0a3c052861b0c8618ec0ae8175009e0e241c680df01ca194431b8635061a02c40f280d108e613cc25c8286817f00b403f8643052603ac30d407f8c9200b4145815907660fd432683f70c960edc1c083f90ca60fa4136836d07620d341c8838d0e3218ec328864f023210e437f83630686137c1f084ff09e101c6322802d051619240388647053a0a3c30d8643005e056c03b40718c8a01c431f802d0516192403f861b02b60ecc1fc83f507ee194c32580bf071a1b3c327842901ce18d40ea81c5086217c205fc0e10ca6193432884390c7e18ec0ee82030bf501fe322802d0c920a4c321806f00fe03f2057c3e3091212a427b406f86da01ba03fc64500e218ec324802d0526190c1b6863f028a1b94027828b0c6a05ec1a8838d0ca2058c241850908da1184137803500fe09ec00d82f105fe02bc34e80be82f71914324802d0526190c1b6828b07620eb40d281518d7a1182003c007019902960168649053a0a3c30d81cf0c8501c63248391005a0a2c0a886a3076218c41b686430526186c03b802b014a18aa037c3010d85019628c84a3044500b6016806500ae186c033c05d01f90196016803b0c921914033806500a6015402886370c7618c41c486f480cb1924016861b0dce191402d863b0712046430d806704da00ec005863700ca01bc323830f050a12ec25a84d10a0e121c261815900e219440f2871f0266194c0c0826707f206ca038c647071a064c1fc871f0ca501be31b826d0dca03a431a80b10d6a01b40a180a90c5601bc32883130dae07940eb406f81d218d40588389023209b4037838d0d36107c327834707620ebc15f83f70c86192c17c83670d72136c13a406f871a18d41c4811904da0764108820f02f61b040da81af01ea0fdc0c081030c9604cc12384830a12137423680bd05e20cc420c864f06c61ae202dc05b0c35019e322806700aa014c0288631007601c4037863b0712046431f863703b609b41d981ed0c8e0c3c14284bb09721344279848708e604cc04d80d283db18ec31f863703b6039c31a810907ea02c4066864d08ea1bdc390415584ba) (q (ReplayFast.packedGroup 6 0x71417b84e709e6127c263820d022e0c7201fc02d06fa18d4323829b0082190c1ba81d100d6192c375802d007b0a6c1be84588047191401a802d0c7e191c14d863506fa09b4000811d00aa008c31b80b1061e00f41428651096a12e41cd850709e6130c239831900e20bc417b82f503b2193c321813f06ea09bc017807504f5008e0008055023a191401a802d0c8e0a6c31a837d007e050c01c8651061a0e9425d84b509a2141c274850109860c6438f82f105ee0bd4329864f0c860dd4137802f04fa008c0ec81f903ea035420b801b06760fec1d083e9008606cc0d8826502ca08aa021c26f023a04dc0cc8191032e0d6404182d90779008e000814300aa0474011403f8002015408e802d0c8e0a6c1be803f0072194418683a5097612d4268850709d2140426183a7028a0ea4375871f06760d6c32783e90c96194c20b842f03b2114409f8139069606841eb4041805202643478002806b18fc31a802d0c8a000401a828b0522190c160864f01c218dc020863b028e1bea020c001005e015403b803f829e000201ac001006a038431b403b828e058c35683a6807304740fe8696806b18fc31a8645000202c401e8651006a18ec02a8039007500d60168147006900ee322839b007500f613680ee8077047409f813d03b2065c0fb8631097204242798473019900e631a863f0c8a00040a18035029e18ea01ac02d0002067437d84890c9e12a416084eb0c860d843634025805a0df413684b905050006016861b0002050c0a5863f004a010c0ae8644804b186c01680010286052431d8025023a018c1ce8704804b0094016861b0002052431d814300be04740a5863f03de090409c40258c3600b400081490c76016c31b802d0c36191414f8001029218ec0a5863f02860e7c01086510626009416685fe804b186c0168001029618fc01280e90c690096016861b0002052431d805b0c3602c40168645053e09b400081490c7604740a5863f0286008432886d7062612e4279847301a20764011c20f027d008608e81328003186c016800105160aac14f86430c8a09bc010803b008209ca010c61b005a00041588647004603a4011861b005a0004158864701c6186c31a80210c6e02c4016861b00020ac4323829f0c8a0aac321828b004a00b430d8001053e191414582ab0c860ac432380350ca20dec1378289068a0e741ca863b0c9a046436c848309121424254845b09d613dc01c83a306720cf41f180090302061403c80a10c6100e6016861b0556190c14583eb0c9601ac230403584de00b41cc8289004b017437c86310c9e0d7c02c80a306e201ac31540238c3600b400082ab0c8609bc158864700460c04145803904f60dc41a2835b053e191402c828880470004145861b005a0aac321829f0c8a0ac4323863f04de18d4076806105120d141cc839d0ca218ec04b864f05fe09ec01a862b014602fa00fc50f097d000e13583610dbd0006000800301ba007c32880030002008c323861b0c6a00f4322803f0c760104016861b0046191c31a801f0ca20dec012864301fa119425484eb074e0d6c375864b07520fa41af864f00ce18ac054861a80cf00b40bf82d902820f6421783b90ca61a84326403f829a056201ec043074a1aac07e401f8006000400f80dd0c69007e000800303e6186c016801f0c8a0e64030869b0d4e193c31d835f06fe01041d380a501f9007e02181d501f9000e01186470c3600b431b803f00ce18ec00186510622079409840038c6e021c30d80230c8e000401f80670c7600f4036801f003a000c07e8635005a0dfc0128643073202cc2728509095a07b40168637010e0e6400080670c760dfc30d80230c8e00fc0128643007a03f431a806d003a007c05984e30a0e120408c812f0302186c05381ea816709bc01686ef002e02ca043c0230c8e00b41cf8645059a0c3c2ff403d805a0dfc2328463095213442758487074e1b641af8651007a193a033c0230c8e0004016839f029a064c32282cd061e16e201ec02d007a18ec1bf846508c612a426884bd090e1b340ec869b073219141368174807b0e6c0f8869a8003008c30d802d073e18fc000827100ce018401e863b02be0dfc020808702a219441cc80f082a3186c020802d06fe058c0ee86cb091212041f484a90a0e13ac22f849d0dd601b410581a50c9503c60168647004a190c07884e909a2118c0bd40f18a6602ca012c0250daa0262043c02301e100f6000861b010e00f405fc2df0c61021e033861b010e00b405f865106f60e7c011800100ce0184138839d05120b3c30d8465095213ac1d386eb07520d7c32583e90c9e054432686a10ca610bc0a0846082a306641dc83e6828305fc1ed40bf805a0e7c011800100ce0184138839d05120b3c08e861b0c7e050410481970c9a18c41bc803d02a205ea033c0230c8e186c31f802d073e18dc01f80670ca202fc31d815f06fe076c0ce83c10912120432584a90a0e13ac22f849d075201b410583e9034b007c12e817f0369019e1888066817f0004031861b0c6e00fc05f806d003e186c0538631032e1af205fc02d073e008c000806304e20e7414482cf023a18fc23284a909d6054419b8379075619341f48199017d054623184d10942119425484eb005a0e9c375835b06be192c32783ff0dc20ee432686a10ca610bc20f81d70815) (ReplayFast.packedGroup 6 0x29404a403f84aa00fa054c67f005d001605a8004814f005435940a58d1a00c403f40a3869a0d14207409d82e6086c0b740998cd218a4149866e812f091c219408786ee0072039c23f00e5020e06283048103030c03fc2470205016602c859680fb026c036818d0926122a03dc23b086901a612a841300d101e611a821304d1018e031851080ef0f7c03ac255005d01ce06180fe80d3032c020847f0085019e11681b9040e048c0e3806902e500261b98008807b0f14119803d0112019a038c37706e610da036c16102e101ae123843480d300a42474067892205ca031c4c105f5018609a825a807708bc203803a808b0f7c022405f87be00ba027c22f009e00ea02ec49b08f500861cb802080b71a340bf843480b3044c300405787be014202ac2e70089014e28a802d0669014628b802e809f0ed40e4404d818e040a025c0370005012612b821104d100162008004804705dc1dd80810045011e11c8102808b108c197404381e6042a020c425087d00fe212843a807b108c118403b884610aa01cc423085900be212843c805b136426b402b89fa11aa014c5050931009e2878026804b143c0124027899a0c8a012c4a50445008e08f81688043047409d401d823604a2004c11b024d001e08e8138800b04840df400382360492000c0050c8a008c027863b009218c4000800300a6038406d86470c6a001c0a180390ca2065c18686bd0c56040407b8565022615da003c0050c8a008c027863b0006000401680e10c8e0a6c08e80490c620df41368053000e01d401c8651061a09fc25d84d109d21404363833b082e07640cb8138800f000401680050c8a008c027863b0006036c31a80e10c8e0df414d80410c8600bc029814f00ed001600180050002014c1388267000a0004001805304e20a241ca864d0da61944016863b06fe0b7c3188047030a037c31f814703ba058c24484810952141c27584f7093a082c12e805b07d20fb406740058002000c06d80010576191c002863b073a001c15b8643051618d400486470c8618d417a8003000200b41bd8651004207f434d8050801300b401f84b309a213a41ce811d06c20004001805300820e840a184ed027a07d40cc869900861932003c0050c7600040ec807504f1001600082b70c860aec323828b005a0dfc001800101b6037c31a863f028e0102001c001001218dc001804d008a1914318839d00aa04740a781970279000e0118009073a000402a8271000601fc0034003800202bc004800102a6047431b801d009a191427681d900aa001401086510622039431a800300ee00b41bd800105160adc10b8642803b00240008153023a008c27681d900aa00843288637062200b4072863500b2190c15b86e2801318dc31d8025005a012c0118001003a0adc321826b051600ec32381190c32185c07280730c6a02c417a803f005212cc25584b109a2141c27984e908ae11c42378009004e02f403c862b01ea03ec07c8093005618c401e817f0c9500f60258023005a0dfc0168001056e190c1b0828b05c219341f583a08057012c08486d100fa01ec066830b03c2078c1918223007a133a00ec03b0c8e000407286350006012c011805702ae01da001c001005e00ac0018643021e18aa001c001005a00740178643054e000a02dc3e306720e8a02cc26b06c20a9c03440258c6e18ec0258023005a18fc003814703b60a2c3668481090a141c279849d08e60094323820b00b20444069405984e2016400040258c6e18ec31f81db005a051c366848509e611cc2408507093a012c000820b01ce18d405881110199001e01286470c6e008c1388001005a18fc003863b02320dfc0a381db0a26122425484cb09d602641d3864306b60adc34082f10632016618886d30ca1001e000802300ae09c41ce8289023a008c1ce800100ae053c09e81970c6206540c084ed03b20094323863704e201cc15b8643000e194410083110376006c03c810901a611cc27984690139001e0168361023a008c1ce800100ae053c09e81990c9a0de40cb86310322060427681d90c6e07ec02183a109c6141c0848006808700b41f483eb07da192c329817d04ca06d2003c46708e2001c04e403f8052000a012c025007703ac0004025805a0004011803f0ca20dec15d802500ae09c431f803b04e500fe15d82710da500f626c84a6804b0004016835f06c2193c1608642804301540a980208047008c016864506fa09b400080250c8e0a6c07280db0c7e18dc187828509761344243803d0c76051c0ce403d8002015408e802d0c8a0df413680250c8e0a6c01180db0c6e0c3c14284b909e611cc0a7803d073604fc09e81d9032e1c04069403d80020094323802d0c8a0a6c01180db0c6e0c3c1be826d050a12d428384c3063612e4279847301ca18fc32881df0226034a012c00101ce008e0168645004a0a6c011837d04da000406f8637061e1bc414284b50a0e130c112403587261062012c001015e008e3228035004618ec016863f028e191c14d8635007e010c016837d0c6a191c14d81470082190c0cd865106ea0ffc01e83a90dd60fa43258059004a13cc24f84c7063a0ccc329842f0816055422a4059805a191c14d837d0c6a010432182f1016e18ac08080f70ad500f6016803d0c8d00fe016863f028e191c14d86350cf200fc021c64f028a)))) (q (q (ReplayFast.packedGroup 6 0x36c062807f009900be061805b005a045c29c802d01ca157c069853b062a0cd2016c03107ca00c401680e1018d00b606380c3006202bc05b80b107ba03942af802f0a3e00b419a8113009500be03a806d005d039617280c30a8d038606b80af0151034e01883dd09a619fc06940db84de031418440d78a7a11242af40c384de030c16d40d3805e092412983e50a69030e1f980308153157c222855c8123045429140318aae00c41ee85510abe0bb422380c7022609bc16e808505b60efc04880a90a4a13ec2468051043e08640b840a984de0b6c1df83ee80631544066803101520d541a483d5089e19d4045c08b0ab900c61a7835507ce154400c80c7048e00c40d080c2812309bc04882dc8187045c06140cf84de024e04982dc819b0bb41728544818f045408985208187044c29540bf8a5e14b4294831505de018a04cc2ed05d214fa044c27104de022404c8291053e187a044c27104de1984044866e816f0ca41938548815f113403583d300f2091c00c80ae809b0d241ab840b009a1022055c24700d603341e980ae80f711341e9807a814f091c083407d869209c413782c900fa0d3c0ad83ae8117022c2ab407d80e609c413782c70a8101ce053827100e602ac14782a7054219ba039c07d02b601ca055c27104de02ac33282ad0cc102ae14d82950cd1029e03e826f015602dc0ad80a6816f09c41378663015601f40ad80b70ce102ae145834f069209c405580bf076219c205fc271015609bc33180b7854619b2055c28b069e0d241d8826f014f029c33382910ce5029e14b828d0cd501ce145834f00e501f603e80a681530d541a7834906ae02a405b855308861552054c0a9088e11142ac40a98ab6112c2b040a784e209bc05386210c4a0a3431340a784e209bc0538299054a198a053c27104de199c149866c81170f0c2a34087869e0d241d6407d80fa09c4137808681130aac0674087810e187414a861e810f0a84147862280fb0aa4138826f055e0a7433040798476113406640638076101c031406f80de0b8a022c24d008901ce1a483b080db094c293405b864e0c942a140598226015608a8566809f022c04485628097168c18a85a0808b032c021404186ae0d24207403d81ae04d410140298822012c07f4013804217f2004c01306b2029c00c80a0800b185401085fd0012001402d8038800b002411d80490c1e00e404b806b0162029403f868d01020dbc0438005005209640d1816704d20f6405180e501d2174c16c83af059e016417580010bde048c2e04029801208ec02480db00721a34042807f017201ac1df8097080a0204307803d0bde174c2f0822d03720f7c0b0806d0916123c33f8493005201040c481dd039100f62e585d90bd2163c1ef8161045a01f201cc579021a1692004c021001217f2010c1110b4900263098021001206843078211007a19f410a8213007208bc07785d701c216ca01cc079008a178422183df025a015401c859a807b110c055803d042a0f7c02780be804300240d082370c1e09a40d482570042169c2f180c707be03dc01c4021846e09a412b82270352068401080a90cfa03bc07880e10bae030c069807281c3110c1ef812d007203842cd40f1888616c407085bc81df110c2ec85f301c30f0c02b40a9888602fc055803d07be013e09685a50073026c03a868301d900860d081a9046e09a412b8443045e00e433e80b100f206e402282070042177c2ee832d080e0f0c027865d017205fc07f4045888616c402285bc80f3110c2ec80450be500e605f80ab007a081c010c12d088603bc01086588013183c01c8215042603dc30985d300f202c420685c10bde0f140918609080e195c004867680f302fc07880fa8073184c3078443007215fc086856d047202c413485cf04b2171c02f851b0a1a00ec34485c88073183c01c80a904b201e41348587047203e2054c233088602a201ec573021a163a01cc0390c1e0f1422181c101fa06c412c8269047202fc09180e1007a081c2b940fd8c1e08cc22181a3015302a42f0403984ae012403c8239007203ee2c380f9821a15c201cc0490472183c2218039017e03c6091803d0af102fe2b4810d0af500e602482390c1e0f1422181a30156094c05f80390a36017a055c583021a15ba054c3df078a02a424584f900da02ac1f740bf888603bc05f865c81c319740048640816b05842e94039878a08cc28680b5064200e205fc68b077203c205ac1610466108c2468025038602fa00bc0170c0e17541e38610802f005c1e180b4802f03842e84013802e004c05040dd844206dc06e818681c7038c2fa40f78d52184a07ac405039503c61a283e681b7036c2ec824f0bc903be22183df0cbd03b60c7821f03150116173804481d717d430a80e388261832005c01100160252049c019001e024a070c3c90c05037e1cd841e80bb01740f340dd825607fa054c2530151036e12582530bf1035612882530b51015e173805681a705e40e9406181ae0182068c09b0bc1033e1488622818f031c2fb40cd87a210d2063c5c3025a178a05fc3c502c205b205ec187044207a205bc54b0a9a0d6205ac3c50b9900c6081810500620252059c105020600c435d4083863e020a026c23f0099015e129805680bf094c02f405b848a016a01dc32d007502c611c867a800b073400240af820a) (ReplayFast.packedGroup 5 0xca40378315066a134c33f80410d1200ba00ec031003a0044003807b012900c602c8095010e004400381a1009a02c400881130062013c025833509a619fc01b404f864e022c058859280830044020404d802219f400340338022068400340238226159a006c00d0099004602781130102044c2c580110226023a008c08300b208e422080490cf6044c0d381c1009e025c03580ab0d1a01ec0d6802906de028c207802300221c5402d85850afa1644019812d040e098431c404f82260222018c2ed05ca167200ac1b9040e093402e400d845201f2003c1130106001c0588054800f044c2c0800702261682003c00701060264037800d003a028400a80b9008d007608985ac801b001c04c81130139001e041823b0062113403c800d0d1a06b40d380490016001c0898099003a162c019857d0b0a024c2c8400d822600c40418079009e0034226859f05ca18b2018c031022616aa018c11305da0264041805901420c942d7803100960cd2018c22d0d1a021403f80b909a6135433f848d092e017c2c281a30afa00cc007c00f02d60efc11080f500610286089858a813b162c2d085a30ace16b405d8014812704b431e402f8b1216340178092802b0c5400a4041862a0102041c1130105026634480588103020402a409582261652049c1130b09014e1ef805280bb032c02e804480e317942fc812d0b89007612380710039024609185b480db0f7c03640378b5600bc2c240338afa048c2c0401d803a00dc01980a6811f16ac22385ae811b0b942cf408b864a0c9c2cc40898b5e11142d64087822616ba041c1170b2901ce039803080fb07ec20180de80e7101417e406f80de1832004c0090d2501be08985a280130234047800880a70584029406d87e208f403a40638bde18242038612809b089c0cf4009809a002202dc71d0865014e1298684809b14c4089854e80830ca4029803a8063091c21b402f888e017a016c21d01b9006e12580bc8013002400d4019889e001200ac2ef065a018a007c123013900262a881170a7a154406385510032002433e80cd001206842a8867d0162006411b85570abe14dc007825307be01441df808b0102005200cc1ab001100560208436801f155c223855e80130054007802d06aa0d3c1a4827106ae09bc00c80cf0472040c03e80e705960ebc0d18008803309bc0078093002a1544007807904de08e40418689020602a405c855d0652044c05f400980120b8a00ac541002a00bc0438019011100be039800f019e039c02340198132154200ac02d069e005400c806f034e0282007c00f003202542a88693018d00b62a88117005a024401680d7005e)) (q (ReplayFast.packedGroup 4 0x195400d8007003d009600380d08017001c0588239045e095c10880490882002c285803b0c11002e00380f3084611dc249800b01aa026c02180c9005a02d40324021800e03aa00dc25101e608bc21180cb0372104c022806908f211f423d8025092a126c0c1801a802f000c00384270031002e00385e08007001c01080230022005c00e82390d1a01fc22681ad00f6021405c806b00920efc00180070b62171c03385d88007001c03f80c104721134024868d00f201ec00580d900d60efc05c8085035a000c2bf858f00ce15ea001c44d00f201ec11c80b3038202940d680030092026c00380e3083a18bc31980cb003f02442e54017802e008c003802f0bc2001c33e84410b4a001c04d860f00a6174a00bc007002202c40118425003e181c30885a70bc6182c195800507be0b9c079825501360bbc220807500da014428d851d002e009c015849503520b5405680ed0292170a00fc0070162178400385a5000e181400380f3000a110403f80b9084a00cc177832b0c1e01dc02b851b077e007c01880268067001c304403185a601ca017c0070009005600385a90bca01c42e285f901360052011c0070c2900760038612802317f4003c117022a008c04a80330022001c33e8095003a044c04681130022001c12185a10022001c0d581130022) (q (ReplayFast.packedGroup 3 0x60378689000e17bc0088003034e001c00084410009000600380090002000c00881a30d26011c04280b90026002c00c822d0042008c01f851b091a125c00a8123001d002600181a10021000600180110002109c11c8049034e113a000c01d002201fc06082110472000c000800900c200f40de8035013e0032000c011000608e40d181a10026069c0148015000e181400381230c1e0b9c0004015800e1702009c0070ba5002e00385a48007000c0054011800e004a005c689000e17ba001c0070b4a044400b8011000e169400380b10382000c213840d00c606ac0058025000e178411c81c1083a00840d68029002a) (ReplayFast.packedGroup 0 0x80070071)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13139 : (runProg 5 (evenMask 217) (s13139,get4 s13139 0) p13139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h76 h80 h88 h103 h104 h111 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u111 (R u109 Z2313 109) 111)
  have u105 := (R u111 (R u109 Z2318 109) 111)
  have u101 := (R u111 (R u109 Z2319 109) 111)
  have u125 := (R u111 (R u109 Z2320 109) 111)
  have u77 := (R u111 (R u109 Z2321 109) 111)
  have u47 := (R u111 Z2382 111)
  have u112 := (R u111 (R u109 (R u103 Z2410 103) 109) 111)
  have u107 := (R u111 (R u109 (R u103 Z2419 103) 109) 111)
  have u127 := (R u111 (R u109 (R u103 Z2422 103) 109) 111)
  have u79 := (R u111 (R u109 (R u103 Z2423 103) 109) 111)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13139 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1409,(R u113 Z2928 113),(R (R (R Z5780 u60 60) u112 112) u124 124)⟩,⟨(R u65 Z226 65),(R Z1787 u39 39),Z3498,(R u65 Z226 65)⟩,⟨(R (R (R Z719 u77 77) u80 80) u110 110),Z2177,Z3856,(R (R (R Z719 u77 77) u80 80) u110 110)⟩,⟨Z1148,(R u49 Z2587 49),(R (R (R Z5219 u60 60) u79 79) u124 124),Z1148⟩⟩,⟨⟨(R u1 Z37 1),(R u29 Z1477 29),(R (R (R Z3050 u107 107) u124 124) u127 127),Z6841⟩,⟨(R (R Z347 u72 72) u79 79),Z1829,Z3586,(R (R Z347 u72 72) u79 79)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2301 45),(R Z4124 u79 79),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1229 88),(R Z2649 u60 60),(R (R (R Z5295 u60 60) u79 79) u124 124),(R u88 Z1229 88)⟩⟩,⟨⟨(R u1 Z91 1),(R u93 Z1533 93),Z3264,Z7521⟩,⟨(R u76 Z486 76),Z1859,Z3710,(R u76 Z486 76)⟩,⟨Z988,(R u49 Z2497 49),(R (R Z4580 u60 60) u124 124),Z988⟩,⟨Z1307,Z2737,(R (R (R Z5409 u60 60) u112 112) u124 124),Z1307⟩⟩,⟨⟨(R u65 Z129 65),(R u88 Z1637 88),Z3352,(R Z7733 u104 104)⟩,⟨(R u76 Z600 76),(R u103 Z2022 103),Z3773,(R u76 Z600 76)⟩,⟨(R u29 Z1044 29),(R u49 Z2525 49),(R Z4732 u127 127),(R u29 Z1044 29)⟩,⟨Z1374,(R Z2808 u39 39),(R (R (R Z5578 u60 60) u112 112) u124 124),Z1374⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R (R Z1437 u12 12) u60 60),(R Z2993 u124 124),(R (R (R Z5844 u60 60) u112 112) u124 124)⟩,⟨(R u8 Z261 8),(R Z1815 u107 107),Z3506,(R u8 Z261 8)⟩,⟨(R u16 Z729 16),(R (R Z2187 u105 105) u110 110),Z3868,(R u16 Z729 16)⟩,⟨(R Z1170 u24 24),(R u49 Z2591 49),(R Z5243 u79 79),(R Z1170 u24 24)⟩⟩,⟨⟨(R u1 Z44 1),(R u93 Z1493 93),Z3169,(R Z6857 u104 104)⟩,⟨(R u16 (R u8 Z364 8) 16),Z1833,Z3613,(R u16 (R u8 Z364 8) 16)⟩,⟨Z934,(R u45 Z2332 45),(R Z4204 u79 79),Z934⟩,⟨(R u88 Z1238 88),(R Z2653 u60 60),(R (R (R Z5306 u79 79) u112 112) u127 127),(R u88 Z1238 88)⟩⟩,⟨⟨(R u1 Z101 1),(R u29 Z1557 29),Z3274,(R Z7540 u104 104)⟩,⟨Z512,(R Z1866 u104 104),Z3730,Z512⟩,⟨Z999,(R u113 Z2509 113),Z4616,Z999⟩,⟨Z1330,Z2754,(R Z5438 u112 112),Z1330⟩⟩,⟨⟨(R u8 Z147 8),(R Z1655 u80 80),Z3386,(R Z7742 u104 104)⟩,⟨(R u76 Z607 76),(R u8 Z2048 8),Z3799,(R u76 Z607 76)⟩,⟨Z1091,(R u113 Z2549 113),(R Z5083 u112 112),Z1091⟩,⟨Z1386,Z2840,(R Z5593 u112 112),Z1386⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u76 Z1445 76),(R Z2998 u124 124),(R Z5864 u112 112)⟩,⟨Z293,Z1821,Z3531,Z293⟩,⟨(R u16 (R u8 Z785 8) 16),Z2199,Z3876,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u88 Z1175 88),(R u113 Z2605 113),(R (R (R Z5255 u60 60) u79 79) u124 124),(R u88 Z1175 88)⟩⟩,⟨⟨(R u65 Z66 65),(R u29 Z1508 29),(R (R Z3205 u110 110) u125 125),(R Z7087 u104 104)⟩,⟨(R u1 Z408 1),Z1838,Z3637,(R u1 Z408 1)⟩,⟨Z960,(R u45 Z2339 45),(R (R (R Z4242 u60 60) u79 79) u124 124),Z960⟩,⟨(R u88 (R Z1250 u72 72) 88),(R Z2678 u124 124),(R Z5335 u112 112),(R u88 (R Z1250 u72 72) 88)⟩⟩,⟨⟨(R u65 Z115 65),(R u29 Z1567 29),(R (R Z3314 u112 112) u127 127),(R Z7544 u104 104)⟩,⟨(R Z536 u12 12),Z1924,Z3756,(R Z536 u12 12)⟩,⟨(R u88 Z1022 88),(R u113 Z2514 113),(R (R (R Z4700 u60 60) u112 112) u124 124),(R u88 Z1022 88)⟩,⟨Z1349,Z2774,(R Z5499 u112 112),Z1349⟩⟩,⟨⟨(R u76 Z176 76),(R u113 (R u65 Z1701 65) 113),Z3422,Z7776⟩,⟨(R (R u76 Z617 76) u80 80),Z2136,Z3821,(R (R u76 Z617 76) u80 80)⟩,⟨(R Z1119 u24 24),(R u113 Z2554 113),(R Z5122 u112 112),(R Z1119 u24 24)⟩,⟨Z1395,(R Z2865 u24 24),(R (R Z5650 u60 60) u124 124),Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u29 Z1468 29),(R (R (R Z3046 u107 107) u124 124) u127 127),(R Z6371 u104 104)⟩,⟨(R Z299 u72 72),Z1825,Z3566,(R Z299 u72 72)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z2266 u12 12) u60 60),Z3881,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 Z1181 88),(R u113 Z2615 113),(R Z5278 u79 79),(R u88 Z1181 88)⟩⟩,⟨⟨(R u65 Z70 65),(R u93 Z1529 93),Z3216,Z7490⟩,⟨Z459,Z1852,Z3647,Z459⟩,⟨Z983,(R u49 Z2491 49),Z4528,Z983⟩,⟨(R u29 Z1255 29),(R u113 Z2708 113),(R Z5376 u107 107),(R u29 Z1255 29)⟩⟩,⟨⟨(R u65 Z125 65),(R u93 Z1581 93),Z3318,Z7587⟩,⟨(R (R Z564 u79 79) u107 107),Z1969,Z3763,(R (R Z564 u79 79) u107 107)⟩,⟨(R u88 Z1033 88),(R u113 Z2521 113),Z4716,(R u88 Z1033 88)⟩,⟨Z1360,Z2783,(R Z5527 u112 112),Z1360⟩⟩,⟨⟨Z194,Z1761,Z3462,Z194⟩,⟨(R u16 Z683 16),Z2156,Z3826,(R u16 Z683 16)⟩,⟨(R u88 Z1133 88),(R u49 Z2576 49),(R (R (R Z5184 u60 60) u112 112) u124 124),(R u88 Z1133 88)⟩,⟨Z1403,(R u88 Z2884 88),(R (R Z5701 u112 112) u127 127),Z1403⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1410,(R u113 Z2934 113),(R Z5807 u112 112)⟩,⟨(R (R Z244 u77 77) u101 101),(R Z1788 u39 39),Z3500,(R (R Z244 u77 77) u101 101)⟩,⟨(R (R (R Z720 u77 77) u80 80) u110 110),Z2182,Z3857,(R (R (R Z720 u77 77) u80 80) u110 110)⟩,⟨Z1161,(R u49 Z2588 49),(R (R Z5230 u79 79) u112 112),Z1161⟩⟩,⟨⟨(R u1 Z38 1),(R u29 Z1483 29),(R u45 (R u29 Z3115 29) 45),(R Z6848 u104 104)⟩,⟨(R u8 Z354 8),Z1830,Z3589,(R u8 Z354 8)⟩,⟨Z894,(R (R u45 Z2312 45) u47 47),Z4148,Z894⟩,⟨(R u88 Z1232 88),(R Z2650 u60 60),(R (R (R (R Z5300 u60 60) u79 79) u107 107) u124 124),(R u88 Z1232 88)⟩⟩,⟨⟨(R u1 Z92 1),(R u93 Z1534 93),Z3266,(R Z7523 u104 104)⟩,⟨(R u76 Z497 76),Z1860,Z3725,(R u76 Z497 76)⟩,⟨Z989,(R u49 Z2505 49),Z4596,Z989⟩,⟨Z1309,Z2748,(R Z5410 u112 112),Z1309⟩⟩,⟨⟨(R u65 Z130 65),(R u88 Z1643 88),Z3357,Z7734⟩,⟨(R u76 Z601 76),(R (R u103 (R Z2026 u101 101) 103) u104 104),Z3793,(R u76 Z601 76)⟩,⟨(R u93 Z1070 93),(R u49 Z2527 49),(R Z5064 u79 79),(R u93 Z1070 93)⟩,⟨Z1377,(R Z2810 u39 39),(R Z5579 u112 112),Z1377⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z1438 u12 12) u60 60),(R Z2994 u124 124),(R Z5845 u112 112)⟩,⟨(R u8 Z263 8),Z1818,Z3527,(R u8 Z263 8)⟩,⟨(R Z750 u47 47),Z2193,Z3873,(R Z750 u47 47)⟩,⟨(R Z1171 u24 24),(R u113 Z2602 113),(R (R (R Z5244 u60 60) u79 79) u124 124),(R Z1171 u24 24)⟩⟩,⟨⟨(R u65 Z62 65),(R (R u93 (R Z1499 u77 77) 93) u125 125),Z3181,(R Z6951 u104 104)⟩,⟨(R u16 (R u8 Z368 8) 16),Z1834,Z3632,(R u16 (R u8 Z368 8) 16)⟩,⟨Z936,(R u45 Z2334 45),(R Z4212 u79 79),Z936⟩,⟨(R u88 Z1242 88),(R Z2654 u60 60),(R (R (R Z5307 u60 60) u79 79) u124 124),(R u88 Z1242 88)⟩⟩,⟨⟨(R u1 Z102 1),(R u29 Z1564 29),Z3278,(R Z7541 u104 104)⟩,⟨Z531,(R Z1867 u104 104),Z3732,Z531⟩,⟨Z1009,(R u113 Z2511 113),(R Z4694 u112 112),Z1009⟩,⟨Z1332,Z2755,(R Z5449 u112 112),Z1332⟩⟩,⟨⟨(R u8 Z153 8),(R u49 (R u1 Z1669 1) 49),Z3395,Z7748⟩,⟨(R u76 Z611 76),(R u8 Z2049 8),Z3800,(R u76 Z611 76)⟩,⟨(R Z1116 u24 24),(R u113 Z2550 113),(R (R Z5085 u60 60) u124 124),(R Z1116 u24 24)⟩,⟨Z1390,Z2841,(R (R Z5614 u60 60) u124 124),Z1390⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u76 Z1451 76),Z3018,(R (R (R Z5866 u60 60) u112 112) u124 124)⟩,⟨(R Z294 u72 72),Z1822,Z3536,(R Z294 u72 72)⟩,⟨(R u16 (R u8 Z786 8) 16),Z2209,Z3877,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u88 Z1177 88),(R u113 Z2612 113),(R Z5259 u79 79),(R u88 Z1177 88)⟩⟩,⟨⟨(R u65 Z67 65),(R u29 Z1509 29),(R (R Z3207 u110 110) u125 125),Z7093⟩,⟨(R u65 Z434 65),Z1846,Z3639,(R u65 Z434 65)⟩,⟨Z962,(R u16 Z2454 16),(R (R Z4302 u60 60) u124 124),Z962⟩,⟨(R u88 (R Z1252 u72 72) 88),(R Z2679 u124 124),(R Z5347 u112 112),(R u88 (R Z1252 u72 72) 88)⟩⟩,⟨⟨(R u65 Z116 65),(R u29 Z1568 29),(R (R (R Z3315 u112 112) u124 124) u127 127),(R Z7545 u104 104)⟩,⟨(R Z537 u12 12),Z1930,Z3758,(R Z537 u12 12)⟩,⟨Z1023,(R u113 Z2515 113),(R Z4704 u112 112),Z1023⟩,⟨Z1354,Z2775,(R (R (R Z5500 u60 60) u112 112) u124 124),Z1354⟩⟩,⟨⟨(R u76 Z182 76),Z1735,Z3427,(R Z7797 u104 104)⟩,⟨(R u45 (R u29 Z634 29) 45),Z2150,Z3823,(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1121 u24 24),(R u113 Z2555 113),(R Z5133 u112 112),(R Z1121 u24 24)⟩,⟨Z1396,(R u88 Z2870 88),(R Z5675 u112 112),Z1396⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u29 Z1470 29),(R (R Z3047 u124 124) u127 127),(R Z6798 u104 104)⟩,⟨(R u8 Z308 8),Z1826,Z3575,(R u8 Z308 8)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z2267 u12 12) u60 60),Z3882,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1182 88),(R u113 Z2616 113),(R (R Z5280 u79 79) u112 112),(R u88 Z1182 88)⟩⟩,⟨⟨Z88,(R u93 Z1530 93),(R Z3234 u47 47),(R Z7493 u104 104)⟩,⟨Z478,Z1853,Z3649,Z478⟩,⟨Z984,(R u49 Z2492 49),(R Z4532 u107 107),Z984⟩,⟨(R u93 Z1292 93),(R u113 Z2714 113),(R (R Z5379 u60 60) u124 124),(R u93 Z1292 93)⟩⟩,⟨⟨(R u65 Z126 65),(R u93 Z1590 93),Z3319,(R Z7597 u104 104)⟩,⟨(R u76 Z593 76),(R (R (R Z1971 u101 101) u104 104) u110 110),Z3765,(R u76 Z593 76)⟩,⟨(R u88 Z1034 88),Z2522,(R Z4720 u127 127),(R u88 Z1034 88)⟩,⟨Z1368,Z2786,(R Z5545 u107 107),Z1368⟩⟩,⟨⟨(R u1 Z206 1),Z1762,Z3463,(R u1 Z206 1)⟩,⟨(R u16 Z684 16),Z2159,Z3827,(R u16 Z684 16)⟩,⟨(R u88 Z1135 88),(R u49 Z2577 49),(R (R Z5203 u79 79) u112 112),(R u88 Z1135 88)⟩,⟨Z1404,Z2893,(R (R (R Z5706 u60 60) u124 124) u127 127),Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1411,Z2946,(R (R (R Z5808 u60 60) u112 112) u124 124)⟩,⟨Z247,Z1789,Z3503,Z247⟩,⟨(R (R (R Z721 u77 77) u80 80) u110 110),(R (R Z2184 u105 105) u110 110),Z3861,(R (R (R Z721 u77 77) u80 80) u110 110)⟩,⟨Z1167,(R u49 Z2589 49),(R (R (R Z5232 u60 60) u79 79) u124 124),Z1167⟩⟩,⟨⟨(R u1 Z39 1),(R u93 Z1485 93),(R u45 (R u29 Z3121 29) 45),Z6849⟩,⟨(R u16 (R u8 Z355 8) 16),Z1831,Z3591,(R u16 (R u8 Z355 8) 16)⟩,⟨Z930,(R u45 Z2330 45),(R Z4196 u79 79),Z930⟩,⟨(R u88 Z1234 88),Z2651,(R (R (R (R Z5304 u60 60) u79 79) u112 112) u124 124),(R u88 Z1234 88)⟩⟩,⟨⟨(R u1 Z99 1),(R u93 Z1535 93),Z3267,(R Z7531 u104 104)⟩,⟨(R u76 Z498 76),Z1864,Z3726,(R u76 Z498 76)⟩,⟨Z997,(R u113 Z2506 113),Z4608,Z997⟩,⟨Z1323,Z2749,(R (R Z5411 u112 112) u127 127),Z1323⟩⟩,⟨⟨Z139,(R u88 Z1647 88),Z3359,Z7735⟩,⟨(R u76 Z605 76),(R u8 Z2045 8),Z3794,(R u76 Z605 76)⟩,⟨(R u93 Z1076 93),(R u49 Z2528 49),(R (R Z5067 u79 79) u107 107),(R u93 Z1076 93)⟩,⟨Z1380,(R u103 Z2823 103),(R (R Z5580 u112 112) u127 127),Z1380⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R (R Z1439 u12 12) u60 60),(R Z2995 u124 124),(R (R (R (R Z5854 u60 60) u107 107) u112 112) u124 124)⟩,⟨Z282,Z1819,Z3528,Z282⟩,⟨(R u16 (R u8 Z779 8) 16),Z2197,Z3874,(R u16 (R u8 Z779 8) 16)⟩,⟨(R Z1172 u24 24),(R u113 Z2603 113),(R (R Z5246 u79 79) u127 127),(R Z1172 u24 24)⟩⟩,⟨⟨(R u65 Z63 65),(R u29 Z1505 29),Z3182,(R Z7015 u104 104)⟩,⟨(R (R u8 Z376 8) u24 24),Z1835,Z3633,(R (R u8 Z376 8) u24 24)⟩,⟨Z941,(R u45 Z2335 45),(R Z4228 u79 79),Z941⟩,⟨(R u88 Z1245 88),(R Z2675 u124 124),(R (R (R Z5310 u60 60) u79 79) u124 124),(R u88 Z1245 88)⟩⟩,⟨⟨(R u1 Z103 1),(R u29 Z1565 29),Z3305,(R Z7542 u104 104)⟩,⟨(R Z533 u12 12),(R Z1869 u104 104),Z3735,(R Z533 u12 12)⟩,⟨(R u88 Z1020 88),(R u113 Z2512 113),(R Z4696 u112 112),(R u88 Z1020 88)⟩,⟨Z1343,Z2757,(R Z5476 u112 112),Z1343⟩⟩,⟨⟨(R Z165 u12 12),(R u49 (R u1 Z1675 1) 49),Z3413,(R Z7769 u104 104)⟩,⟨(R (R u76 Z612 76) u80 80),(R u8 Z2050 8),Z3813,(R (R u76 Z612 76) u80 80)⟩,⟨(R Z1117 u24 24),(R u113 Z2551 113),(R Z5097 u112 112),(R Z1117 u24 24)⟩,⟨Z1393,Z2845,(R (R Z5635 u60 60) u124 124),Z1393⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u76 Z1456 76),(R Z3020 u60 60),(R (R (R (R Z5867 u60 60) u112 112) u124 124) u127 127)⟩,⟨(R Z296 u72 72),Z1823,Z3540,(R Z296 u72 72)⟩,⟨(R u16 (R u8 Z792 8) 16),Z2243,Z3878,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u88 Z1179 88),(R u113 Z2613 113),(R (R (R Z5265 u60 60) u79 79) u124 124),(R u88 Z1179 88)⟩⟩,⟨⟨(R u65 Z68 65),(R u93 Z1527 93),(R (R Z3208 u110 110) u125 125),(R Z7207 u104 104)⟩,⟨(R u65 Z440 65),Z1847,Z3642,(R u65 Z440 65)⟩,⟨Z979,(R Z2456 u47 47),Z4380,Z979⟩,⟨(R u88 (R Z1253 u72 72) 88),(R Z2680 u124 124),(R Z5358 u112 112),(R u88 (R Z1253 u72 72) 88)⟩⟩,⟨⟨(R u65 Z117 65),(R u29 Z1569 29),(R (R Z3316 u112 112) u124 124),Z7564⟩,⟨(R u76 Z541 76),Z1934,Z3759,(R u76 Z541 76)⟩,⟨Z1025,(R u113 Z2516 113),(R (R Z4708 u112 112) u127 127),Z1025⟩,⟨Z1357,Z2781,(R Z5501 u112 112),Z1357⟩⟩,⟨⟨(R u76 Z187 76),Z1736,Z3430,(R Z7811 u104 104)⟩,⟨Z671,Z2151,Z3824,Z671⟩,⟨(R u88 Z1124 88),(R u113 Z2556 113),(R (R Z5154 u60 60) u124 124),(R u88 Z1124 88)⟩,⟨Z1400,(R u88 Z2873 88),(R (R (R Z5699 u60 60) u112 112) u124 124),Z1400⟩⟩⟩,⟨⟨⟨Z35,(R u29 Z1473 29),(R (R (R Z3048 u107 107) u124 124) u127 127),Z6839⟩,⟨(R Z326 u39 39),Z1827,Z3581,(R Z326 u39 39)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z2268 u12 12) u60 60),Z3884,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 Z1184 88),(R u113 Z2617 113),(R Z5281 u79 79),(R u88 Z1184 88)⟩⟩,⟨⟨(R u1 Z89 1),(R u93 Z1531 93),(R Z3235 u47 47),Z7500⟩,⟨(R Z481 u12 12),Z1854,Z3651,(R Z481 u12 12)⟩,⟨Z985,(R u49 Z2493 49),(R (R Z4544 u60 60) u124 124),Z985⟩,⟨(R u93 Z1293 93),(R (R Z2731 u101 101) u125 125),(R Z5385 u112 112),(R u93 Z1293 93)⟩⟩,⟨⟨(R u65 Z127 65),Z1606,Z3326,Z7726⟩,⟨(R u76 Z594 76),(R (R (R Z1972 u101 101) u104 104) u110 110),Z3767,(R u76 Z594 76)⟩,⟨Z1035,(R u49 Z2523 49),(R (R Z4724 u60 60) u124 124),Z1035⟩,⟨Z1369,Z2787,(R Z5554 u112 112),Z1369⟩⟩,⟨⟨(R u1 Z207 1),Z1763,Z3464,(R u1 Z207 1)⟩,⟨Z714,Z2161,Z3830,Z714⟩,⟨(R u88 Z1136 88),(R u49 Z2578 49),(R (R (R Z5205 u60 60) u79 79) u124 124),(R u88 Z1136 88)⟩,⟨Z1406,(R u49 Z2895 49),(R (R (R Z5744 u60 60) u112 112) u124 124),Z1406⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1415,Z2965,(R Z5809 u112 112)⟩,⟨(R u8 Z250 8),(R Z1791 u39 39),Z3505,(R u8 Z250 8)⟩,⟨(R (R Z722 u77 77) u110 110),(R Z2186 u105 105),Z3866,(R (R Z722 u77 77) u110 110)⟩,⟨(R Z1169 u24 24),(R u49 Z2590 49),(R (R Z5242 u79 79) u112 112),(R Z1169 u24 24)⟩⟩,⟨⟨(R u1 Z42 1),(R u93 Z1489 93),Z3158,(R Z6856 u104 104)⟩,⟨(R u16 (R u8 Z358 8) 16),Z1832,Z3595,(R u16 (R u8 Z358 8) 16)⟩,⟨Z931,(R u45 Z2331 45),(R Z4200 u79 79),Z931⟩,⟨(R u88 Z1236 88),(R Z2652 u60 60),(R (R Z5305 u79 79) u112 112),(R u88 Z1236 88)⟩⟩,⟨⟨(R u1 Z100 1),(R u93 Z1536 93),Z3272,(R Z7539 u104 104)⟩,⟨Z504,(R Z1865 u104 104),Z3729,Z504⟩,⟨Z998,(R u113 Z2508 113),(R (R Z4612 u60 60) u124 124),Z998⟩,⟨Z1328,Z2750,(R Z5426 u112 112),Z1328⟩⟩,⟨⟨Z141,(R u88 Z1650 88),Z3382,(R Z7741 u104 104)⟩,⟨(R u76 Z606 76),(R u8 Z2046 8),Z3797,(R u76 Z606 76)⟩,⟨(R u93 Z1083 93),(R u49 Z2530 49),(R (R (R Z5070 u60 60) u79 79) u124 124),(R u93 Z1083 93)⟩,⟨Z1381,(R Z2835 u127 127),Z5591,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u76 Z1442 76),(R Z2996 u124 124),(R (R (R Z5863 u60 60) u112 112) u124 124)⟩,⟨Z291,Z1820,Z3530,Z291⟩,⟨(R u16 Z781 16),Z2198,Z3875,(R u16 Z781 16)⟩,⟨(R Z1173 u24 24),(R u113 Z2604 113),(R (R Z5253 u79 79) u112 112),(R Z1173 u24 24)⟩⟩,⟨⟨(R u65 Z65 65),(R u29 Z1507 29),Z3195,Z7066⟩,⟨Z406,Z1836,Z3635,Z406⟩,⟨Z959,(R u45 Z2337 45),(R (R Z4232 u79 79) u107 107),Z959⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z2676 u124 124),(R (R (R (R Z5311 u60 60) u79 79) u124 124) u127 127),(R u88 (R Z1248 u72 72) 88)⟩⟩,⟨⟨(R u1 Z104 1),(R u29 Z1566 29),(R (R (R Z3311 u112 112) u124 124) u127 127),(R Z7543 u104 104)⟩,⟨(R Z534 u12 12),(R Z1870 u104 104),Z3739,(R Z534 u12 12)⟩,⟨(R u88 Z1021 88),(R u113 Z2513 113),(R (R (R Z4698 u60 60) u112 112) u124 124),(R u88 Z1021 88)⟩,⟨Z1346,Z2768,(R Z5489 u112 112),Z1346⟩⟩,⟨⟨(R u76 Z175 76),(R u113 (R u65 Z1695 65) 113),Z3417,(R Z7770 u104 104)⟩,⟨(R (R u76 Z616 76) u80 80),(R u45 Z2084 45),Z3816,(R (R u76 Z616 76) u80 80)⟩,⟨(R Z1118 u24 24),(R u113 Z2553 113),(R Z5110 u112 112),(R Z1118 u24 24)⟩,⟨Z1394,(R Z2864 u24 24),(R (R (R Z5644 u60 60) u112 112) u124 124),Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1461 u124 124),(R Z3023 u60 60),(R Z6369 u104 104)⟩,⟨(R Z297 u72 72),Z1824,Z3564,(R Z297 u72 72)⟩,⟨(R u16 (R u8 Z797 8) 16),(R Z2264 u12 12),Z3880,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u88 Z1180 88),(R u113 Z2614 113),(R (R (R Z5274 u60 60) u79 79) u124 124),(R u88 Z1180 88)⟩⟩,⟨⟨(R u65 Z69 65),(R u93 Z1528 93),(R (R Z3209 u110 110) u125 125),(R Z7312 u104 104)⟩,⟨(R u65 Z446 65),Z1848,Z3644,(R u65 Z446 65)⟩,⟨Z980,(R u49 Z2490 49),(R (R Z4412 u60 60) u124 124),Z980⟩,⟨Z1254,(R u49 Z2682 49),(R Z5368 u112 112),Z1254⟩⟩,⟨⟨(R u65 Z118 65),(R u93 Z1580 93),Z3317,Z7565⟩,⟨(R u76 Z546 76),Z1943,Z3762,(R u76 Z546 76)⟩,⟨(R u88 Z1032 88),(R u113 Z2518 113),(R (R Z4712 u60 60) u124 124),(R u88 Z1032 88)⟩,⟨Z1359,Z2782,(R Z5516 u112 112),Z1359⟩⟩,⟨⟨(R Z190 u72 72),Z1760,Z3460,Z7847⟩,⟨(R u16 Z682 16),Z2152,Z3825,(R u16 Z682 16)⟩,⟨Z1131,(R u113 Z2557 113),(R (R Z5178 u107 107) u112 112),Z1131⟩,⟨Z1401,(R u88 Z2879 88),(R Z5700 u112 112),Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u29 Z1474 29),(R (R Z3049 u107 107) u124 124),(R Z6840 u104 104)⟩,⟨(R u103 Z345 103),Z1828,Z3585,(R u103 Z345 103)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u76 Z2283 76),Z3885,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1200,Z2628,(R (R (R Z5282 u60 60) u79 79) u124 124),Z1200⟩⟩,⟨⟨(R u1 Z90 1),(R u93 Z1532 93),(R Z3237 u47 47),(R Z7514 u104 104)⟩,⟨(R Z483 u12 12),Z1858,Z3708,(R Z483 u12 12)⟩,⟨Z986,(R u49 Z2494 49),Z4576,Z986⟩,⟨Z1304,Z2734,(R (R (R Z5405 u60 60) u107 107) u124 124),Z1304⟩⟩,⟨⟨(R u65 Z128 65),(R u16 Z1625 16),Z3351,Z7729⟩,⟨(R u76 Z599 76),(R u111 (R u103 Z2021 103) 111),Z3769,(R u76 Z599 76)⟩,⟨Z1039,(R u49 Z2524 49),(R (R (R Z4728 u60 60) u124 124) u127 127),Z1039⟩,⟨Z1370,Z2796,(R Z5567 u112 112),Z1370⟩⟩,⟨⟨(R u65 Z221 65),(R Z1786 u39 39),Z3465,(R u65 Z221 65)⟩,⟨(R (R Z718 u77 77) u80 80),Z2176,Z3854,(R (R Z718 u77 77) u80 80)⟩,⟨(R u88 Z1137 88),(R u49 Z2579 49),(R (R Z5217 u79 79) u112 112),(R u88 Z1137 88)⟩,⟨Z1407,(R u113 Z2921 113),(R (R (R Z5776 u60 60) u107 107) u124 124),Z1407⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13139 ok13139)
