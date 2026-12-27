import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s24746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954875284275494988) (lf 57349) (lf 57349)) (node (lf 35737416605737) (lf 8265105214304626065460) (lf 35737416605737) (lf 35737416605737)) (node (lf 1827019) (lf 140748629696550) (lf 1827019) (lf 1827019)) (lf 210015244697662)) (node (node (lf 1543675923) (lf 9298077833243826683932) (lf 1543675923) (lf 1543675923)) (node (lf 1466523) (lf 9298122895628379537484) (lf 1466523) (lf 1466523)) (node (lf 15906709733) (lf 1130534363923857512) (lf 15906709733) (lf 15906709733)) (lf 3457325)) (node (node (lf 12684861589) (lf 1080959579355201576) (lf 12684861589) (lf 12684861589)) (node (lf 117111747289221) (lf 91269867290636) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507057873069) (lf 1071975465952673800) (lf 132507057873069) (lf 132507057873069)) (lf 3359103)) (node (node (lf 22542605918217) (lf 963864884029276204) (lf 22542605918217) (lf 22542605918217)) (node (lf 16309215443) (lf 1130537656821645332) (lf 16309215443) (lf 16309215443)) (node (lf 16980549845) (lf 1098969576328527910) (lf 16980549845) (lf 16980549845)) (lf 900814494413422636))) (node (node (node (lf 1204363) (lf 1080950782456741916) (lf 1204363) (lf 1204363)) (node (lf 7852171301) (lf 8265060179407863906358) (lf 7852171301) (lf 7852171301)) (node (lf 1024077) (lf 135250333057072) (lf 1024077) (lf 1024077)) (lf 17249067201)) (node (node (lf 117108525670547) (lf 6346436652957855711262) (lf 117108525670547) (lf 117108525670547)) (node (lf 16980123837) (lf 1144046260975550548) (lf 16980123837) (lf 16980123837)) (node (lf 7986864231) (lf 1108016360619688046) (lf 7986864231) (lf 7986864231)) (lf 3178821)) (node (node (lf 123158188507292) (lf 1080969474959999016) (lf 123158188507292) (lf 123158188507292)) (node (lf 963880284776317062) (lf 138005084798988) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9298240007368015970476) (lf 1071939182068416526) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 107212853329948)) (node (node (lf 57727649128457) (lf 8265006131814288850990) (lf 57727649128457) (lf 57727649128457)) (node (lf 134704470204565) (lf 1062934734277804054) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798732086116386390070) (lf 1044953867785797680) (lf 13798732086116386390070) (lf 13798732086116386390070)) (lf 819750800632234030))) (node (node (node (lf 11074183301) (lf 7379481341585722294300) (lf 11074183301) (lf 11074183301)) (node (lf 65424633258023) (lf 1008911876090347584) (lf 65424633258023) (lf 65424633258023)) (node (lf 17248821465) (lf 1107993270875504708) (lf 17248821465) (lf 17248821465)) (lf 3482023)) (node (node (lf 5838725143) (lf 7379517371482252951582) (lf 5838725143) (lf 5838725143)) (node (lf 8523341855) (lf 90170355646472) (lf 8523341855) (lf 8523341855)) (node (lf 1908841) (lf 140747554865160) (lf 1908841) (lf 1908841)) (lf 3277145)) (node (node (lf 125906229469349) (lf 9298113868637915480104) (lf 125906229469349) (lf 125906229469349)) (node (lf 119310502125765) (lf 118757658394638) (lf 119310502125765) (lf 119310502125765)) (node (lf 1144046262788374702) (lf 8781623037976501747732) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 783718697226534947)) (node (node (lf 1417261) (lf 7896161322331974303790) (lf 1417261) (lf 1417261)) (node (lf 135804250415255) (lf 972867689868099620) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310192311) (lf 1153040265016705092) (lf 140204310192311) (lf 140204310192311)) (lf 864790095440904244))) (node (node (node (lf 13356032135) (lf 1080963976596471836) (lf 13356032135) (lf 13356032135)) (node (lf 4362510377) (lf 1080987069293789256) (lf 4362510377) (lf 4362510377)) (node (lf 1990891) (lf 140750777180230) (lf 1990891) (lf 1990891)) (lf 3440927)) (node (node (lf 963870386419851398) (lf 1080987066475216926) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 565315) (lf 130852286480392) (lf 565315) (lf 565315)) (node (lf 132506789159081) (lf 130849266073608) (lf 132506789159081) (lf 132506789159081)) (lf 3309933)) (node (node (lf 127005338443943) (lf 8264952087519248678956) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906480325) (lf 747682760227078164) (lf 15906480325) (lf 15906480325)) (node (lf 16577896691) (lf 972867685371478052) (lf 16577896691) (lf 16577896691)) (lf 1008898686447255592)) (node (node (lf 61026184060943) (lf 7822320306140008218676) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510288983) (lf 882796796832153638) (lf 6510288983) (lf 6510288983)) (node (lf 140753999036632) (lf 9076861061328427384936) (lf 140753999036632) (lf 140753999036632)) (lf 1135007172595253302)))) (node (node (node (node (lf 286727) (lf 1008922877850550356) (lf 286727) (lf 286727)) (node (lf 1369129474381414440) (lf 1135039059573309492) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 2056403) (lf 108862053597232) (lf 2056403) (lf 2056403)) (lf 141304358887647)) (node (node (lf 14161191059) (lf 1134992876326469660) (lf 14161191059) (lf 14161191059)) (node (lf 2056347) (lf 1135039061183922252) (lf 2056347) (lf 2056347)) (node (lf 16443613413) (lf 1130538761970434152) (lf 16443613413) (lf 16443613413)) (lf 3211569)) (node (node (lf 157234323775510) (lf 7896017203845363302440) (lf 157234323775510) (lf 157234323775510)) (node (lf 8412634141899923931268) (lf 107762541953036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104396091621) (lf 140753058463752) (lf 139104396091621) (lf 139104396091621)) (lf 756694358065217564)) (node (node (lf 57727649128487) (lf 1080981569856520236) (lf 57727649128487) (lf 57727649128487)) (node (lf 64327403610181) (lf 738675561106538518) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443416757) (lf 7969885243834116915238) (lf 16443416757) (lf 16443416757)) (lf 94568939372588))) (node (node (node (lf 7158066364012550996100) (lf 7084306414808068325404) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915996881045) (lf 9298113876334496874550) (lf 103915996881045) (lf 103915996881045)) (node (lf 17114603743) (lf 891820488761327684) (lf 17114603743) (lf 17114603743)) (lf 17249050817)) (node (node (lf 117110136348821) (lf 8264898036627138740254) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992669) (lf 1135039061855010902) (lf 12684992669) (lf 12684992669)) (node (lf 7986798631) (lf 140754334679156) (lf 7986798631) (lf 7986798631)) (lf 3293509)) (node (node (lf 1368227) (lf 7896107275837910876200) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 17181925388) (lf 1646665) (lf 1646665)) (node (lf 69826438291503) (lf 17180262414) (lf 69826438291503) (lf 69826438291503)) (lf 131952335355932)) (node (node (lf 127554691580068) (lf 7822320302841473335342) (lf 127554691580068) (lf 127554691580068)) (node (lf 1098995421161226388) (lf 1130537656955863062) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880279) (lf 140753058463792) (lf 16577880279) (lf 16577880279)) (lf 900815587817930787))) (node (node (node (lf 1105927) (lf 8264925057125391384604) (lf 1105927) (lf 1105927)) (node (lf 855784546461073558) (lf 9298113881832055013440) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 843843) (lf 972886381565771846) (lf 843843) (lf 843843)) (lf 3227913)) (node (node (lf 47832447049751) (lf 8265006123018195828766) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114341567) (lf 10402267144) (lf 17114341567) (lf 17114341567)) (node (lf 13282128667113555558440) (lf 1044925280483049480) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539297)) (node (node (lf 125906229436549) (lf 9298167911833444024360) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107668906183) (lf 138004547862542) (lf 128107668906183) (lf 128107668906183)) (node (lf 141303419363565) (lf 8781397859094644441110) (lf 141303419363565) (lf 141303419363565)) (lf 810740302842593320)) (node (node (lf 59926403915789) (lf 1080981569990737966) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804653068439) (lf 1062939682415673380) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577896665) (lf 8707836089169320017990) (lf 16577896665) (lf 16577896665)) (lf 1008913530995081268))) (node (node (node (lf 1006739467) (lf 8265006121918684200988) (lf 1006739467) (lf 1006739467)) (node (lf 1405158271735988264) (lf 1144046260170244168) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1990819) (lf 1062968269717995608) (lf 1990819) (lf 1990819)) (lf 3195173)) (node (node (lf 188425) (lf 6641602578033813061672) (lf 188425) (lf 188425)) (node (lf 1663171) (lf 135250333057032) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 972885277557686280) (lf 7449976939) (lf 7449976939)) (lf 3195253)) (node (node (lf 100617059360903) (lf 7896026213243641315372) (lf 100617059360903) (lf 100617059360903)) (node (lf 183623744012302) (lf 1130511268542185492) (lf 183623744012302) (lf 183623744012302)) (node (lf 2007157) (lf 7305793448880598712356) (lf 2007157) (lf 2007157)) (lf 131954482937896)) (node (node (lf 91277957943850287122169870) (lf 9298059832039456702516) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5973385289) (lf 972868789379727398) (lf 5973385289) (lf 5973385289)) (lf 2056435) (lf 918841539252813888)))) (node (node (node (node (lf 1138821) (lf 1135030264486920288) (lf 1138821) (lf 1138821)) (node (lf 12282405043) (lf 8265006136212335362102) (lf 12282405043) (lf 12282405043)) (node (lf 1126021966727823514) (lf 127553751547952) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 9445881521099197104318)) (node (node (lf 1220629) (lf 1080981568782778396) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 1135023662652096590) (lf 8389140541) (lf 8389140541)) (node (lf 16443547813) (lf 1130534364192292972) (lf 16443547813) (lf 16443547813)) (lf 3359035)) (node (node (lf 1302685) (lf 7084369471799921393704) (lf 1302685) (lf 1302685)) (node (lf 47834058006599) (lf 138003205521420) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507057627309) (lf 972859988789870604) (lf 132507057627309) (lf 132507057627309)) (lf 878297595318222876)) (node (node (lf 3288670245) (lf 1144046258291195948) (lf 3288670245) (lf 3288670245)) (node (lf 64327135043605) (lf 137998776008726) (lf 64327135043605) (lf 64327135043605)) (node (lf 134705544077493) (lf 9076861025044543668262) (lf 134705544077493) (lf 134705544077493)) (lf 1008900885470511148))) (node (node (node (lf 2483101701) (lf 8264898035527627112476) (lf 2483101701) (lf 2483101701)) (node (lf 1098981675319574676) (lf 900825483825446976) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1144037465621446814) (lf 1044942876092203076) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3162371)) (node (node (lf 954862087519248530) (lf 1080958479172468766) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362592303) (lf 10401972232) (lf 4362592303) (lf 4362592303)) (node (lf 15638257863) (lf 675621309442588680) (lf 15638257863) (lf 15638257863)) (lf 3227975)) (node (node (lf 88253503491431971867082756) (lf 9371846801737359360040) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57730333745223) (lf 137999715434510) (lf 57730333745223) (lf 57730333745223)) (node (lf 140203907735783) (lf 6124994653782087483412) (lf 140203907735783) (lf 140203907735783)) (lf 756694358199435294)) (node (node (lf 15570641060) (lf 918829986730311726) (lf 15570641060) (lf 15570641060)) (node (lf 48934106488855) (lf 747687708499165220) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783927) (lf 7969885260326791331908) (lf 17114783927) (lf 17114783927)) (lf 918841538044854318))) (node (node (node (lf 4764803079) (lf 7527082315773431414812) (lf 4764803079) (lf 4764803079)) (node (lf 1107989974220062870) (lf 9298167925027583557696) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1925349) (lf 1062958374113345606) (lf 1925349) (lf 1925349)) (lf 3195149)) (node (node (lf 100615985488007) (lf 8265042151815214858270) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819226783) (lf 108862053597192) (lf 12819226783) (lf 12819226783)) (node (lf 15638257865) (lf 1044926379994693640) (lf 15638257865) (lf 15638257865)) (lf 3178857)) (node (node (lf 8412526040113556504708) (lf 6641611587432091074604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638143177) (lf 138005084798990) (lf 15638143177) (lf 15638143177)) (node (lf 17248952559) (lf 7969885235038023893014) (lf 17248952559) (lf 17248952559)) (lf 900812289282998307)) (node (node (lf 1062952877763674276) (lf 7379517383576880857140) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9076798002144061571222) (lf 1098968479434702884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248985321) (lf 8707908146763358076998) (lf 17248985321) (lf 17248985321)) (lf 1144013272338382900))) (node (node (node (lf 9887652997285959254020) (lf 900805692616146972) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1548459) (lf 1135019264605536332) (lf 1548459) (lf 1548459)) (node (lf 7852597349) (lf 1130537661385048152) (lf 7852597349) (lf 7852597349)) (lf 3326245)) (node (node (lf 5972860937) (lf 1080958479843557416) (lf 5972860937) (lf 5972860937)) (node (lf 97926681115943860034904130) (lf 10401988620) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040943819) (lf 972886377069330440) (lf 16040943819) (lf 16040943819)) (lf 3252619)) (node (node (lf 6715398561535624495238) (lf 8265042159511796252716) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1974477) (lf 1130522263658627092) (lf 1974477) (lf 1974477)) (node (lf 13724904574675183108148) (lf 8707836070477622345764) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 783720896249823267)) (node (node (lf 104465350082726) (lf 8265060178308352278580) (lf 104465350082726) (lf 104465350082726)) (node (lf 119311441764553) (lf 1062940781927301158) (lf 119311441764553) (lf 119311441764553)) (lf 141304224719085) (lf 1135012670153392192)))) (node (node (node (node (lf 1138823) (lf 6641539521041959993372) (lf 1138823) (lf 1138823)) (node (lf 16308953267) (lf 9371846809433940754486) (lf 16308953267) (lf 16308953267)) (node (lf 794653) (lf 130852286480432) (lf 794653) (lf 794653)) (lf 141304359002337)) (node (node (lf 5704491029) (lf 9371954881531346681884) (lf 5704491029) (lf 5704491029)) (node (lf 8389107741) (lf 8265105231896812109908) (lf 8389107741) (lf 8389107741)) (node (lf 7449944167) (lf 1130538762238869612) (lf 7449944167) (lf 7449944167)) (lf 3375425)) (node (node (lf 1843359) (lf 1080963977401778216) (lf 1843359) (lf 1843359)) (node (lf 98531217821735768159698950) (lf 138004547862540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127393965) (lf 1108015258624950284) (lf 139104127393965) (lf 139104127393965)) (lf 864780749122306076)) (node (node (lf 7046766629) (lf 8264952088618760306734) (lf 7046766629) (lf 7046766629)) (node (lf 117112149942421) (lf 972862741730230294) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975260727) (lf 1044942872669356080) (lf 69826975260727) (lf 69826975260727)) (lf 131954482970668))) (node (node (node (lf 4630618117) (lf 8264916049926136627228) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 7896125303430559924288) (lf 1499191) (lf 1499191)) (node (lf 17248821471) (lf 1071964473856475204) (lf 17248821471) (lf 17248821471)) (lf 3293443)) (node (node (lf 1237015) (lf 8264952079822667284510) (lf 1237015) (lf 1237015)) (node (lf 4228309023) (lf 85222083428360) (lf 4228309023) (lf 4228309023)) (node (lf 16040911015) (lf 140747420631048) (lf 16040911015) (lf 16040911015)) (lf 3359063)) (node (node (lf 99517413531813) (lf 1008898681950814248) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166948361) (lf 16844718094) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203773452463) (lf 972858889278455828) (lf 140203773452463) (lf 140203773452463)) (lf 900806791724818462)) (node (node (lf 15772000427) (lf 9298077843139431333934) (lf 15772000427) (lf 15772000427)) (node (lf 119311441748167) (lf 882795697320525860) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310421719) (lf 1153030369411907652) (lf 140204310421719) (lf 140204310421719)) (lf 131953072652323))) (node (node (node (lf 4764917767) (lf 9297969746852769595420) (lf 4764917767) (lf 4764917767)) (node (lf 450613) (lf 1008916274136858696) (lf 450613) (lf 450613)) (node (lf 1925351) (lf 1098987171132375110) (lf 1925351) (lf 1925351)) (lf 3293455)) (node (node (lf 819742003734659206) (lf 9298077834343338311710) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187619047702576) (lf 127553751547912) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241481) (lf 107756703318024) (lf 15638241481) (lf 15638241481)) (lf 3309929)) (node (node (lf 88859811120682653817520134) (lf 1080959579623637036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053954476615417994) (lf 698140415546802196) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17248952553) (lf 747687701318516772) (lf 17248952553) (lf 17248952553)) (lf 92369916117032)) (node (node (lf 129754989961380) (lf 7379562419573154644020) (lf 129754989961380) (lf 129754989961380)) (node (lf 1777753) (lf 140748495478820) (lf 1777753) (lf 1777753)) (node (lf 1153056760913527000) (lf 1153049062452035672) (lf 1153056760913527000) (lf 1153056760913527000)) (lf 1008906383028650038))) (node (node (node (lf 25840603750407) (lf 918820091125661724) (lf 25840603750407) (lf 25840603750407)) (node (lf 1564843) (lf 9298113888429124780108) (lf 1564843) (lf 1564843)) (node (lf 7315693605) (lf 140754334449752) (lf 7315693605) (lf 7315693605)) (lf 3260711)) (node (node (lf 1302683) (lf 7379481348182792060968) (lf 1302683) (lf 1302683)) (node (lf 97926681115943859833552900) (lf 85222217662476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68726792478797) (lf 1098987168514752520) (lf 68726792478797) (lf 68726792478797)) (lf 3449251)) (node (node (lf 8486322024707295297670) (lf 8265060173910305767468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131956429390024) (lf 1130533258775068692) (lf 131956429390024) (lf 131956429390024)) (node (lf 16443662517) (lf 1153051257985663012) (lf 16443662517) (lf 16443662517)) (lf 810742501865848876)) (node (node (lf 130854635823270) (lf 131953475567668) (lf 130854635823270) (lf 130854635823270)) (node (lf 15101272277) (lf 1098969578946330662) (lf 15101272277) (lf 15101272277)) (lf 1153060609606975676) (lf 131954817695779))))) (node (node (node (node (node (lf 155653) (lf 1135019269370642508) (lf 155653) (lf 155653)) (node (lf 1369121227842879528) (lf 1080987067951611956) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 2056415) (lf 140754334040102) (lf 2056415) (lf 2056415)) (lf 210015244632126)) (node (node (lf 1234013787166769171) (lf 9371864809538799108124) (lf 1234013787166769171) (lf 1234013787166769171)) (node (lf 2056371) (lf 1080987069562224716) (lf 2056371) (lf 2056371)) (node (lf 16443580645) (lf 1099005862830047336) (lf 16443580645) (lf 16443580645)) (lf 3457327)) (node (node (lf 103364630364308) (lf 6715425583125804515368) (lf 103364630364308) (lf 103364630364308)) (node (lf 125907840311429) (lf 137999849668620) (lf 125907840311429) (lf 125907840311429)) (node (lf 139104127639757) (lf 1098997064119549960) (lf 139104127639757) (lf 139104127639757)) (lf 3383707)) (node (node (lf 57727112241189) (lf 131952938696748) (lf 57727112241189) (lf 57727112241189)) (node (lf 16309182611) (lf 1130538756333289492) (lf 16309182611) (lf 16309182611)) (node (lf 16980549813) (lf 140748628820006) (lf 16980549813) (lf 16980549813)) (lf 900827139401121836))) (node (node (node (lf 1597579) (lf 9297870667660967264284) (lf 1597579) (lf 1597579)) (node (lf 7852171285) (lf 1080976072969388086) (lf 7852171285) (lf 7852171285)) (node (lf 630813) (lf 138005219033136) (lf 630813) (lf 630813)) (lf 141304358904001)) (node (node (lf 117110136283283) (lf 6420223629252828135454) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058221) (lf 9372081013107238862932) (lf 12685058221) (lf 12685058221)) (node (lf 7449927751) (lf 1130538762373087342) (lf 7449927751) (lf 7449927751)) (lf 3195205)) (node (node (lf 303139) (lf 9298023796645367906344) (lf 303139) (lf 303139)) (node (lf 1035937878814244998) (lf 135250333057036) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9298226494919463764140) (lf 972868784883023886) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 963877533110681628)) (node (node (lf 7046766601) (lf 1080969475362652206) (lf 7046766601) (lf 7046766601)) (node (lf 1098997070630109380) (lf 1130533258909286422) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13798700558169410289718) (lf 1062968266563715120) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 878301994572759086))) (node (node (node (lf 13221666949) (lf 7527055294175667142684) (lf 13221666949) (lf 13221666949)) (node (lf 65424633159703) (lf 131954280874048) (lf 65424633159703) (lf 65424633159703)) (node (lf 2105569) (lf 1130538759554515012) (lf 2105569) (lf 2105569)) (lf 3547567)) (node (node (lf 5838921751) (lf 7527091324072197799966) (lf 5838921751) (lf 5838921751)) (node (lf 12953575607) (lf 137999715434504) (lf 12953575607) (lf 12953575607)) (node (lf 1621353597059760200) (lf 747687700647411720) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3318163)) (node (node (lf 125905424130181) (lf 8265105207707556298792) (lf 125905424130181) (lf 125905424130181)) (node (lf 128106595147973) (lf 127553751547918) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144046262788341934) (lf 1153040261795479572) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 783718705078321192)) (node (node (lf 26941055082509) (lf 1080980470479093806) (lf 26941055082509) (lf 26941055082509)) (node (lf 135804116164807) (lf 1130522264732368932) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372058511608756486326) (lf 1153049061109858372) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 900827139937992756))) (node (node (node (lf 108862792450183) (lf 9297978754052024352796) (lf 108862792450183) (lf 108862792450183)) (node (lf 532533) (lf 9298167929425630068808) (lf 532533) (lf 532533)) (node (lf 1925315) (lf 140754334302278) (lf 1925315) (lf 1925315)) (lf 3473695)) (node (node (lf 1543675913) (lf 9298167906335885885470) (lf 1543675913) (lf 1543675913)) (node (lf 581699) (lf 138004682096648) (lf 581699) (lf 581699)) (node (lf 15638012073) (lf 134148203610120) (lf 15638012073) (lf 15638012073)) (lf 3285391)) (node (node (lf 100616656707719) (lf 1080962878158569516) (lf 100616656707719) (lf 100616656707719)) (node (lf 129756131049668) (lf 1130494775867523092) (lf 129756131049668) (lf 129756131049668)) (node (lf 16443662547) (lf 1044925280483147812) (lf 16443662547) (lf 16443662547)) (lf 1008913530189774888)) (node (node (lf 25841409253391) (lf 7896107282434980642868) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973401673) (lf 1130511269750145062) (lf 5973401673) (lf 5973401673)) (node (lf 140753864818904) (lf 9076870070726705397868) (lf 140753864818904) (lf 140753864818904)) (lf 1135014320695902262)))) (node (node (node (node (lf 548871) (lf 131955624009812) (lf 548871) (lf 548871)) (node (lf 1466419) (lf 1144046258828066868) (lf 1466419) (lf 1466419)) (node (lf 1728667) (lf 138001997414448) (lf 1728667) (lf 1728667)) (lf 9445881521099734106334)) (node (node (lf 12013723795) (lf 7896161312436369653788) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150015983770) (lf 1144046260438679628) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906676933) (lf 140753058881640) (lf 15906676933) (lf 15906676933)) (lf 3244337)) (node (node (lf 157234323775502) (lf 8264952085320225423400) (lf 157234323775502) (lf 157234323775502)) (node (lf 8412670170696942895236) (lf 108862053597196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507057823917) (lf 1108015258624950280) (lf 132507057823917) (lf 132507057823917)) (lf 878294296783290396)) (node (node (lf 2751782921) (lf 1080987067414741036) (lf 2751782921) (lf 2751782921)) (node (lf 48933972254741) (lf 1130493676490096662) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461525) (lf 8560181054193896308774) (lf 139104664461525) (lf 139104664461525)) (lf 107213927071788))) (node (node (node (lf 1089541) (lf 7379454319987958022172) (lf 1089541) (lf 1089541)) (node (lf 134702322458773) (lf 8265105215404137693238) (lf 134702322458773) (lf 134702322458773)) (node (lf 17114587351) (lf 1130512371275055172) (lf 17114587351) (lf 17114587351)) (lf 141304224686273)) (node (node (lf 117110136283269) (lf 1080956280149180446) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980091053) (lf 1135039062526099552) (lf 16980091053) (lf 16980091053)) (node (lf 6912794663) (lf 140754334695542) (lf 6912794663) (lf 6912794663)) (lf 3342661)) (node (node (lf 1400995) (lf 8265042157312772997160) (lf 1400995) (lf 1400995)) (node (lf 48933166964805) (lf 85222083428366) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438094895) (lf 1071975465952673806) (lf 69826438094895) (lf 69826438094895)) (lf 131954482839580)) (node (node (lf 127554691580068) (lf 7896107279136445759534) (lf 127554691580068) (lf 127554691580068)) (node (lf 1098997070629994644) (lf 1130538756467507222) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16577880247) (lf 1108015258624950320) (lf 16577880247) (lf 16577880247)) (lf 900815593925050414))) (node (node (node (lf 1006706695) (lf 1080959578549895196) (lf 1006706695) (lf 1006706695)) (node (lf 1107989974220161190) (lf 8265105220901695832128) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 843811) (lf 1130522267014070342) (lf 843811) (lf 843811)) (lf 3293449)) (node (node (lf 100615985488019) (lf 1080969474288910366) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292335) (lf 16844718088) (lf 12819292335) (lf 12819292335)) (node (lf 1621353597059530792) (lf 1098968476816801800) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3162467)) (node (node (lf 8412526040113757855906) (lf 9371954888128416448552) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14564270277) (lf 130852286480398) (lf 14564270277) (lf 14564270277)) (node (lf 16175194349) (lf 972859988790083606) (lf 16175194349) (lf 16175194349)) (lf 819747494782369827)) (node (node (lf 90673421238059478307651620) (lf 1080987067548958766) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 135804116066455) (lf 1130533259848810532) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001705) (lf 9002983994349209714758) (lf 17249001705) (lf 17249001705)) (lf 131954483036212))) (node (node (node (lf 111062084173963) (lf 1080969474154692636) (lf 111062084173963) (lf 111062084173963)) (node (lf 1414164371881738282) (lf 954875276826361932) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8929278100447367282850) (lf 1130533263338471512) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227941)) (node (node (lf 5972877321) (lf 7379472340983537303592) (lf 5972877321) (lf 5972877321)) (node (lf 1728707) (lf 138005219033096) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 1044942872669356040) (lf 16040960235) (lf 16040960235)) (lf 3277173)) (node (node (lf 127005875364007) (lf 1080969475228434476) (lf 127005875364007) (lf 127005875364007)) (node (lf 183625824460814) (lf 891797948303196180) (lf 183625824460814) (lf 183625824460814)) (node (lf 68727329169461) (lf 7969876235535350530084) (lf 68727329169461) (lf 68727329169461)) (lf 1134999473395925027)) (node (node (lf 91277957943849737030778894) (lf 9371846808334429126708) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6510288969) (lf 1130522264866586662) (lf 6510288969) (lf 6510288969)) (lf 2056427) (lf 954868685058244672)))) (node (node (node (node (lf 1204357) (lf 138554572242979) (lf 1204357) (lf 1204357)) (node (lf 12148170899) (lf 1080969475899523126) (lf 12148170899) (lf 12148170899)) (node (lf 794709) (lf 138004279394352) (lf 794709) (lf 794709)) (lf 9408965512754617893054)) (node (node (lf 1946329107) (lf 9298122869240100470812) (lf 1946329107) (lf 1946329107)) (node (lf 4094074925) (lf 131956428505166) (lf 4094074925) (lf 4094074925)) (node (lf 15369543845) (lf 1099008061853302892) (lf 15369543845) (lf 15369543845)) (lf 3391803)) (node (node (lf 12953313437) (lf 7379517376979811090472) (lf 12953313437) (lf 12953313437)) (node (lf 98530627489893313900199942) (lf 127553751547916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104127590605) (lf 972867685371379724) (lf 139104127590605) (lf 139104127590605)) (lf 810737553593761820)) (node (node (lf 26940786647049) (lf 7379508373079091216430) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311307530437) (lf 1130511268676403222) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298262528114529304756) (lf 1153052357631524902) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 1008913530458210348))) (node (node (node (lf 4630585349) (lf 9297915703657241051164) (lf 4630585349) (lf 4630585349)) (node (lf 1098977826827436180) (lf 8265042170506912530496) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843297) (lf 1130531062973005892) (lf 1843297) (lf 1843297)) (lf 3187075)) (node (node (lf 954862087049461892) (lf 7527055295275178770462) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592287) (lf 16844423176) (lf 4362592287) (lf 4362592287)) (node (lf 15638257831) (lf 81367081844744) (lf 15638257831) (lf 15638257831)) (lf 3293511)) (node (node (lf 88255274378863047984037892) (lf 7822338313941447966760) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 91269867290638) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192058031) (lf 675621311187435540) (lf 132507192058031) (lf 132507192058031)) (lf 774708756708950046)) (node (node (lf 3154485291) (lf 7822338317239982850094) (lf 3154485291) (lf 3154485291)) (node (lf 65426780905495) (lf 1130494776941264932) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 8560181070686570725444) (lf 16577781975) (lf 16577781975)) (lf 107214061289518))) (node (node (node (lf 2617368583) (lf 810733700068573212) (lf 2617368583) (lf 2617368583)) (node (lf 9076653868811560468630) (lf 9371954901322555981888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 1130533262130511942) (lf 1990885) (lf 1990885)) (lf 3244301)) (node (node (lf 118208171532423) (lf 7822338308443889827870) (lf 118208171532423) (lf 118208171532423)) (node (lf 17114325167) (lf 138001997414408) (lf 17114325167) (lf 17114325167)) (node (lf 15638257833) (lf 1071947978161569800) (lf 15638257833) (lf 15638257833)) (lf 3211625)) (node (node (lf 1368103) (lf 7527055302971760164908) (lf 1368103) (lf 1368103)) (node (lf 1044953874296258756) (lf 138005219033102) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 141303419347177) (lf 8781623039076013375510) (lf 141303419347177) (lf 141303419347177)) (lf 900812295390167080)) (node (node (lf 129753983303844) (lf 7527091336166825705524) (lf 129753983303844) (lf 129753983303844)) (node (lf 9076770979996205891734) (lf 1130537657895387172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248985305) (lf 1153049061244076102) (lf 17248985305) (lf 17248985305)) (lf 864791194952532022))) (node (node (node (lf 9887797112474035109892) (lf 7896107269240841109532) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1548443) (lf 7896161338824648720460) (lf 1548443) (lf 1548443)) (node (lf 7047258181) (lf 1108004265991782488) (lf 7047258181) (lf 7047258181)) (lf 3162407)) (node (node (lf 729109) (lf 6641611585233067819048) (lf 729109) (lf 729109)) (node (lf 97926090784102505085681668) (lf 16844439564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040943787) (lf 1044943972181000200) (lf 16040943787) (lf 16040943787)) (lf 3277175)) (node (node (lf 8486322024707362447522) (lf 1080973873275011116) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1843401) (lf 1044920335634071572) (lf 1843401) (lf 1843401)) (node (lf 112434676543674628493180980) (lf 1153040262869221412) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 783720904101576748)) (node (node (lf 1071961176664260774) (lf 1080976072835170356) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564384981) (lf 1130533259983028262) (lf 14564384981) (lf 14564384981)) (lf 141304224719037) (lf 954873085252239432)))) (node (node (node (node (lf 1204359) (lf 7084261378811794538524) (lf 1204359) (lf 1204359)) (node (lf 16308920467) (lf 918834384776822838) (lf 16308920467) (lf 16308920467)) (node (lf 696397) (lf 138004682096688) (lf 696397) (lf 696397)) (lf 141304359002305)) (node (node (lf 5704687637) (lf 1135039057962696732) (lf 5704687637) (lf 5704687637)) (node (lf 12953559221) (lf 1080987070099095636) (lf 12953559221) (lf 12953559221)) (node (lf 7986815079) (lf 140754334613612) (lf 7986815079) (lf 7986815079)) (lf 3408193)) (node (node (lf 1581213) (lf 9297978760649094119464) (lf 1581213) (lf 1581213)) (node (lf 127008023060679) (lf 130852286480396) (lf 127008023060679) (lf 127008023060679)) (node (lf 9298240007368016167116) (lf 747680004065902606) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 878307490923020316)) (node (node (lf 57727112224777) (lf 1080962878292787246) (lf 57727112224777) (lf 57727112224777)) (node (lf 134704738771141) (lf 1130522263792844822) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826975162423) (lf 972886377069330480) (lf 69826975162423) (lf 69826975162423)) (lf 1135001675037114412))) (node (node (node (lf 2483200005) (lf 1080958479038251036) (lf 2483200005) (lf 2483200005)) (node (lf 3691307031) (lf 8265060184905422045248) (lf 3691307031) (lf 3691307031)) (node (lf 1843423) (lf 1130534361507938372) (lf 1843423) (lf 1843423)) (lf 3318163)) (node (node (lf 2080563219) (lf 1080962877219045406) (lf 2080563219) (lf 2080563219)) (node (lf 8523341879) (lf 137998641561608) (lf 8523341879) (lf 8523341879)) (node (lf 16577781959) (lf 82466593488904) (lf 16577781959) (lf 16577781959)) (lf 3424599)) (node (node (lf 95119098552453) (lf 131952670261288) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 107762541953038) (lf 57729259970569) (lf 57729259970569)) (node (lf 1144046262788374758) (lf 7969876226739257507860) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 1008895937332641822)) (node (node (lf 11745452171) (lf 9371864819434403758126) (lf 11745452171) (lf 11745452171)) (node (lf 122610110881991) (lf 1130511269615927332) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204310421687) (lf 8560262135479863541828) (lf 140204310421687) (lf 140204310421687)) (lf 131954482987054))) (node (node (node (lf 4765048839) (lf 9371756723147742019612) (lf 4765048839) (lf 4765048839)) (node (lf 4362526761) (lf 7896161336625625464904) (lf 4362526761) (lf 4362526761)) (node (lf 1990887) (lf 1130537660177088582) (lf 1990887) (lf 1990887)) (lf 3424531)) (node (node (lf 963857191810515078) (lf 1080980469405351966) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17248559295) (lf 138004279394312) (lf 17248559295) (lf 17248559295)) (node (lf 15638241449) (lf 108856349163528) (lf 15638241449) (lf 15638241449)) (lf 3342697)) (node (node (lf 88859811120685952352403462) (lf 7379508371979579588652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 1130485979774369812) (lf 1679437) (lf 1679437)) (node (lf 1153054011731837160) (lf 8560036937906308562980) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 954870334661230632)) (node (node (lf 1433647) (lf 7527136372163099492404) (lf 1433647) (lf 1433647)) (node (lf 48934106603593) (lf 140754334023716) (lf 48934106603593) (lf 48934106603593)) (node (lf 140753999134952) (lf 9076861052532334362712) (lf 140753999134952) (lf 140753999134952)) (lf 1008913531129298998))) (node (node (node (lf 43433863667727) (lf 7822338307344378200092) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564827) (lf 9371900864724097204300) (lf 1564827) (lf 1564827)) (node (lf 7852564549) (lf 1062977065811017832) (lf 7852564549) (lf 7852564549)) (lf 3309863)) (node (node (lf 1269907) (lf 7527055300772736909352) (lf 1269907) (lf 1269907)) (node (lf 117111747322053) (lf 137998775795724) (lf 117111747322053) (lf 117111747322053)) (node (lf 68726792233005) (lf 140750776483848) (lf 68726792233005) (lf 68726792233005)) (lf 3187075)) (node (node (lf 1384489) (lf 1080976072298299436) (lf 1384489) (lf 1384489)) (node (lf 14430150867) (lf 1071941933398343700) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576213) (lf 1153055656032239652) (lf 139104664576213) (lf 139104664576213)) (lf 810742495423397932)) (node (node (lf 1071961176664260774) (lf 7896161325630509187124) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564368585) (lf 1130537658029604902) (lf 14564368585) (lf 14564368585)) (lf 1153060609606910140) (lf 131954818703432))))) (node (node (node (node (node (lf 286725) (lf 963886881576763476) (lf 286725) (lf 286725)) (node (lf 1369129474381430828) (lf 9298167918430513791028) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1826971) (lf 107762541953072) (lf 1826971) (lf 1826971)) (lf 1720444884563640382)) (node (node (lf 10134659219) (lf 1008892084881047580) (lf 10134659219) (lf 10134659219)) (node (lf 1400987) (lf 9298167931624653324364) (lf 1400987) (lf 1400987)) (node (lf 15638241477) (lf 1130537662458789992) (lf 15638241477) (lf 15638241477)) (lf 3506479)) (node (node (lf 1302559) (lf 7379508369780556333096) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 10402267148) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104127639725) (lf 140751984590856) (lf 139104127639725) (lf 139104127639725)) (lf 3408255)) (node (node (lf 3288670247) (lf 1080980470344876076) (lf 3288670247) (lf 3288670247)) (node (lf 8929188018558074372242) (lf 140747891441684) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547861) (lf 7305793449980110340134) (lf 16443547861) (lf 16443547861)) (lf 918828892922937388))) (node (node (node (lf 1335443) (lf 6346436651858344083484) (lf 1335443) (lf 1335443)) (node (lf 64324987297813) (lf 9298077847537477845046) (lf 64324987297813) (lf 64324987297813)) (node (lf 1024029) (lf 17181138992) (lf 1024029) (lf 1024029)) (lf 17249050865)) (node (node (lf 99516339626117) (lf 7084306415907579953182) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058205) (lf 1080987070233313366) (lf 12685058205) (lf 12685058205)) (node (lf 7449927719) (lf 140754334629998) (lf 7449927719) (lf 7449927719)) (lf 3227973)) (node (node (lf 319523) (lf 900812289685913640) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 138005219033100) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298240007367613317292) (lf 140748628738062) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 1008895937198424092)) (node (node (lf 128104447402149) (lf 7527172397661583638574) (lf 128104447402149) (lf 128104447402149)) (node (lf 972894631594852500) (lf 1071941933532561430) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 113039213249465437307715638) (lf 1071975465952673840) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (lf 864786796906020910))) (node (node (node (lf 13221798021) (lf 7822203199355556839452) (lf 13221798021) (lf 13221798021)) (node (lf 100617327796375) (lf 8265096213702441074752) (lf 100617327796375) (lf 100617327796375)) (node (lf 843877) (lf 140750642962500) (lf 843877) (lf 843877)) (lf 3178761)) (node (node (lf 30238650327059) (lf 8264961087021922041886) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953575599) (lf 91269867290632) (lf 12953575599) (lf 12953575599)) (node (lf 1621353597059760168) (lf 90163174998024) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3375457)) (node (node (lf 99517413499013) (lf 1080981569588084776) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564270279) (lf 138004279394318) (lf 14564270279) (lf 14564270279)) (node (lf 1144045712696983726) (lf 9076861015148939018260) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 783718698635870248)) (node (node (lf 59926672416805) (lf 9298113871936450363438) (lf 59926672416805) (lf 59926672416805)) (node (lf 118211661586583) (lf 1044925283906158628) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249001717) (lf 9076861041537218084932) (lf 17249001717) (lf 17249001717)) (lf 954862087988478004))) (node (node (node (lf 4899282953) (lf 7379562406379015110684) (lf 4899282953) (lf 4899282953)) (node (lf 434217) (lf 9371954905720602493000) (lf 434217) (lf 434217)) (node (lf 1925283) (lf 1044953871208480856) (lf 1925283) (lf 1925283)) (lf 3490079)) (node (node (lf 188437) (lf 9372080983420424912926) (lf 188437) (lf 188437)) (node (lf 1614019) (lf 134150821412872) (lf 1614019) (lf 1614019)) (node (lf 8855486620552901755048) (lf 17180262408) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3482023)) (node (node (lf 127005875314855) (lf 9371756731943835041836) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028197523471) (lf 85222083657748) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880275) (lf 1098968476816900132) (lf 16577880275) (lf 16577880275)) (lf 131952669949987)) (node (node (lf 34637770711055) (lf 8265042163909842763828) (lf 34637770711055) (lf 34637770711055)) (node (lf 53332287332425) (lf 891803996086911014) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072827) (lf 9076897092324469669996) (lf 2072827) (lf 2072827)) (lf 1144014371850010678)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131956429054048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691421747) (lf 7379562420672666271798) (lf 3691421747) (lf 3691421747)) (node (lf 2056395) (lf 118757658394672) (lf 2056395) (lf 2056395)) (lf 9445881521099734106302)) (node (node (lf 14161207443) (lf 8265096193911231774748) (lf 14161207443) (lf 14161207443)) (node (lf 4362575917) (lf 9372081008709192351820) (lf 4362575917) (lf 4362575917)) (node (lf 15906676901) (lf 140754334580840) (lf 15906676901) (lf 15906676901)) (lf 3309873)) (node (node (lf 14966579351) (lf 1080962877890134056) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172895966150788) (lf 138001997414412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104396091597) (lf 140753326931976) (lf 139104396091597) (lf 139104396091597)) (lf 774708756574732316)) (node (node (lf 7046766631) (lf 9298167914032467279916) (lf 7046766631) (lf 7046766631)) (node (lf 64327403610133) (lf 747682760361295894) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461493) (lf 8781623047872106397734) (lf 139104664461493) (lf 139104664461493)) (lf 954857689941966892))) (node (node (node (lf 872488965) (lf 7527028272577902870556) (lf 872488965) (lf 872488965)) (node (lf 846776247694688404) (lf 1080987068085829686) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14967038111) (lf 972885282054144068) (lf 14967038111) (lf 14967038111)) (lf 17248952513)) (node (node (lf 810733704834072708) (lf 7527046288075924013086) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980091037) (lf 1144046261780856928) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 118753161494536) (lf 16040927463) (lf 16040927463)) (lf 3162439)) (node (node (lf 1466531) (lf 1080973873006575656) (lf 1466531) (lf 1466531)) (node (lf 57729259987013) (lf 85222217662478) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203907735787) (lf 1108015258624950286) (lf 140203907735787) (lf 140203907735787)) (lf 1134996726765027356)) (node (node (lf 127554691580068) (lf 8265042160611307880494) (lf 127554691580068) (lf 127554691580068)) (node (lf 1761367) (lf 140747891458070) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 140753461166128) (lf 17114783975) (lf 17114783975)) (lf 900815587818102830))) (node (node (node (lf 1543577607) (lf 9297942725255005323292) (lf 1543577607) (lf 1543577607)) (node (lf 1107989974220161174) (lf 1080981571198697536) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 106994141370981130044981282) (lf 1044943975603830854) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326217)) (node (node (lf 118208171532435) (lf 9298023791147809767454) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819292319) (lf 107762541953032) (lf 12819292319) (lf 12819292319)) (node (lf 1621353596925313064) (lf 140748494503944) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3195235)) (node (node (lf 8412490009117514285188) (lf 1135039058768003112) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012101) (lf 138004682096654) (lf 15638012101) (lf 15638012101)) (node (lf 141303419363561) (lf 1071939182068629526) (lf 141303419363561) (lf 141303419363561)) (lf 819747502097350696)) (node (node (lf 130304812884133) (lf 9298167915131978907694) (lf 130304812884133) (lf 130304812884133)) (node (lf 9076798002144061571270) (lf 1071946881670430756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249001689) (lf 9076770970644182138950) (lf 17249001689) (lf 17249001689)) (lf 1135006073083625524))) (node (node (node (lf 42333143932939) (lf 9298023790048298139676) (lf 42333143932939) (lf 42333143932939)) (node (lf 1564861) (lf 1008918473160114252) (lf 1564861) (lf 1564861)) (node (lf 1876069) (lf 1071975468972752984) (lf 1876069) (lf 1876069)) (lf 3260709)) (node (node (lf 729111) (lf 7527046293573482151976) (lf 729111) (lf 729111)) (node (lf 1613893) (lf 17181138952) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 1071964470836232200) (lf 15906726091) (lf 15906726091)) (lf 3309941)) (node (node (lf 127005338427527) (lf 7527172396562072010796) (lf 127005338427527) (lf 127005338427527)) (node (lf 1679561) (lf 1130512368053829652) (lf 1679561) (lf 1679561)) (node (lf 13724936101522781798484) (lf 1153029267752779812) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 1134999476013858856)) (node (node (lf 131403384971431) (lf 7822338320538517733428) (lf 131403384971431) (lf 131403384971431)) (node (lf 12691792317210438565960) (lf 1044926383417786406) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 2072701) (lf 1008913531800387648)))) (node (node (node (node (lf 1335429) (lf 138554572824700) (lf 1335429) (lf 1335429)) (node (lf 16308936883) (lf 8265042165009354391606) (lf 16308936883) (lf 16308936883)) (node (lf 794701) (lf 129752774836272) (lf 794701) (lf 794701)) (lf 17249067261)) (node (node (lf 29139004465171) (lf 1080987066340999196) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094009373) (lf 1135030259721961550) (lf 4094009373) (lf 4094009373)) (node (lf 9003074085041038983332) (lf 1130537662727225452) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440955)) (node (node (lf 15100797085) (lf 7822239234749645635624) (lf 15100797085) (lf 15100797085)) (node (lf 98531217785703672605851654) (lf 138004279394316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127590573) (lf 118753161773068) (lf 139104127590573) (lf 139104127590573)) (lf 819744752848519196)) (node (node (lf 57727649128485) (lf 7527082325669036064814) (lf 57727649128485) (lf 57727649128485)) (node (lf 119311307530389) (lf 891797948437413910) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 891820483057057840) (lf 2023543) (lf 2023543)) (lf 131952938418211))) (node (node (node (lf 1409392645) (lf 6641602571436743295004) (lf 1409392645) (lf 1409392645)) (node (lf 9002857884217955877012) (lf 1080973874617188416) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 23623114840) (lf 1062957274601717828) (lf 23623114840) (lf 23623114840)) (lf 3195139)) (node (node (lf 7822230220957683957892) (lf 783713201815928862) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8523358271) (lf 10401988616) (lf 8523358271) (lf 8523358271)) (node (lf 16577847527) (lf 972858889278226440) (lf 16577847527) (lf 16577847527)) (lf 3342663)) (node (node (lf 88255274414891845003001860) (lf 8265060171711282511912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259986953) (lf 137999849668622) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203907735727) (lf 7969669061156398088212) (lf 140203907735727) (lf 140203907735727)) (lf 878296495940796446)) (node (node (lf 11745468587) (lf 8265060175009817395246) (lf 11745468587) (lf 11745468587)) (node (lf 1540295949653041174) (lf 90170355744804) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 16577781943) (lf 9002902928456405270596) (lf 16577781943) (lf 16577781943)) (lf 1008901984982138926))) (node (node (node (lf 4764852231) (lf 8264952078723155656732) (lf 4764852231) (lf 4764852231)) (node (lf 4362526773) (lf 1135039060378615872) (lf 4362526773) (lf 4362526773)) (node (lf 1876163) (lf 1071965573368102982) (lf 1876163) (lf 1876163)) (lf 3162383)) (node (node (lf 118209782210711) (lf 8265060166213724373022) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325151) (lf 118757658394632) (lf 17114325151) (lf 17114325151)) (node (lf 16175145189) (lf 1098969576328445960) (lf 16175145189) (lf 16175145189)) (lf 3228009)) (node (node (lf 88858040197222780681601030) (lf 783720898397323308) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772262603) (lf 17181138958) (lf 15772262603) (lf 15772262603)) (node (lf 16175177961) (lf 1153040261929697302) (lf 16175177961) (lf 16175177961)) (lf 900827139132686376)) (node (node (lf 129754989961386) (lf 8264961099116549947444) (lf 129754989961386) (lf 129754989961386)) (node (lf 9076798002144061472918) (lf 1107975678689460260) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443580633) (lf 9076861042636729712710) (lf 16443580633) (lf 16443580633)) (lf 900827140072210486))) (node (node (node (lf 9887797121270128132100) (lf 8265042150715703230492) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056381) (lf 8265096220299510841420) (lf 2056381) (lf 2056381)) (node (lf 7047258149) (lf 1130538760896692312) (lf 7047258149) (lf 7047258149)) (lf 3211559)) (node (node (lf 729097) (lf 6715398561528040243240) (lf 729097) (lf 729097)) (node (lf 97926681079912863791333380) (lf 85222083428364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224444023324234301610) (lf 1062958370958917640) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309943)) (node (node (lf 8486285992611741450374) (lf 918828887218683948) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1974473) (lf 1130531059751780372) (lf 1974473) (lf 1974473)) (node (lf 16980549875) (lf 1153049058962374692) (lf 16980549875) (lf 16980549875)) (lf 783720897659125804)) (node (node (lf 130853629149350) (lf 9298077846437966217268) (lf 130853629149350) (lf 130853629149350)) (node (lf 15101272279) (lf 1071947981182058534) (lf 15101272279) (lf 15101272279)) (lf 1153060609606975724) (lf 963880284506996808)))) (node (node (node (node (lf 1335431) (lf 7379409283991684235292) (lf 1335431) (lf 1335431)) (node (lf 1482805) (lf 7822338321638029361206) (lf 1482805) (lf 1482805)) (node (lf 1024085) (lf 134150821412912) (lf 1024085) (lf 1024085)) (lf 17249067249)) (node (node (lf 46732801187861) (lf 1144046257217454108) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559213) (lf 9298167936022699835476) (lf 12953559213) (lf 12953559213)) (node (lf 7047274567) (lf 1099009161364930670) (lf 7047274567) (lf 7047274567)) (lf 3473729)) (node (node (lf 1843357) (lf 7379562412976084877352) (lf 1843357) (lf 1843357)) (node (lf 127008023044231) (lf 138004682096652) (lf 127008023044231) (lf 127008023044231)) (node (lf 9298240007368016167084) (lf 82466593488910) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 900827138327379996)) (node (node (lf 3288670217) (lf 7379517380278345973806) (lf 3288670217) (lf 3288670217)) (node (lf 119311307415701) (lf 1044920335768289302) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826975031351) (lf 1044943972181000240) (lf 69826975031351) (lf 69826975031351)) (lf 810743601377476654))) (node (node (node (lf 4630683653) (lf 9297933718055750565916) (lf 4630683653) (lf 4630683653)) (node (lf 7986405415) (lf 1080976073640476736) (lf 7986405415) (lf 7986405415)) (node (lf 17248821465) (lf 1098986071620747332) (lf 17248821465) (lf 17248821465)) (lf 3350935)) (node (node (lf 3691175955) (lf 9297969747952281223198) (lf 3691175955) (lf 3691175955)) (node (lf 4228243487) (lf 85222217662472) (lf 4228243487) (lf 4228243487)) (node (lf 16577781927) (lf 972859988789870600) (lf 16577781927) (lf 16577781927)) (lf 3473751)) (node (node (lf 125905692598437) (lf 8265096200508301541416) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745161) (lf 138001863180302) (lf 57730333745161) (lf 57730333745161)) (node (lf 9372026984762366017710) (lf 1153029266679037972) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 774711505823563816)) (node (node (lf 15772016811) (lf 963865983540903982) (lf 15772016811) (lf 15772016811)) (node (lf 135804250415303) (lf 891802896575283236) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310323415) (lf 9002983993249698086980) (lf 140204310323415) (lf 140204310323415)) (lf 1135014320159031342))) (node (node (node (lf 11208417415) (lf 7527091322972686172188) (lf 11208417415) (lf 11208417415)) (node (lf 532535) (lf 1080980472223924296) (lf 532535) (lf 532535)) (node (lf 1892547) (lf 1107994370387132486) (lf 1892547) (lf 1892547)) (lf 3359007)) (node (node (lf 963870386419851410) (lf 9298113863140357341214) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17248559293) (lf 129752774836232) (lf 17248559293) (lf 17248559293)) (node (lf 16175145161) (lf 118753161773064) (lf 16175145161) (lf 16175145161)) (lf 3195245)) (node (node (lf 100617059377319) (lf 7527082324569524437036) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551661581) (lf 738675560972320788) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 9002758795676143108132) (lf 1990771) (lf 1990771)) (lf 963862690173468712)) (node (node (lf 26941189316623) (lf 8265006135112823734324) (lf 26941189316623) (lf 26941189316623)) (node (lf 5973401685) (lf 91269867372582) (lf 5973401685) (lf 5973401685)) (node (lf 140753999134936) (lf 1153051261475323992) (lf 140753999134936) (lf 140753999134936)) (lf 131953610481718))) (node (node (node (lf 9961448981879698046982) (lf 8265060165114212745244) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 2056383) (lf 8265105227498765598796) (lf 2056383) (lf 2056383)) (node (lf 7852564517) (lf 1130533264412213352) (lf 7852564517) (lf 7852564517)) (lf 3326247)) (node (node (lf 1269899) (lf 7822203205952626606120) (lf 1269899) (lf 1269899)) (node (lf 112713432342661) (lf 90170355646476) (lf 112713432342661) (lf 112713432342661)) (node (lf 13429720636300764741676) (lf 1044953867785797640) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3219847)) (node (node (lf 26940786663461) (lf 9298077842039919706156) (lf 26940786663461) (lf 26940786663461)) (node (lf 16309199059) (lf 1130534358286712852) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576181) (lf 972868784883105830) (lf 139104664576181) (lf 139104664576181)) (lf 819749701120606252)) (node (node (lf 26941189365801) (lf 8265096207105371308084) (lf 26941189365801) (lf 26941189365801)) (node (lf 1008925627905638600) (lf 1107976778201088038) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 1139548161054703804) (lf 1135017070347386952))))) (node (node (node (node (node (lf 90119) (lf 1008922875703066708) (lf 90119) (lf 90119)) (node (lf 1369129474381430824) (lf 9371954894725486215220) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1728715) (lf 138001863180336) (lf 1728715) (lf 1728715)) (lf 141304358953199)) (node (node (lf 12013707411) (lf 131951864954908) (lf 12013707411) (lf 12013707411)) (node (lf 2056363) (lf 9371954907919625748556) (lf 2056363) (lf 2056363)) (node (lf 15638241445) (lf 1108013062084804712) (lf 15638241445) (lf 15638241445)) (lf 3178801)) (node (node (lf 157232243326990) (lf 7527082322370501181480) (lf 157232243326990) (lf 157232243326990)) (node (lf 7822338331541218279556) (lf 16844718092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307900154029) (lf 1062977062656868360) (lf 130307900154029) (lf 130307900154029)) (lf 3506559)) (node (node (lf 26940786663433) (lf 9298113870836938735660) (lf 26940786663433) (lf 26940786663433)) (node (lf 1744981) (lf 140754333892628) (lf 1744981) (lf 1744981)) (node (lf 16443547829) (lf 7969876236634862157862) (lf 16443547829) (lf 16443547829)) (lf 918841537910636588))) (node (node (node (lf 1597587) (lf 6420223628153316507676) (lf 1597587) (lf 1597587)) (node (lf 99517816152213) (lf 1080980471015964726) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101321431) (lf 17181925424) (lf 15101321431) (lf 15101321431)) (lf 17249050849)) (node (node (lf 117108525670533) (lf 7379454321087469649950) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980091061) (lf 9298167937122211463254) (lf 16980091061) (lf 16980091061)) (node (lf 7986798663) (lf 1130538762775740532) (lf 7986798663) (lf 7986798663)) (lf 3260741)) (node (node (lf 1351843) (lf 7822320299542938452008) (lf 1351843) (lf 1351843)) (node (lf 1035945575395639430) (lf 17181138956) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 118753161773070) (lf 1957999) (lf 1957999)) (lf 1008913529384468508)) (node (node (lf 11342758052) (lf 900815588220796974) (lf 11342758052) (lf 11342758052)) (node (lf 1098997070630109332) (lf 1130534358420930582) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114783987) (lf 140751984590896) (lf 17114783987) (lf 17114783987)) (lf 878307492130979886))) (node (node (node (lf 107763146588293) (lf 7895990175650529263644) (lf 107763146588293) (lf 107763146588293)) (node (lf 135801968320663) (lf 1080980471687053376) (lf 135801968320663) (lf 135801968320663)) (node (lf 827427) (lf 140754334285892) (lf 827427) (lf 827427)) (lf 3211529)) (node (node (lf 47830836371475) (lf 9297978755151535980574) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953575583) (lf 137999849668616) (lf 12953575583) (lf 12953575583)) (node (lf 13282128667113555558440) (lf 972867685371379720) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3514795)) (node (node (lf 125906229502117) (lf 1080987067146305576) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012103) (lf 129752774836238) (lf 15638012103) (lf 15638012103)) (node (lf 132507192107241) (lf 747680004737122326) (lf 132507192107241) (lf 132507192107241)) (lf 878297596123529256)) (node (node (lf 59926672416781) (lf 8265105211006091182126) (lf 59926672416781) (lf 59926672416781)) (node (lf 135804653068487) (lf 1130531060825522212) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896681) (lf 8560262136579375169606) (lf 16577896681) (lf 16577896681)) (lf 1008905283517022260))) (node (node (node (lf 9740205152082650513412) (lf 7527136358968959959068) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 532521) (lf 1135039060915486792) (lf 532521) (lf 532521)) (node (lf 1990851) (lf 1130531064315183192) (lf 1990851) (lf 1990851)) (lf 3178789)) (node (node (lf 5972877333) (lf 6420241649148895789096) (lf 5972877333) (lf 5972877333)) (node (lf 1630403) (lf 138005084798984) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 891820483057057800) (lf 1925227) (lf 1925227)) (lf 3178869)) (node (node (lf 127004935774343) (lf 7527091331768779194412) (lf 127004935774343) (lf 127004935774343)) (node (lf 183625824460870) (lf 882790749048438804) (lf 183625824460870) (lf 183625824460870)) (node (lf 9224480056519836713138) (lf 140748494602276) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 131952670957608)) (node (node (lf 61026049777679) (lf 1080973873811882036) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510288981) (lf 1130512369261789222) (lf 6510288981) (lf 6510288981)) (node (lf 2089211) (lf 1153056760375722092) (lf 2089211) (lf 2089211)) (lf 900827140743299136)))) (node (node (node (node (lf 1106053) (lf 131956429316192) (lf 1106053) (lf 1106053)) (node (lf 3691405331) (lf 7527136373262611120182) (lf 3691405331) (lf 3691405331)) (node (lf 1663131) (lf 138003205521456) (lf 1663131) (lf 1663131)) (lf 9445881521099733975230)) (node (node (lf 7748434236364146507923) (lf 9298113862040845713436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575901) (lf 131955623100494) (lf 4362575901) (lf 4362575901)) (node (lf 16443547845) (lf 1071986464089030764) (lf 16443547845) (lf 16443547845)) (lf 3277113)) (node (node (lf 999903581552459926) (lf 9297969753449839362088) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 118757658394636) (lf 1630279) (lf 1630279)) (node (lf 139104396091565) (lf 140753863868424) (lf 139104396091565) (lf 139104396091565)) (lf 878296495806578716)) (node (node (lf 57727112241161) (lf 1135039059036438572) (lf 57727112241161) (lf 57727112241161)) (node (lf 7852433477) (lf 85222217875478) (lf 7852433477) (lf 7852433477)) (node (lf 139104664330421) (lf 1153049059096592422) (lf 139104664330421) (lf 139104664330421)) (lf 963864889196724268))) (node (node (node (lf 1409359877) (lf 7822176177757792567324) (lf 1409359877) (lf 1409359877)) (node (lf 1098981675319574692) (lf 9298167919530025418806) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 17114587295) (lf 1130522266879852612) (lf 17114587295) (lf 17114587295)) (lf 9482770506746634698944)) (node (node (lf 954848892909928580) (lf 7895981169550786134046) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 9372081019704308629600) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 130849265795080) (lf 16577798375) (lf 16577798375)) (lf 3211591)) (node (node (lf 1351717) (lf 9298059825442386935848) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 90170355646478) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192090799) (lf 140753461166094) (lf 132507192090799) (lf 132507192090799)) (lf 1144021518205829148)) (node (node (lf 15570641062) (lf 1080973873409228846) (lf 15570641062) (lf 15570641062)) (node (lf 65426915254343) (lf 140754333909014) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783959) (lf 140753998102576) (lf 17114783959) (lf 17114783959)) (lf 900827139535339566))) (node (node (node (lf 2617319431) (lf 7379508363183486566428) (lf 2617319431) (lf 2617319431)) (node (lf 1107986125593821334) (lf 1080987068756918336) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1892581) (lf 1130531063107223622) (lf 1892581) (lf 1892581)) (lf 3178765)) (node (node (lf 118209782145171) (lf 9371810767442782191646) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325175) (lf 138001863180296) (lf 17114325175) (lf 17114325175)) (node (lf 16175145191) (lf 91262686642184) (lf 16175145191) (lf 16175145191)) (lf 3342691)) (node (node (lf 8412526037914533249156) (lf 9372080988917983051816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107668906181) (lf 134150821412878) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194345) (lf 7969876227838769135638) (lf 16175194345) (lf 16175194345)) (lf 864783498371137576)) (node (node (lf 103365704237220) (lf 1135039059170656302) (lf 103365704237220) (lf 103365704237220)) (node (lf 8191327264458147414166) (lf 1130534359360454692) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577798361) (lf 1153040265150922822) (lf 16577798361) (lf 16577798361)) (lf 1135014320561684532))) (node (node (node (lf 42334217805837) (lf 9371810766343270563868) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548467) (lf 131955086180428) (lf 1548467) (lf 1548467)) (node (lf 7315726437) (lf 1130534362850115672) (lf 7315726437) (lf 7315726437)) (lf 3309861)) (node (node (lf 172041) (lf 774711500119310376) (lf 172041) (lf 172041)) (node (lf 46734412161093) (lf 17181925384) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726059) (lf 140750642249736) (lf 15906726059) (lf 15906726059)) (lf 3162487)) (node (node (lf 127005875298439) (lf 7896107278036934131756) (lf 127005875298439) (lf 127005875298439)) (node (lf 1843405) (lf 972862741596012564) (lf 1843405) (lf 1843405)) (node (lf 13724936101522781798452) (lf 7969885242734605287460) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 1144006675268616232)) (node (node (lf 131404458746023) (lf 7896125296833490157620) (lf 131404458746023) (lf 131404458746023)) (node (lf 123709622509781) (lf 1130531060959739942) (lf 123709622509781) (lf 123709622509781)) (lf 8389566573) (lf 131954483134528)))) (node (node (node (node (lf 1597573) (lf 139654083887139) (lf 1597573) (lf 1597573)) (node (lf 12282388627) (lf 1080973873946099766) (lf 12282388627) (lf 12282388627)) (node (lf 1024097) (lf 138004547862576) (lf 1024097) (lf 1024097)) (lf 141304359002353)) (node (node (lf 3557007381) (lf 9298167905236374257692) (lf 3557007381) (lf 3557007381)) (node (lf 8389107757) (lf 138554572243022) (lf 8389107757) (lf 8389107757)) (node (lf 1892455) (lf 1108015261108060268) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 1581215) (lf 8264961092519480180776) (lf 1581215) (lf 1581215)) (node (lf 98531217821732469624815622) (lf 129752774836236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497500845) (lf 1062968266563715084) (lf 130307497500845) (lf 130307497500845)) (lf 878301993364799516)) (node (node (lf 2751766537) (lf 7822230230848925761582) (lf 2751766537) (lf 2751766537)) (node (lf 134704470319301) (lf 1130512368188047382) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975260759) (lf 972885277557686320) (lf 69826975260759) (lf 69826975260759)) (lf 131952939393068))) (node (node (node (lf 2483134469) (lf 7527046286976412385308) (lf 2483134469) (lf 2483134469)) (node (lf 1098981675319459988) (lf 7822338327135587500096) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101321433) (lf 1130533261996294212) (lf 15101321433) (lf 15101321433)) (lf 3219847)) (node (node (lf 954862087519248516) (lf 1080959578684112926) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4228309039) (lf 16844439560) (lf 4228309039) (lf 4228309039)) (node (lf 16040911047) (lf 1071938082556772360) (lf 16040911047) (lf 16040911047)) (lf 3457359)) (node (node (lf 88255274414894044026257412) (lf 1080976072029863976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333745221) (lf 10402267150) (lf 57730333745221) (lf 57730333745221)) (node (lf 140203773485231) (lf 1153003977911222292) (lf 140203773485231) (lf 140203773485231)) (lf 810737553727979550)) (node (node (lf 11611234443) (lf 1080976072432517166) (lf 11611234443) (lf 11611234443)) (node (lf 12618104419557713690646) (lf 137999715532836) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16577650871) (lf 9076689904751377694788) (lf 16577650871) (lf 16577650871)) (lf 1008913530592428078))) (node (node (node (lf 2617434119) (lf 1080962877084827676) (lf 2617434119) (lf 2617434119)) (node (lf 3691421737) (lf 1144046259633373248) (lf 3691421737) (lf 3691421737)) (node (lf 1876131) (lf 1130534361642156102) (lf 1876131) (lf 1876131)) (lf 3244303)) (node (node (lf 118209782145159) (lf 1080976071358775326) (lf 118209782145159) (lf 118209782145159)) (node (lf 1581121) (lf 138003205521416) (lf 1581121) (lf 1581121)) (node (lf 132506789388457) (lf 140748628738056) (lf 132506789388457) (lf 132506789388457)) (lf 3260777)) (node (node (lf 88859811084653856798556166) (lf 7895990184446622285868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 17181925390) (lf 13758980235) (lf 13758980235)) (node (lf 17248952557) (lf 9076861016248450646038) (lf 17248952557) (lf 17248952557)) (lf 918826693899681832)) (node (node (lf 1062952877763674276) (lf 1080963978207084596) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9076798001593970114710) (lf 1130538757407031332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248887001) (lf 8707908156658962727000) (lf 17248887001) (lf 17248887001)) (lf 954863187500105782))) (node (node (node (lf 25840603750411) (lf 9371846795140289593372) (lf 25840603750411) (lf 25840603750411)) (node (lf 1564851) (lf 1080980472492359756) (lf 1564851) (lf 1564851)) (node (lf 7315693637) (lf 140751985139800) (lf 7315693637) (lf 7315693637)) (lf 3227943)) (node (node (lf 1286299) (lf 7084333443002902364200) (lf 1286299) (lf 1286299)) (node (lf 97926681115941660810297348) (lf 137998641561612) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941613) (lf 1071965570347876360) (lf 1941613) (lf 1941613)) (lf 3342711)) (node (node (lf 8486322021408760414342) (lf 7822338316140471222316) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1974497) (lf 1062934734143586324) (lf 1974497) (lf 1974497)) (node (lf 16443662549) (lf 9076861023945032040484) (lf 16443662549) (lf 16443662549)) (lf 878297596391964716)) (node (node (lf 130854635823274) (lf 1008905279020580916) (lf 130854635823274) (lf 130854635823274)) (node (lf 123709622493385) (lf 1130534359494672422) (lf 123709622493385) (lf 123709622493385)) (lf 9445872513900345131196) (lf 1008916280780783688)))) (node (node (node (node (lf 1597575) (lf 8264852999531353325596) (lf 1597575) (lf 1597575)) (node (lf 3557072917) (lf 7896125297933001785398) (lf 3557072917) (lf 3557072917)) (node (lf 696349) (lf 138005084799024) (lf 696349) (lf 696349)) (lf 17249067233)) (node (node (lf 99516339626131) (lf 9372080982320913285148) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953559197) (lf 1135039061720793172) (lf 12953559197) (lf 12953559197)) (node (lf 7047274535) (lf 1130537662861443182) (lf 7047274535) (lf 7047274535)) (lf 3522881)) (node (node (lf 1843393) (lf 8265006128515753967656) (lf 1843393) (lf 1843393)) (node (lf 1035945575462789314) (lf 134150821412876) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8855504637150434525356) (lf 972859988789870606) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 918841536836894748)) (node (node (lf 7046832169) (lf 7527136368864564609070) (lf 7046832169) (lf 7046832169)) (node (lf 134704738771093) (lf 1130531059885998102) (lf 134704738771093) (lf 134704738771093)) (node (lf 13798732086116386390102) (lf 140750776483888) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 878300895061114926))) (node (node (node (lf 4630814725) (lf 7084333436405832597532) (lf 4630814725) (lf 4630814725)) (node (lf 7986405399) (lf 9298077853035035983936) (lf 7986405399) (lf 7986405399)) (node (lf 1843417) (lf 1130537660042870852) (lf 1843417) (lf 1843417)) (lf 3449251)) (node (node (lf 3691241495) (lf 7084369466302363254814) (lf 3691241495) (lf 3691241495)) (node (lf 8523341871) (lf 137998775795720) (lf 8523341871) (lf 8523341871)) (node (lf 15503777959) (lf 1071939182068416520) (lf 15503777959) (lf 15503777959)) (lf 3490135)) (node (node (lf 99517145063557) (lf 1080980470076440616) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512069) (lf 108862053597198) (lf 13490512069) (lf 13490512069)) (node (lf 1080995317913796782) (lf 7969885233938512265236) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 774711499381112872)) (node (node (lf 8633859947400709554314) (lf 131953072914478) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311441649815) (lf 1130512369127571492) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310323383) (lf 9076770969544670511172) (lf 140204310323383) (lf 140204310323383)) (lf 819754099167117364))) (node (node (node (lf 13355901063) (lf 8264961085922410414108) (lf 13355901063) (lf 13355901063)) (node (lf 450601) (lf 9298122893429356281928) (lf 450601) (lf 450601)) (node (lf 1892515) (lf 1130538759688732742) (lf 1892515) (lf 1892515)) (lf 3408159)) (node (node (lf 963870385950048390) (lf 8265105202209998159902) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 140750441922748) (lf 138004547862536) (lf 140750441922748) (lf 140750441922748)) (node (lf 16175145129) (lf 127550328537096) (lf 16175145129) (lf 16175145129)) (lf 3244397)) (node (node (lf 96218610196615) (lf 7822230229749414133804) (lf 96218610196615) (lf 96218610196615)) (node (lf 13758980293) (lf 1130493676355878932) (lf 13758980293) (lf 13758980293)) (node (lf 7986913395) (lf 1153012775078117412) (lf 7986913395) (lf 7986913395)) (lf 963877533915988008)) (node (node (lf 61026184060967) (lf 1080969475765305396) (lf 61026184060967) (lf 61026184060967)) (node (lf 53332287348809) (lf 137999849750566) (lf 53332287348809) (lf 53332287348809)) (node (lf 135256306680024) (lf 1153055659521900632) (lf 135256306680024) (lf 135256306680024)) (lf 131954483052598))) (node (node (node (lf 9961593105863866925062) (lf 1080976071224557596) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1466539) (lf 1080981572004003916) (lf 1466539) (lf 1466539)) (node (lf 6778560549) (lf 1071984265065775208) (lf 6778560549) (lf 6778560549)) (lf 3391789)) (node (node (lf 1286173) (lf 8264925063722461151272) (lf 1286173) (lf 1286173)) (node (lf 117111478853765) (lf 137999715434508) (lf 117111478853765) (lf 117111478853765)) (node (lf 139104396091627) (lf 1062968266563715080) (lf 139104396091627) (lf 139104396091627)) (lf 3416479)) (node (node (lf 2751782949) (lf 9371864818334892130348) (lf 2751782949) (lf 2751782949)) (node (lf 14295916691) (lf 1098963531162615828) (lf 14295916691) (lf 14295916691)) (node (lf 16980549861) (lf 1044926379994775590) (lf 16980549861) (lf 16980549861)) (lf 864785697394393132)) (node (node (lf 35737416622125) (lf 1080980470881746996) (lf 35737416622125) (lf 35737416622125)) (node (lf 1827027) (lf 1130538757541249062) (lf 1827027) (lf 1827027)) (lf 2089087) (lf 1144024269602144328))))))
set_option maxRecDepth 524288 in
private def p24746 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b960c68ee49e370eb406f4f19848e037a740c189024a395c0ef8e809d0704940ef8e829cbb10ac72e4e6f807a39bc7078eb89e2f06347498e7f9cfe132270fc129048e387a75cc2e108e63ae2789c2e31e250e162b18411011a0e1217bc2e105ed3c5609281589dcb049424f8ee49d9b049477c81e71d993c4e1d883169d7f049475f4f11893e3b3a787c4731e1b12642634f0b88e23aa2784c4eb0c0e14ea276c4ed08213c1e36c864b8d86192c0334e1780c2385a782c5f10a353a7e3268e9f098d0f1e74f864c87870f1c1e14f038c96080c361868c9d6b017c75a4395872a1042780c4b106470b9c19143cb85ce017c1e5832486470ca419146cd8316013c25486cc8dbb1bf436e4eff88f60e442b846558df61952381c1c708ee0d7477146738ce6080a103c125040d0d3e242839d069d1a46381869104d53bf626d846a9d9f04940c38ece9df7120427585470a3d3be6251836506293bde03d8e7c88c3118429f40e18252038277ac6f100fd1b36749855f0b461b3433e4ef38b6e093a761c05b1d853bc614e81ce9ddf16dc1e9430b85ca0c2a776c3151dd701fc32b86b09dd3114429f468784fe07c2103c157040e19ce34386729dcf09c40f84ee584760562761cecb1d863a4e0928e929dc713a427e4eb589620b9c1a48eb49dc3117422f80289d873b0c35943c387861042728c2e7095e0d247284edf8a761bde2d3846a8deb014476546cd8d2e1bda354c6fd0d9a11322d2c4a705c63adc1d986b30b4a1b0c37a4177825205da31dc63b0d511bbe37d86ee9dbb04940278e9389523a4a76dc4eb0a3d3b66170803305ed3b5e275853e9dab151c256853e869f0b941a74e85837a0a2a351ce850d453b4e01983d4869f010c1a74ed1824a12ac0ac434f869e0c2a767c1dd02ad3b363598ec302ad3b2e17184a7075e0c5a764c00f003e123c1cd830a9d8f003c00d8ec5873a02ba761c6c30cf53b0623784c89d7f077c0ab43d585c211ec1c482f687a70f4c1ff83d49d7b018470d4ebb86f60f422b0c561091e11aa75cc38b05ed1b2e17286ca9d5f090c7574eb7894e0ecc18b42518d86192a127c24f04ee0942738c1231ce13abe0928eae8de319dc32bc6f10cad3ad61df83249d67004c00780d89d63003c06d4eaf893e015c0ac431f85ce0c7a11bc5af0b620372119c23704de08ca756c2c11d57180435ccdf30211038603086b881bb038400d80dc8dcb16c47294525810a02b2290c52508a21482340c6e50d013aa624e84c89d4f124c0a84ea587321042751c2cb04913a8604280da9d3f1a5c36d4133824600dc0e481329d3b02140594e9b815208c20bcc129097a05e274cc2c51c313a5e1be85668dd31bf43744e95825606dc0144e7d80a239f2749c23d02b13a460ed853e8ae70074235431585c60c5209bc47d026e15cc747c66d0dd71b8c3754e8d84220a2a745c273050a073a744c129097211aa6c5c04f00a2362a743c5430c8919a603386691d0b1bf4323468b8de21a2a741c4c71d03055c73fc5430da11a1e37d86869cfb0b8c18a86ad80ce1ab437d86449cf706d40f84b81843e2e022b2c46b0bd2159420842f585c20bd273cc6fb0d5939de11e89129ceb048c0994e7383e214fa2b1c5e90ac61042738c21f08ea00ec09a4e6f88e60cdc2644e6d8b1e17e2735c085015d39a621782d50c21399e2f3842b0b82183a732c2b9017e0422330c2bd00f6042a148c2b1052115ee2c5857b08d518fe2f285810bf917ee1da863f0cc102de2f285f90bf61584244846a816302c400980b68c6f010c1834635801a18dc31a4e6389e20d62730c5e70b4e183c1ff85669cbf1c043624e5d85a6184a72dc4850609396624381a509c9395e24c84ca9cab11d40994e3185ce38c2729c2cf0c1939461de83249c5b0e5c208400b801600047164e4f84320a2a726c5890bbd392e108824a9c93010c059429185220b62723c02101b5391604280de8c27179c309468f8dc61a3a190c2e70641390e1728127008a00a2720c37b08211bb60da81ce8c7718ec3764e3f969a2d2c2084e3d9c6e1b4a71dc493008a0c2271cc6c30d5138de37e866886430efc1a283209c6b0d1c719c4b11c4138c61df8345064938be0428671808208ac059463d8c7a19c2035c0fd00d538b623984c91c1e0bda360c6e30d8138ae17383209c430b9c1914e1b85ce388232ece1b0cb938a61b48e278c82198a712c4eb0a75388e2f38179097212f43094e21897e0c8a70fc4bd02ed387609481789c371c0c36240a1814e02840144e19836a07da193c2e7064d385e17384bf064d385609484bf02f1384e35286538de2194a36fc6f10dbd1b1e2f285fa8d7f1bf435146b9897e05da35bc7030d71190632086b68cff1bfc33f46bb8d8e1afa31fc63f0d75384635486c30cdd18362f3860c9c1f1a8c37e86d29c1b12d429d4e0b836a07ca704c45b08c214ea703c44f08a214ea0fdc25304fe07ea702c12b025a0a2a701c1b503a938062f282ab0a3217f26ffc1390546073a6fec2e905d610426fdc211036a0a8c14546cb891e0c2a34fc6670a871bec33945418a8211642a146438c861a7a319c6330d961132341c6e50d0537e61bd83a69bef1a646fac7030cb937ce38386658d8e1992380c7030e0137c6137824a9bdf0b646f6c7010e061a626f5c2b3021137a627a82850821) (q (ReplayFast.packedGroup 6 0x6940a7410180821244115814e810f342c6d581a1020234b41dc84b90096326464b8de31baa018419183411b8a00cc03386470d7e38dc1938e21068a376c75c83d51a8a37946f38525010a022404383d10c1210e42a081ef03da0a2c2f982dd0c5d14962398d0b00660bdc1c381a10ce235dc7d48d188683378c6ea8d0b1a5a36ac02583b9097201841918d0b03421494685802b006200bc6bb8d4509263e7c1a08f329bc7342c6d581a11a5a378c6ed8fa71f5637127d3cd0b066a36ac0d08d2d009600cc7d2c4731f2b019c12886d91d5104066858d2d009604040bd8f951f4e3e946ea8f9f1f57342c02583bb1aee01142498fab06960c2a7d5cd0b073a3e027d2cfa71f4a0d047cf4fa988ea3dca186c493008a0c327d3c17b1a16371419d80330a493e9603083b9097238827d1c3451c413e567ca83b8820334b46d583b902023e566f0854d1bcd040668583b90972012c0d08f95020235dc01883bb1baa388419485259eca019a080cd0b020209160208f8082030ee425c817503de05dc685824504de09340778d45020208a42924f6584a23d927cacd0b00ba3e52122c3b90972342c64c8c9703de07b414580e91aae017412281768777127419a803108ea0eea7bccf791aad3e8623a84991ece3dca265c02d0096019a1dcc4cb1a160ee40258d2c9f3f378c6ed4f83877e0d041924de381ea342a1dcc3b91a1634640168f7500cd132e1dc8de31f06378424c8f7504a21b642654f9d808a0c2a7cdc02d09320eee74f806687730eec1dc8d5687773e0c6f08d0b066a375419e83211bb50ee61948f831bc2342c19a8dd5067a376c19d8dc51932325c0718d45073a10fc31b83fd06be0eec1dc84109f33010c1d04f61834a3d8275fc4a51d7d3e0e6968f831a313e4e25286ce9f1b08847c64f839a1636ac6f181e100963dd401680691f2e191432a807f06ca3e0c7c94f979a16019c07a80e901de376c6ab8d451d6a0d3c6ea832f1b893e4e6858f931bc53e560748d569f270d940748dd51aae3e4602f8e329f1f11fc17a4f7f894a00b47bf4f8d88fa04d27c5c34d09c93e261aa84f49f0f08441264f858d5619340334f83868e37527c0c0ef1a893dfe0f380671efb3a1c0ab4f7b80ba3d827bcc0e91a153dde25f81749eeb342c0ce8daa9ee700dc0e18e7486330eb418c405780ae08ec78a4f71892e131271ec03f065a04d471e8ea89edf0844165824c9edb113c7104f6b8546380a7b4c48702993d9e71b86d3098d3d9636c84cc9ec70e2c17b4f618966121c6fdc17702ea053c6fd814c9ebf124c0a74f5d84f207527adc49302993d6624f818f02ad0bce01e82f29eaf0b341264f55843a02c2789c0591e253d4e2ba846a8d4f1b4c26645a38abe0f542d1865b0d4d3d4616182de9dd7015476881e11dd53d3e2d1865b0dad3d3610c8e629e9706f42354f4988b2146a707ce0f09853d1e2c483a29e8b02ec31a4e1388ee01a401c81c700ea384c17a4f358caa3cd27a1c1051e8310cc09042f387160bca79fc2cf05153cf670485c29dcb015c772456189d6158279dc47302b1023e051808e9e7311c42644f3788f60bda79ac0bb00f93cce1ce830a9e6307740ab4e838956077474146f183ba1bc2797c0c106313cb622282f4899b133422284ca9e571b4426143a187421b2a792c42f021d3c761ab806a977f2ef45df841083f70b2c0fd4f198baa0ea278bc49d06293c4602981dd093e055a77ac473098d37c66f882de9d9f11c42664ecd89160c2275bc4db0b9e17542b3846a8de301fc37881569ab7358c0c28d5a9d073bd40ad4e8184720372192c4bf06490e166fe8384826f048c09b4e6d893e3a0a72ac46f1e39388e24f8e809bd3127c78b46ff89463b322d2c0590b491bf60948e228df717ac6f446f980ba3c62379c3311e151b8e0258f108d9b08f436646cf809e3b3a2b0c2e50ac11b0e1718eb68d67048c72a46978bca39b2098c123026104d6091813485e30b8417842f385c20bca17cc2e105f1056e092815a82ab04940aa431785c60c5a0abc12502ad0c4e171831286330b8c18c4695866e3c92326c6970c9918e636186388d271b0c35946598d861962041c6f9010518c637f86308cb71b8c37946518dfa1942006c6fb00191136367844c84d71a5413546318d2609aa041c65b01050036318800c8c7318e40064ef9896e0c7a768c0551df13a9e02d8ed08deb0ccc37a4e97824e3a9a731c5e91d2d04ce23c813285d30ba47314e71833239c231bc2e50c6d0c8602f83209cb70b9472d4e3180be38c272cc4b31cb1023e07d808e8acf17a42b341bf825606fa305c5e70c15183e2f3860e8c23179c3084175825205d20b9c12902e50d661748358820703dc0814151824e05420a7c127029d052e093814a829b049c0a64171825205c2183c2e5060d0c36172830c89eb17ac27a45f98bca17e22fbc5e50bed17d62f285f4864b0b9c192410f81f2043a2fec5e50bf90c261728308860b0b941824e1f80ba387a1e5c4bb0795399e1678e669cd3179c7344e1580c2385271dc2e51c753ca613f827904953c9e1bd83cc9cdf0cdc73741d98b0218ba0acc49f024a39fc0ac41d383a609c40ec4eb9866e3ae2792c03d1d713a0e0c48e829e4712dc7104f2189d6146a6fdc2cb1bf53c7e36984c49e33021478c467d8d2e19f278ec19f098d) (ReplayFast.packedGroup 6 0xcbc564478b96022bc457e81dd038a1dca3c0c0fb01fa1e2a234c78104e60a140ea879901f603f423481c5038e2bf40938029038e03f407d81c515fa390c207836316020a1413d81f115e21e3c0ee84fb0f611e3e231845d16020a14139827b03e22bc429f81dd0aa21b1c3de478b829a049c22a802888d309cc14281d50f321e04234840f06c61e2a3c2c0fb01fa1e143c380288f170a1407d827b01fa03e40f887730e6a00a43c487330f1e1e1239ac0f90f161e1c39a878f80f62cec1ae8af088d309cc14281d50f3203ec07e82e51c8600a43c78fe508d21cf27f2cfe502fa064c5624fe59762061c560478f84e60a140ea80fd01f60b9401487991fca1e3c22f845702f606540be829517d93f9607e80fb1c862ec407e80fb05ca00a4721827b1fba2cbc0ee87728f1f03f407d82e500521cf472181ab08ca117c142827b0a9e39ca3c0c273050a07543cc80fb080a09ec07e8b1717e23fcc014812708be11945e481c302fa1cf47fb8c35068631443c48fe50f020c447f8878f0cea38dc7d48f7318f611f42a78c930a7616bc2e8860e9fcb09cc14281d508d3119422f846901f603f47f28796868738841a181aa9fef09cc14281d517e2049c5e4817d162e070c39e8d0b0cce150c7f88c511c6a06aa7f8c4ab00b63fc27f9c273050a07543cc8bf1162e0b941738c3518a200e4255805b1fee2f240e1847f02fa39d47f986669fef2fc41738c5100b612ac1728c35007211540a6817b15ba0cbc7fac0670c8a3fce2a18ff19e622d1a7f7c4c1035d1e6607d80fd025200a417282e708aa1e6458b8c3518a200e47f78bc9029a05ec0d28add18f60cec7d2c0511f493fbe7f5819315b93fae1728c3508fe00e41738c5115ba0cbc7f54e6d80a2019a3ccc40f05ca0d8c1738783038a11e43c38e6d16122c2c01f87991626127419681951ece1aca3ccc1c50f313fb607a8b0e9cdb0d7473647998a9e1e627f5c0510be539b60e282e50f321544622478388aa0b9c1728e6d038e1e1c1ae8bb9185205340d28acd18620cd43c183750f3139b607d80f716122c2c57e8477029a05ec0d28ab1162600cc19d849d098e1b4c35f82f7070e03bc0578af48eef2c6c58b846f04e60a140ea8b0501f609ec07e8b0103e6077c3b981c515fa049c721802916120b9c585805b065a39b23b9c0fb01fa1ddc3b980289fd3071457e464b8db200cc028864a9fcf010455880ef15e91a5e15386969fcb13840d581270052050c2354fe3891612241d14fe18c4a3ed22c6c625055a3f3436385750b193f7e2f584f108213f76095812903e13f6e055858907553f6606680d300513f5e1158fc89fab06ec0fb458d8a1213fc235457d8afa163423546bd8c821af232ec65d08693f4e203840107a13b6e2a58eda9fa3189c2c08fcc9f9f05740fa4fcd855a17e27e5c27104da057c0f84fc9892205427e3c2d303f316bc215860e83eb07e413c81f49f8b05741274fc3859605747e0cf2903e53efe25e81729f7b0a843634fbb8582180a342c48d029907a634281e89f7316c430746858cca1a127dbc491091a17f27dac2ad0d8d3ece30e85350dc93ec626f81b09f5f189c7d6c5830bf13eae0b48ea29f4f142c280846a8d770ad430043b58d760ed27cfc1b505a607da7cec139034d3e5e10882309f0316047bc4f7b89160c2a7bcc2ab1eeb189c2fc4f63897205ca79ec1cf091a053a799c139045d3b361bd83ce9c4f14440ea436b9c4e0daa75cc4b51e7938ae25d831e9bcf14ac3014de584fe07426f1c27903a1378627d889a9bb70b140fb4dd58b3a18026e2ce07095a13926d5c4b302e51aee35d87069b230e9c6bbc3a31aaf010c7664d4582ba07c24c8c9590a562642696c4870295260e4c18a6f00de221a49dc93b00f6240268cc05f1c55342e23f8f72993306443384c9783223dca338c03f1f1a38441ea4669811200a2304c4ab02ad17ce3348f7288c300cc03343b9806219a47d443a18852183a14ac54f09c902461c88f36810f192c33d40839eea021c6c88f79010612ac24f8dd51bc2017c71a40838122342c696804b0106371401980670c8a150c0438d911e6236aa048c0910c8a19542a186471a16020c6e2833b1bc20ce46ed832f1baa3ad46ab803305c2021c6c881251a5a012c6d58d1903ba09ae034815503c701f406286348123020c6e28d0b067637840198d2d00963e5a041cd190be6010c0438d911a5a342c0418de1031e127c0f183a11bca11c40488ddb067a083e74f84ca8123020c6f085f30086078c1d08de508e2021c6c8849f1a16063c6968069073a0c2c183849306b635dc10786750121083e685802d0ca238dc039813501fe3d520f1c32903c5079622d846083c7021c6c88d0b1a5a020c6f0849f031e132c322854301231b3c6d54083869a17cc1a78ddb1a1618246ea8333010e364425582e3090a0ee42568d2d00d200b40218091024a012c184835b0a9e13940bd84cb0c8e191432886350a8639e403a807302ae3a9c789829503c60794107808304d518262f98343069e376c6858e3300be03ac6ab45f39f02342a292c02f06723d8a098c21f026109162498f9c810f342c6d5819d048a35dc01880871bc234b40258f970c8e38dc07a80ef1bb635141a78dc508fe3dcc68c42459a16021c6f08c99192e06947bc82451ef50d06007814e83df))) (q (ReplayFast.packedGroup 6 0xb8c0e3802b00d2257c4b28c31008a010c5e28b730246064c09989758cce19ac0068653012601c24b2c32f0f31257e23781a1066a1274107477b8ef6071c626895f008612824afc40f06c630a41ae833b12f60dd44b6495386ba0cec17a477b881e12dc7108329067e0d8c3bd81c716760d741ba897a8ef71e643bd48ad9d0e132a3bdcc3103420e367b284ca841308240c984791ee619bc1288077068600ac71a838d0be6132c3bbc051167d0e361398777038e0a140ea838d065e1dea412c0ef16dd1dee3bd8c3d008603bc5bf477b8a9e09cc09782810ef50e3613981c7050a07541c687b18bae31821c6cc59025e09cc140840b18920ce46148043046a2dac1d38225071a257a3bbc5d10baa03d463b46fb86b6396c2a785d10b12258c10f8b84841301dc0e3834304e60a140ea840f01f603f410486fb034e390c020813f06c61ec4412835d0eed209607b883712ba025c5b384e30baa25b419c8b6e8f63103c1b1827301ee102c2fe83a90f62257441b897d12ee1ef62b5809d16fd1ec61ae8c3d16ce153c11189628e7f3e1417a46fb8412071c03b8273050a075437d8fe517b2153447846fb868609cc14281d5081e03ec07e8e43008234b41b181c704e60a040ce873e8413071c1a18273050a075420780fb050203f40ce86fb0412390c0208d2d06c61cfe11888ed0ba20d746224209965e01a410446fb834a01dc0e3834300562cbc034854f0df6191c328807506ba2ee41a6873e8df7012c0ce802b0df6019a39fc35b06f2110c5ec4209833a071c015873f0c8e194403a835d04111e661ae8e128dc31b8471c82f48e6738dc3444529959a01145604077850a09ec0fb8076894303bc5b542099772010c0778b5c80ef1ccc10484a1158209cc14281d5068601dc3c4852903621cfc324868b00f22cba39fc02b081e101420586fb00ce014402680f5177e2e2475a8bc08df703bc07a80e916ba2f045c480431d6a2ee41978bbc8a53239c0f08b2e89432b040bd8fe5034205d42598bc484131ccc104817b1fca064c0ca817509662b62104c4a104e60a140ea83430e6601dc274878908f204cc33586df09fa1a2c03c82030412077c599835b0f1209cc14281d50a520b5c07b80f90c730ddc090452981ee101413d89831322184c2d886fc894309cc14281d506861ccc03b8789080a103c20586fb00562bf45588479032639d433385430c72128458084d7809e3afa250c4e915fa11e401581931cea38dc36986670246005400b827305021cfc58984b31c3a14a458482e1094218cc2ae846b0906135c58f877b845e08844b144a18942128c5918b0b1ca23fb2294cafd0246005400b82730502010c2428af5045a11ac10f855d0ef6254431984a10a522c8c2dd89648e7f1264263833b066a0cf45848b0b161e010c7c18af501c62be231cc273050a07543cc88e680f3078410140778f122f34570807702462c6c015840f01ee03e40c981330e7e239c41288a10cde01e45bd804306c630e41ae88ec80f32c6c5a5806900f2024c31c4077963605ec099866b0ca601dc0218ae10f1f03bc5bd4077963600ac20780f906c630e41ae8953115a103c202840b00ea01dc71f4733868609cc14281d5081e03ec07b80fd1c8601041b1873318722c6c5708b7b06ba071c41b878f027e025c4ae478f91da061c0d08bf518fe1e2e25981748e67103c07e80fb1c860d8c1a18273050a07543998fe7038e1e2c1ae89530f0a254c202827b02ea12f4309897f0a5625d23c5c1c7159a1e0c5f08175097e12cc6148c3100a20cd423781a11f351e0e0ef818711cd1cce02080fd01f6390c015813f1fce1ccc566877781de2d9a39ac3bd04991cce0e380f706ba11dc3818953106e257437081df1c720bd417c809d16c22ae40d2833b16e50d0e139828503aa103c07d827b01fa0d0c3998127025e390c3c0878f00520d8c17387350f16071c3c18b1b16122c2c580877703e6077c58987bb09c22ac419787ae8f170b9c2078363050a03dc13d8b17191e30d4628878b03e62fc40ef87b100de1c423c5c4a3007205ec0d28add18f60cbc028877380ce0f1c77a473584e60a140ea87330f1e0d0c13d8735191e1e2c0fb87728f1707845a3473584e60a140ea840f01fa03ec3998e4306c6049c014878f025e0d0c13d878303e61cd2399c34304e60a140ea827b0e661e2c0fb878901f603f43b987bd0e6a323c5e481df17e204a4014845d02ea05ec7f547358ee603ec07e8785025200a417287348f7b1dcc58d879983c22bc23c4c7891fd22c5a3c5c733068609cc14281d5081e03ec13d80fd06c60b94014812903e61e143b987890f162c5a3c4c1c3038e2f223c2c78503c207745fa4785881e10142058b3303be38fa399c34304e60a140ea840f01f609ec07e8c15160a30645da878503920d8c1728029025207cc5ee877308d3079c59b434384e60a140ea840f01f603f407c8469182a2c143c78bb503921e141b182e5005204a422f873317ba1e640bd83430266302433384ab00b6150c0ab878900f62cda3ccc12917ba117c22b873d030630442a78f8a8f0b2ed40e480fb01fa1e141ae8c0505ca00a4094845717ba0c241a68ac90356060439e478f960a3054139828503aa03ec07e81271c861e040148c0502f60b9c1ae8477007230243c782f50d562b243268e6c8f1f) (q (ReplayFast.packedGroup 6 0x2cfa75ac1a10772012c5a049a580ce01344d2477383421dcc17380fb01fa049c014804117b32bd407189a5964e2be23b9c0fb01fa2c2c743849d00a2390c58480330ee51dde17e89a500ee155c2a585290342103c202840b0eee3a1c5ec8bbf1f4231525ecc1a107762f62743cafd16160eee02883ba8eef01dc2a58529034203ec07e8e430eee2c2458d8b0b00663c3c0288f068eef03f407d8e4303423a1c61c8c55093a1dda743c0fd01f6390c0d084990eee30a44af8b3a8eef00b477a86d904a2132c3bb8066934b01dc2a5852905fa068435380fb01fa26945878c6d09323e845e08e43185a3bd436c825109962d024d2c0770a9614a41a2828504f60ddc1b88e21097e07cc3c289ad082a269217ec07705fa39b62ab8aec85fb39b417e85290d4e2b541a28ae1050a09ec55a81f703c226ba736c52905fa2b845588ad11c732ad44afc06906ca3baa17ec529033e01dc57682fd159a1a9c56a8ab10a52152427586fb15a212747098ae91c72257c07d80f90d860c5c55e8e51875a036a71cc03908e61abc34986bf1c6e1b6417a87971e160d6c5608ae5091a3c12709c549096a3c22612c0551dd925ce307853a8f2f06547d442fd956214a403b828501f609cc07e8e43039e2b040e181951f422b8427582fd0a922bb217ec48b05ca03ec07e851f12e61e5c17e80288d4f14a407d80fd0d4e03d45588acd1c862b040ca8fa91c6e1b4c07e80fb1c862b040ca84cc98430d8476d46a78d4e14a25fecc21097212d45fe4c21994212f45fa4c1d80a20c5a4c1c0fb01ee010405746a788e603ec07b819f0d4e132473786d30d7e38dc07a8ab1157200e468582f707aa2b041c38ae5008208ac05a46a7833e1a9c24f849d033e03ec07e86bf1c6e1a5407a8ab115a22b1455c8d0b02522b0402082e7005125965748f0915d91dee2758e888a5325942944753980a1aae24589828c7b126c26445298ef6304429481a3159114a63bd8c110ea618f46068077050a09cc355832915920cec19a8c05181201140218361039e2d94182839b0a521164291851f0aae17e2593c0fb01f20efc06d46ab8ef630443a9802b181a2b24355806704a21b643238e37164e301423984c90932127460c86fb18112c9e0228043176a39c45b246ab80a2013c0268c0917ba2e3c25f8e308c7b1d4c0158c0d0ef6304403b846d089e122c2468489180a2ed460e8b271592011c19d8c21070e0bdc355863d1f1930866088ac906762ed407b8c210cde3d5409a4c2184a2019c028804d181238c45c74b2783322ed23a9c0fd01f630343a9802905ce30243bd8c1100ee2644602832d159201442398b0500722c9c1c382f70d5619345b5c1a300cd1d5e07d80f7015d1d4e03b8991180a1dec6088b05050a09cc09381cf0ea60cec56447539822049c5da812917ba060c07b81ab0ea61cf43ab8708964f03ec07b8ac901de02bc5b2499189160d2c4c1c361061125fe11e87d488f3175423c475780de0db43ab497d81f603f4770497b8672191c32286bf1cf23b4c37a8c1d0b8e30824bbc36d09c9259607a8ac88ef71dec56480f5181923b62a384eb1d6e1392292c2730aaa0d842ea852108f3175c2fc4343847a240a17fc581074d01de1a1807705fe30140228bb51592065c1a18077182a2c1417f8c050a4a01140218b6500561dec6088bb5026619bc1288ac908f214a46048051066a019a294ce310a5111e66088bb5026638dc36984791ee11dee2eb8c248a53038c5c745259592010c2948b6485ff01dc5828c1506860bfc0e48525176914a60788c0c85ff01dc1a182ff0a4b010456480ef16c90bfe20782ed06c601dc5828c15068600ac139828503aa2b245da835d08ee065c09988ed0cde06c471c82f506520cbc7198c0880ef01dc56e80770686149461a802b162e14a45e4804105fd1bee1a28f228a53064c685866f04a214a463d86fb18a2014419780668a53064c685866f04a20cec29446fb8326342c33782511e0214a62658b468a4b010c56e82ff81de2dda104c0f118d101de2928273050a07541a1807704122ac40e38ad505fe3c8c568896506ba14a4566847900861dec71b86d30df62b640ca849d0662131a37dc35b0816396c37d83a692cb082403b834304e60a140ea8ab10a4a0bfc7918ad115aa071c01589650a521dec4bac66b0ca62ad44b6c06900e9259620782ed06560d8c4b642ff86860824558840f12ca0bb41ae836305fd25961948529159a11e41a6833f15b22b440ca849d1ece04ca17fc32906860824139828503aa2ac40e38ab50f3203dc41b8acd00862ae417f809912ed14961048273050a075455881c7081e03dc29282ed06ba0d8c41b843f083225e2292c34300ee082455881c7005614a4566812300861dec1a58f2315a20b8c4af8ab500d214924afc05515691dee23c8c968a4b25d455c420980ee0d0c01582090a4a2c2c25b895f162611bc0d089650ef638dc71086d3065213324b2c04115ea12dc710834501e22c3a4afc2090a4a38d4585452584120d0c0158965162606742928333161e175c593452580562594589805100ce191c35f8e370a4a2bf423c877a8a4b00ac07d80fd1c8601045848af508ee14940488b0f0baa2c7a3bdc7891cea2bf2104c077068600ac139828503aa08243bd895f16862596028846f03420cd47ca495f80a2) (ReplayFast.packedGroup 6 0x139c020813f15720ea41c8c3910446265a273c55501f603f43dd802885e709cc1408d2d05e61e02250c2730502069469687810b060bce0208230826f2b8456081910aaa120456082f306b6147c273847f0386048c2f6803905c209cc1408d0b0cce2bb42f884a115ca08bc3198221094604dc56882ef068e256a250c5f115ca157c2e58ae885e711fc64b81c3007225d205ac07709d6152c05a84a105e51bee37d8333065e30b237dcc290672312223cc27308f11926018802d15f91286240851d095a09cc202827b0a7618542fc85c70c1d0bf60c98d0a85e701dc05a8bd100de14a45898ad9186200b40ce82f3178a342c337825105fa132c5a142fd86520cbc7918c4c85e72b640ce82fd05e6125c25b84b91b162fb403384a10c890bce179804b16850bce2468edb06b613ac2a5851d033a2f44618840504f6019c32386bf05ea11ec64185f10df62dcc1798c650a76192430746fb80823f5a250c5430d9e2d0a05ac07700de14a41428273039e128405a8b13033a152c17e86fb005a1cfc25a8f0919151cfe632848d024e152c275840504f60a042058c870d5a313417384b71e4611ac29d85670c1e17c41b6851a8d5b014435686f48df703f407d8e431862123437d8c4d005a1cfc643819d094e014407d80f900ce191473c86c3183a39445ce473f8df63134028802d0a9613ac32447338a963b5a324c2730b9a172464185f908f6146c0ce835b0e7d02d6250806f04e60a140e782fd038202d432485cf0e65192671a80770a9613ac294840504f61d6c30785d7095a2c3c624802d00a2067403386490d163a44101475b895a14ea05ac4ad00de01dc275854b04e60a140e782fd080a09ec1ec873312e6102c1ec84ad01fa03ec1398285039e390c03b848d024e152c27582810ba20e8c2b3846b0a76005c2e884ad00ee09cc14281cf091a152c2758615016a146a399c4ad00de01dc275854b04e60a140e7848d05fa03f407d8e43024e102c2e585c7074617e428d8733005202d605a8dff12ed02d607d80f7029e02d427187f30ffa1f0c3de871c8e6712b409380171dbd1a9e2d3853a894314a4037807704e60a140e782fd01fa03ec721812708162b3456c8e3509422b5435380290082051455c83a507161d6c56a8ad101ee10142058ae9079a0ebc4fd809711151a9e2508e35095a03f407d8e430d4e2b140d281770e661d6e2e58aec8e6703ec202827b0502102c07c86db879a036c12646a789422b54568840508161a9c36d8ae9079a0ebc0c2875e8db72b54566840b0b8e0e8c572818507121d6a353c4a115aa05ec7618ae91c262bb2250c4ad091a049c2a584eb04f60a0420583510b9e139472c8ae904963adc4bf8ac485fb03f407d8e4306523c8c17e8ad1159a2b641958ad5078f175c57642fd85fa0cbc19c8c4d0f62312217ecc2918620ccc61685d7188901be03b828501f609cc07e82fd00de0f1c72181cf17a10f1e1948f23012a0cf419d833518790256568832d159901be17e83290a5201dc1428273078e073c250833d06760cd40378b0f16122c2c1b08d5717b101be335806f18720d846ab878e80f30894474406f834202540378bc100f22d0204acbb900f22cea037c1a104e60a04245899106c2010c182839b046a01bc5ae8b2b00f3070c7d4873300f101be142827b03ee068426080f7012a070c59781e10d4e01bc04b89948d4f3bac4134095805a068435386511c6e1e5c59780690096078403887710eea254404a86348d4f1a24071807904062cb47c187848cd70684207840508162efc62a84751f52126471b8f1e89430f1c2948ab115c22b040e181951f5219ac345807915690f1e17e852900ee0a1407d827b01fa390c2508ae1159a0cb45688ab503ee07841e3817b03123ddc56243c781fa03ec09382e70052010455c80f71cda0f1a250c0fd01f6390c093852900ee068419d833518520b9c01484a10aae3112250c04116ce30e414280f704f607dc59d81e1078f2404425813f012e266a17ec52901f603f435382fd03420f1c7218773005a209436d84a1093a0144033864504a239e436c87771dea30e23bbcf0f1da22cea36dc82505fa14a435383c70ee603f407d8e430eee06844d78c210db6193459349af8a520a1413d83451c4212fc0f98785135d30866368f0f18592c9e01684cb00ce2d040268b271659128601680fd01f6390c0d08c5518523c3c23986d30d7e0bdc1c389830941209635380fd01f60f1c7218c21187a0bf42948773005a01dc3bb81a11d6a209437d8c5d09722f940278067167e19142a186e298bb11cc7848c5d09363a7c2658b3e904b1a9c17e83c7184203f407d812718920b9c014804110493ad6275848d024e101413d8eb518920b9c25b846b064e14ec2dc860e9d6b1bec6304c3d985a1bec6144c2185fa14a435383c70ee600b407e80fb1c860684028806704a21b646108c2d1d5211c461e85d31889308617e85290d4e0f1c3b981a1005a3e923b9cb0f0ee614a25e8c48b18410f1e3bb852905fa068435384c100ee0f1c0168bd11dc23bb475a8bc09ddb0d144968eeb9c3606aa5e8c49d00a20eec0338bc104a21b642638ef508da11c45dc8bd106960d844d2c39b06090f1e29481a1161e2bf423a80311d0e14a40d086fb1636126426383c713493b860d0840f080a102c5df83b90096)))) (q (q (ReplayFast.packedGroup 6 0x5a429483b115622b24142827301f2075456e81c712d202fc4574529850a09ec0fb804702be01745588ac90092003c34f85290de3070c3428ac08a532f44566832b157a0ec41ec840508160c3c1e7896f0a523bec1a9469f850a09ec0fb854b09d6011c0b6815f00ba2af41d88ab100920074007801f04e60a0420581c1039e1234744814f0a52146c2be85671e1217e2294c35b06c22b3401c832b12da193c3298e790d4a3cb418b4479808e017455e83b107b21014205830f079e11e45708365137911e6023805d157a0ec41ec840508160c3c1e7847915b20cc44d58375139111e625c83d9080a102c187804700ba0f3c55e83b1137a2af41d883d9080a102c18783cf15622b242948479135519be5648185008e054c13d828503e22b240ee84ab156201a40248f310de219ec2a183650d261b4457085291d962ba43378ad90de62b942e28aec8cdf153c2a0860715d914a61ec830f15622b241428273080a102c198831115b2153c25685411dae075456e81c712ae12862d783cc88f30d342a78acd078f3b5c3cc8adc86470cb424e8ef485ff2c4c0e18bc480ef01dc5844145881e10142058b0b03862efa05ac4eb1da9027630a85f880ef070c5dc406f844223a2025c48109d6151c23c851c808f01bc29480b5008e2c4c63f8ad900ee012c0a28bed030e013c75f86750cf638dc1288b43013a25f4021804118620bf45e2414585ce03ec07e8129097e00a4021804118622f140c98d0b0cde09445a1809d8646132a025c07700de011c56c8529162602d463f828501f609cc13d80fd013a07dc5a181e1028a012c72181cf178a070c77588e6809714a4037804715b201dc14280b504f602740fb814516262d0c63f8b731862012c70d8bec80970b84034804b005a04947bf8ebf067219d46328635064202045ce414582f6061c7bb8bec813b2dcc1a280f118c901de0378047016a0a1413d8c4d03ee01bc0238ad9016a31fc5898529013a04a403b8c31065e0f1a03bc529162601dc14280fb04e603f4172848b1c860d8401481cf0086051417f8c6506660f1e4af8b4285ff0d2c4d2414596e62f140e1819302460144171802d04e603dc1408c83046a11f41128f7312ba20d4049866700da003204ec0b500de011c63f84a315b201442948b13005a0a1407d827301fa2fb40c381df02ae19ec1288067065e30c472181cf178a06ac0e18782808f02d42948077050a03ec13980fd0902155402381cf1c8602745588ae1159a051434f8ad115da38e419585d715a9051657080fd01f6390c142827b096612c4257897d158a07cc02081df078e2ae45748ad1159a10142058ad5079a0e941c583af138102761398285008e073c03b8555090202d4294827b03ee128404e835105fe39642728785096223e40c3875e813b12842948285016a09ec0fb80770aaa027425984b10f0a1d7c39f8187120102762508529050a02d413d81f701fa03ec1398047039e390c09b812700ee155424080f708161a7c39f81750f0a1d1c014814500820e943af8187009e209c479806711fa191404e854316f63e4c595475f96022fd45f2895f16651d1e3c287470f66061c5fa8be506ca2cca39fc0b5094214a4142827b03ee03f407d8273008e073c093813b034a00a43c286db89c61eba34fc12701f603f417383470d3d128607e80fb04e60a1402381cf1c86049c03b855509020ca425086fb05ce12c434fc02902761392250c0b50a5209cc1428047039e01dc2aa83291cb21e1413d81f709020a0417f84e5095e25f42eb824b028a0b7c0ce88f711e6095447a42ff80ee15541398285008e073c05a85291cb21e1413d81f7024e03ec14080fd027604e4014879f0bae173c16f824b0f4e09543d142f396122c2c5878ed31d962c7c2e38b22826f00b40198b08808f02d4142827b03ee0bfc05a807705e604dc2948e35094206743c28046894303ec139840504f60a0420580f90966387416f85cb0bae1b6a023c07705e604dc023836d06de38d434f84a10df6069c47c469f81f603dc20580fd024e128437d87af108226b447c8029027e01044c983a5012e26a41f38b6e894309cc13d85d705bd0bfe02380f701f20dbc090404780ee155429082ff01fa03ec240851f08c6119401482f3016a14a4142827b0816011c250804103e60ea43c289b70836270a292c0f51859139e62c8c9d1da22d3a023c27305020bfc117807705e603f407d85550902147c23184650052011c29080f7081611e41d180b085ff09ec17f80770aaa14842f8827301ee03e41b982df02410e465918c4105fa2f5217fc0770aaa14842f880fd01f6120428f846308ca00a4015845905e603dc27285d502f6171c2c1858105fe1284058804685ff01dc1798137016a14a41c88ca117ea2d2c25482fe872330042528b5505ff012c367867b04a238d437d806685e71554240840b06c20d346ab83050a42149417f41378a5202d403b84810aaa2ac409b851d08b203f407d846508c600a417985d115d90bce570828504f60bcc55a81f703c22b94139828102ea0694560822f038608844a842f3959a2b9423d8ae1050a09cc13d828108162b140f981df156a014c179804115720ea4118839085e72b145608fe51ee61a7c75f4137959a2b84142827b026e12840f984a1158a077c57685f1024e2b342058ae505e6) (q (ReplayFast.packedGroup 6 0x89607180db174105561078add00820552107c095041e31ec1a880bd15b9083e56e8127012a03ec07e820f18a20b9c1a2802918d2017c1e3420f8a2212740628c3508e602541948b17041e2d1a0aac0f116ed031604a8add069602f607a8c68812b2d1c0628bf1017a112461a8047001e0a14139827b050202545d0805f15ba314419a833318f631a41a78ec916ee324c0aa8bc903ae08d41128c1503e207743c4895082ab0d3c1428273050207541188e96812b2b742248c35008e003c07180eb16ee025463440c5817a112461a804700c201746288add17420cd41998c7b07a231a205ec449186a011c024800f050a09cc07c847915ba0554030805d168e31445d082e3182a075458b802d099601a432386451cf20c4c0b180c50e72230405e8634862723ac7ad8788818b0b8c024816302be031431a844b1dee1ea2062c0c5018e267403d831282ab2d1c5f88add08f2011c0aa8ba100be31442558c15162e22b4367415597e22b7423c80470092305458b81dd005a132c03481550c8911e656e851108f231ea288c1a1182911e6023800f02f60a141398c1503aa064c7b48bc88893305456e819d008e11e456e8033182a2d1c0308c510892012403386470c8a38dc73c8ed1191e1444222849d18f6153c72c8bc90f1239d2288c04708f201846288b4708922b74019804900ce191473c8ed1191e094436c805d17420bb42078f1318d210fc288836306f114462a78ef518f511e660a8449008e01245f88add0066061c23c8c5109563fd223ccc1517e22b740c380330892011c024805f168e2e840ee80670c8a05540348b1688932b741978c510127011c02f8092888f03ec07e812900c200a21e8c34f01c62dda1e3c0eb1741055609286550a86055c0aa807d08920314006431980821e02103cc11066a3022101c0611eed02ee340869c812b03ec07b8ec480db09cc14281d50a2209ec023806103e2017c02480f701f2152c2ab80950f0a00b410188a3104e1d043a288fb0d1201b431a80bb175908167438b12826310fc0904095808e0124580807f1635024e0748ba08007000c55a40819e1202da03fc1df0ce63afa039c481003a007c140840b095a23b2001cac9008e000c568806100be09ec14281f1158a07740398abd158a09ec1408249030a08ec47a407380062b44039834700e6000c568804700be12c4202840b063e2bb42e585d707a101ce023800315a201840d7404b9c7600d61b081d4800701cc01a8ac90006078457084b903b611e456a82e3156201a4023800f050a09cc140804b034a2b6403f849313220d2c1858ec903aa0e74118815080ff0c3c5668093012a0f1a025c04700ba2af45588ac90092103c14282730502073c56081c300fe2ae40d8834f159a17540258ae5045e2b741b1822106ba257203fc0370386048c0bd8081001a199c09840739592000c558828504e603e403981cf1582070c0c88079914201ec4774073806a2b2400181e115c2076c7b1807915b208e425c804700ba2af423c8ad5061e2ac400f8073159a0254049879915ba13ac246853d1d1217fc2ae85bb0b4a2ba203cc04700ba003c00f828504e63da429481d4800701fc023803502be11e456a8ab100e62b3401c800280e72ac45648047001e0a1413980f7050226441a58ec71d92075456e8ab915ca071c7ad8ac1046a064403c4003808e2b24558847915aa00d402e8abd00fe057c142827b03ee01240b6801d001e007c039836d000501ce1878093159a10fc1bc832906a21e6456c8add08e613ac10286670d421e5c0398ac1070e12343ab851b029e2ae42be809115c9081673c86c312c9024e566854b0a9e2b7456c80950f31000e566804715922ac4187847915aa00d402e8abd00fe057c142827b03ee012400182e300d2003c207835b06e20d8c102820712da193c006844702460bd40498ac0840f070437842058d421a940068653024601d456081c10d09000e21f80690092003c07b800301022ae43ab8ec7073e0e1c5668ae508f601cc79a86a08127396404a8ad880ff11e456a843f008e00d402e8abd156201a402480f701f2048416b820500fe195c358809315c2128c79788b48127011c0248ab100d201fc32c868d006a2b2425c80931dae2b24558828504e6075456e81c712a9081623c8ad5087e03e407b812105ae011c01a805d157a0c3c5588ac906ca2b8425c820501ca2ae2102c43f001e03dc3ab8ec7073e0e1c5668ae5007211ec03986a50ca61a2c0498ed715ba071c1ae896c8127152c10281c715b901ce56682f705f20ca404a835b15b2153c1bc403588f22b5418782e3156201a456480470092003c14280f704f603e456281f100c6049425581dd087e048416b831906ca2b8410385410cde037411c815b0cea1afc34f8311006a2ae43ab8ec7073e0e1c5668ae500723cda01ac651006a18d4049807100e607040e381c306b62b74560848d1db51a7e4238419138d19be07c80f7087e0484202827b0782188430742078a9e081c0c48ad8863307742558e8300fe08e432b80dd0d620c6223cc0470cde2b1402e8abd07620f64202840b061e0f3c5588ac9050a09cc07c847903b60784570869f03aa2b740e388af00f6260234fc4b90e6514a6275827b0502120474485ab049911e6023866f158a017455e83d9080a102c18783cf08f2) (ReplayFast.packedGroup 6 0x4da0a2c01f0ae501b6049800d00ee01b404ac4ad09d6151c142827b1ce6011c00e8481095a007c275846b0a8e0a0420580950ace15e42ba81ef1d16147204ac01d090212b400f84eb08d6151c353407980d2078a036c07900a2082403386450a86011c039800d012a01740a284a300d9051602880670c8a39e473e8317028a2e941d8835118d905161b28b2d06a20ec45a0407981260034023807900a2082403386450a8601cc03b85550246025402880670c8a39e472c84490c8e38dc35f830f1f1a139c2ea85c705e60e4468586ad18590256187820f0f0a182203cc01d003e12042758547095a11ac29d840504f60a0420585a70c1e17442b34073812601dc03c8c09012a00341048123180a01cc1a88c0d0066051460440738126003403b8123180a00cc03c8c09012a0144104804700ce08143228c0d1cf201cc60c8ed1166d0816019814580a225ec0334123869a1aaa04ac329065e1d4a03cc077012601e404a8c0d06720bfc602409580f20ca4023805f171e01dc00684b101f603dc0718b65015e0fcc18f4079808e2cdc1738077088e2f74027800d0412024c03c8c0d069201cc60c8f7f160901e6023805f01d62e3a03bc00f008d01d6202827b0c321842036c0e917490036036800d00ea31345858b3f012601dc194833b062630a203bc209071901d6049800d091a01b40238049001e082403c8335093a025402e8123005a019c73e86470c8a09443288e790db201d45968f13168201dc5a589910eed01de02e8b2d0a4e01da03ac04700ba024c246801d001e007c140840b00d20d9403b8ba509d612e42a58e890a7e14ec0af814f029a070403a835b0a362eb42be86070acd01de24e804902a6024c246801d003e09cc3618f1317fa05141028c6d185a31cc275854b06c201da102c15317fa003c0498991187231042a58f091889051624e82091de9048e0748af8812b127419a80470092003c1048093050a09ec0f88123026e00b45828af116021b8c37f867b16361a4c275854b13220c5c04a8b0f075e2c8a091c04700c6127419a8049041203e403386450a8639e418b83ad024605145994123866a127402380490412019c3228e79062e0eb412886d90a86191c35f827b050a07c4031800f01f23b440918bdd028b3a04753412384120cd4049840504f63c443af84eb0a9614fc2a0809517fa183c78586ad17f22fa42f889910a362f84063c35b010311cc17a4079808e01240078209012630445898b43005a0ee403386450a8601e45ce805d17da12ac3674079812630445a18b13008e003c1dc895f18fe0124104802d00ce191473c800d00da02e43618063190e12e403c81db191613ac30385490a7901e6049800f0772257c63f84b909d601242468079038205342a5815f0a7d01e601682091e06019a03bc0810a350036036804700920824049828504f603e4745864900f2019c32386451c6e39e40a282e300ee076c0f8816900ba057c0068c11178a2c4c5a18b9d024617cc0e180690c6a111445080c7062d003617180470092082432480670c8a195473c849d062e08145978afd171201a403e80c701921d2c006420584120eea0a2cc4d181205143598bbc80ef011c03b81ab02ce01241048649012601b403c80670c8a39e4102820707761122103c7330125081602381ab02ce017402482090c92024c036807900ce191473c86471c6e00746088bc516262d0c5ce8d0b0be6257c3618c3108fa31fc6438561190501e67458047001e081c1dc8c4d16160cec6148bd10cd501de3248e8b00da011c0078209012603e403b8235040a0ee40a28b3f00f2239a1dcc33506660cbc632899118610816104806d0c9201dc2078405008e012420580670c8a39e41dc820508922efa1dcc8f906e60db447f841511f5081632482351d16011c02480f9040a0ee40e18079168511265978ed1179908d61038c09166e304460c849906ca39f203bc06d0c923a2c02380490412024c275854b17a201dc1038c11180a019c23986470d7e0bd429f835b089e3b6a03bc06d0126152c1048e8b01f2081447888ab038624ec597406d808e018403681ab04f60a140f88049001e0824049822505fe01dc5f68bb117ba2c0411a8be085ff0cfc3554077808e012403b8c1918fe2f3458d8c39046b0cec1dc40778c923a2c023804907a219ec1288067046a079c473844900ee0cec17f444998220cec60243d1894a3afc234815680db011c03081af00d90f1e19f8312846b2d0c19d8b3a80db01b46088b05008e2cdc0308bdd0092082404983c71efe08d460c43c786520cec1898c0480db011c0078093091a05340e0827b050a01840f88209046a1e14036890086270d8471d423584f6011c142806103e2024c112c4eb096e152c29f4209800608240ce80e9171d0826001804700ba0822107c75f17b908260c5819d17b905567f28bdd176a060456440c58c763bfa05ec3651849025625a853e81272b740628c3502aa2f2423f80950652024c628820904a21b6405e835118f6066c75442098126314402880c5186a05545e4803f012a0ca403381931829055604a820f00822b745bb815518a20d14104415595ba0254194815518d20d4463d849d046a191473c8c1d075a083c0208b7715ba003c07d80f9044908d604a815518d20d4463d820f15ba0144015832916d5))) (q (q (ReplayFast.packedGroup 6 0x323a3c1e71b05159625d8564852706cc149863085ff0b2c0ae82c105fe1d1c12548b5955622d44c54205855608124dec2ab0aea17e24d7c2ab051504f609e81d29357123428d49978b5e265a32dc65b0b4126a60ae82cb1cf51b562a581d287070e0c2b3409b8136223227ec6d509f92696093812903511bce3798aac933b18a416f46f38de6272a10bc2170499265e1f98eba9327144c2bf85f48d5b0b3c35649818d8e17e428185131ea525fe258846a92fb16042fa497b89b606ba4bbc6150d9d035616680d492e7138c0d741098596057408486650e0e0c4c7dd85950a4e3f02084c2c1021202e44b9822492eb0b0c31085b11be125ce13f82fe92df1874367496982ba3ca4112414f890e053a4b2c21912bb15dc73144e78906164a15cc2b909cd255e0228f5e92ab0b1416f45858b0a11aa4a8c2eb05ca0e8a29ec0411cd5072e14681ca8a6f14dc29e493b897214ea47ec475026923ee00780ae91ef0a9c3c485fc91df39ac41348ed8462010411748e78f1217da2c7c2a70b1e17f246fc30101560e92462c363080e0ea2359c6b31422097c48f48c1831a335a45ac4fb150522be0dd8f1c915b030c05f88de9157149c0fa40d181a23eaa451c4890a39029605288a1829208ca445c12b025207ca43ec16903e9211e15284a4904f08b43cb814c904b123428e480d82c207d23dec2110b0e15e423c43f18bd63a1217dc37b07e20bec1d147bb81a2032c01447b38f6201740f845738bd215ca3d8c1f703e212e40bb47ad854e160c04e469f81ee3ed434f84eb1cd11eae2c186151f9919ae152866a8f5337b43d3c28d05b1193e2c7864e8f471624327478f8b121e3a3cfc2cf1f711e5e116849104611446108851087bb0f74135478f81521e0a3c4c22f091a18023c2c7070c091e0e1f98df88f0310b408747778b62093206ac42d01aa043a3bac2c90c460b7a3b9ccc3033233423b8c5310c191d8e20483a48dbf10bc6fe46d58dbe1b5234fc5e5041e39a421784b50d3d1d7e6f182de8eaf1174231853a8ea7005c01380ae8e9700640b847478b2a02e47554745870216a42bc86088e8334240ca8ccc8e7f0844124473981ce32e2399c6ff033e2b6a37fcacb0346304a37ecbdf03162b2a37bcc8d03462bba35cc6650e0e0c4a064c2c10576032435c46f38a562a4a113c22705151bc610885b104951b8e7b18fbf0c191b3e2d8820e8b37099c3b145998b32166c3198f2a8d87003c0b846b384ce097448b46b19d1e15c231dc42f05aa18ea356c5c10c251aae2c186a78c4a3f32104c50f0c4a0822352c13903a51a862c381410465055e734852d02ad1a7e6fe80b68d3b13dc2f881cb025e08ba346c50d0d8d1a2e16986898a6a07da340c16b1c1519ce2f581b90515051e15181470b0e08ba337c61d0dc919ae05281028cb301740ba4657813e02940144655859e084426e861d0be61b942d885ad1cce14b4298820f049609340a28e89004e036a327c2a51d3519266fa86611525191e2278ee88c771bf402e810e8b4b09fc13882850b4918d613f8271045d186651580c11189182610a8566818b03140484601845e08c4020814c8bf72034407846a8be708542bc8e608b7f1084212887c8b7716bc72e45ad8b0e176a0f4c661057a07a2297c5bf0a5d169e0af81f48b4b38147a5828a8ae708541454561851638140dc846a8abb051c0e940218042037a2a4c42f05aa184a29ec53908d514be2dd846a88ff0fec23f452985520752292c5371f111446166828a89cf032408444cb854612960548102894705040d8447f85f60eaa23cc46b08d205ac125444584221112234c5ab0b6a11aa225c2111ead1126297853308d5041e196810681270cf4049444788fe38f203ec33700f90d1e2c48346888b0a8c79943bb83360eea029c0531e610aee15d8dd484130a9c104440f807e3e3a205c05b0c11101619c8ed2812300f404843d183123c421dcc0590d850e460228f5a864b0184192438d808a3a5a1a7c48d029e0d260538102868f084474d43138582180217fc15d1d450bf621482cf0c1d0bce26f813685032c44587841084d717ec084423581820422112c2cb1a89083e21782d50c1d08262c185f6840f0a8c6f2822e840b146436341ef85a614d430641e38c1e182c157852706d6042a0acc5ad0ded055e16a842f1cd2183c29886f6826f04e40d8413185aa3c92083c49d08e63aa401986d30da21afc73c82f701fb0f7460e40fb9c52041a04ac04f1eb1024e2398e0f1da501f60c68f3a80f339fc0ab407784760562006c5810bf1000e006800280e7016c37f406d807e11fc73a400d812601dc0368079001a01cc09186fa80e701cc0064079801a01b403b804700be024c091807300f20ce4292407981d22e62039c27304f6175c16f80f701f204c2036c07300ee024c0068209050a03ec13d80fd03c601b41738447068e07c411287850f5600a4024805f04f60a140f887850f521eb414080670c8e19142a1865500fa0f445808b33171a01e4124899c80fb103c202840b16362fd471f826b174901b6202806d081e102c049800d00ee048c6148b0b00e6078c10480470092019c3238e3705fa2efc32286550a860b84142827b167e02540348c5503ee0f440f08be500fa069402e87411e8a2e52036c00d00da00b4017813715ea0d3c7f641e38246) (ReplayFast.packedGroup 6 0x312a5dcc5e70ead1b6e143827d0a4e077c0f986da92a700b42378952976b2f8c5f383c717e52eae0748ba29753013c6f444058a762b8a03bc04f05ce17ac2f485e7024e25b4235846d09222ed45cf80770b860ef4202407780ee2eaa202c49f009e01dc2648b9317522e6c20286d2973f03a45cf44058d7e10125dac5e90bce2ed46448c330b860ce41de8c66976b17a42f3833d0676310c6178bad877a170a5d0c335067630aa5cec39d16e92e6623784c4972b319c5c6c33515ad2dee6318b77988e0cbc5774aed95da2b5c625832f185d2bb65768acf066630aa576c32b06722b4a4f4c5cd191925b62f585e9024e0b94249846a92430b9c2f585e9024e24842358497096e3bd472b8c3a92ab32447878c369243123424888b5093e3b3c5fd48b59caa3ce464a43d19cf2150c1e88bf71da22f9a3c2cc4f18660cbc56d467788e611c461f40798312016c03c4653838a344a2a6c62d12a9101e256854d09c9031611180c480f3127c03c42bf857e198429586650f090f2610384af09c90e661538fae846f22d44908cfa821b172c2e7810d046e0ca45ce42378652101c6e0405380a625b43298676821b172c2e78207065227a4021830b06120e641af82371a0a2bbc57680ed08220434660423781ea03a463c8c771aaa1044086c43b0792043411b843093d327a468280f3197127a607a80ef1a8524866dc83391b9d22d645a8d05065e370245ac32b066633ba3afc74d0e9e09543a4470382fe360a26cc02d09b11b8602784d9830e019a1edc35d00721b8438142f99d7a07c2103c20709b6135426c82f9125a099c51a42f98b96173c2e384d5090a136c10382f91b820f6c1338b7687b724841ed89450b6e097448c43db87b62e3217cc2f90b96173c26c83e9080f2e6468242f989b6121426a85c70b9e0be41958b8d0b96173c26a84db040e2ddc12d8b7b0b96173c2e384d9090e22d42db8211045e1d7c4f481911b3d0be62e585cf0b8e121c26a848109b6081c2fa8407116a2ddc236825d16f608440a3826711e2377427d82f896f7099c48c4b779242019412f8a130b6e29341f18d04916b135426d8207116a277c5b9c267121922d613288b493d312142438d731ada0ce466648b589b61354103826312411d7e136826f07960c941244407840e136c26a8a5504ce2532103c48109aa121c26c85c70b9e172c103840716e61d7c5bb826513d11d7e5b9811f15560fac0328cc703223372203c5cb0b9e171c2438485040e101c5bd8ba10712343c0cb8d7a880f2e5410384850902135424384d90b8e173c2e58b7b0ebe101c5d28a5d06de0fac54d44078ebe2dcc2038417023e22d2203c40706c52e865d08cee880f101c1d14ba5930a13ec53b4b95840e120424385cb17292b065608a02972b2e546864ba1832e35b25cac1971af12dee6b981911b4d081e26d848109aa121c26c85c70b9e172c5bd820706de2e5247dc01b11f51d7e14e875e973b03d4677832b01da33ec1e58cc097330cbc0748dcf079635525cac4d509b62dec5c7c417128d0be66b98ddf007e3e3470882f8840f047c496894707d624dc6ee8d731bbe13ec11088f1040e24325c6c93f07c60e8c1bd894496f7136c2e384810b962dcc26a894c96ef0a6c58f82de96e70a842fb4b6b87de37e2276cfe30a3617ac2764b678c523ef2591c58316452d962868b4296ab0a84315868c938318a44e04b4f85a618325a5c4b1063d2d1e72f8434968718944be4b2d8a063e222c5c5130b1617f21b5c07b06d52ad6596833b066a36521a0c17302e2113c1a045bf85562ad2292c1bd0a490e0e20b85be868f0afc6f34285854a0d1a10dc21b070509ce142800309ee09cc0ea4b4189a63ada566c5b7079919a62c489511fb63d1c33483aa87cf0f841f583e714b52b265648d231a56077c6934ac9959a2b246be4495908e04820a4c14909292cfe0cf819d03223322416c419082a20b259dc39b04612cde1598234966701747504b2f897e11aa499c415082624ca596cd99065e3672595cb13162f33a458b8cfc964f337c66c832d19b52c8e15385fc963f09dc136822e811302240574733824e2c7a37fc7330dfd209e00982130146209a047c37f011d144607c85108e6706743994afd8ba608c256ccafd15b12c4e5898dbb065e371a58fc12b03a12c6e5898ce9162f0cb46784b13866a0cec6d84b0f882a104c51b49b3882a104c4d94b0b891a148a584c483090e08ba524c41708262922582cdf70f4d21ee20c8415082621ea580c4151003104c400457d854e15f42fe4afd833e06740c28cd095cb049c572408f8426023a57ace3b15e92be62c8822e9103105c20c841511012bd61d2822b07451586151856095e31d0c0ff873c95d3105c20c8413111d184e136861295cb04a40d34ae189160c1256ec5e704223cfa3b9cadd034606343b94add9ab605fc0cb877295b32b646bf81a3199d2b660c5818d19bd2b5620b841511b12b4620b8415147d2b360f081dd1b192b260f38da4958b34540e48d6094f3105c20a841314f116166a58cdd01c634e2010c019004115de2bb8584958309944a348ad841a0a4a30cc8ad0c311a7e16a80f70bce0ab4702869e957304b4012801d01b6094a55ac5150afe17da558c2a9020528ae0818101039d026e04b809a93f716dc06d49c785420b0c4ce49c18542)) (q (ReplayFast.packedGroup 6 0x131471d835b00160e440e086d30da21b742a18ee308060b9c09385eb081a0a242498565078e020c6358eaf06422e8a1decbb517ee13a427e8b98864b002c617844d187e148c5f180e100c20c9411c8f23075a0ef461d8c43093213142af8f4e8a47127c02784c50da2150c78a8239064202445c9824318850bb60a1830f06520bb427ccc2f0cee11362e98c4685db002c4ab82450b121ffa0adc143159e002c1c8828704ea0f1c0ea414382860cec093815b07720cdc56385e90bd60b9c23584b708061034144856515d62b5c005827d05060c8455f825304862b8c563828704fa07cc565818905d9056e0a1833706760ca4092c491091a11cc170827d05063db4024805f00c22afc5638ad715be2b9c55b849f0fea2b8c27481e7024a2bac1248090824b04942af8243089a19f40ad4143871a050c56d438d824e121c4bf41438672050c63342ed83be23d20a1c321173d02462f485e709762eb2043c0e10e6a0c92005c08701220ca475e80910016021c0d28ad3189e0cf419d8c4b0277011461540918016021c0d2817b05da16643268c4f0276123424881430282314c62d86b5099a1b4c35f838d01220e1c74e8b6c8277166404381a5001619346278473181613e409d85230db51e1e2a88c628db7314c2f5840d0bd22c341b183db038e0d7462b87871d11148e143827503a904ee04381a50016193462782ed0b3200cc2f585e50db61b4c35f838d010203a41c3835b01de2e5c2918b6d026e04ec74e46db8016193404381a5189e05ec266464d824e021c1dc81410286124424684bf0b3213e4176817b0c9a1b6c04381a505da049c1dc849109f212fc0a181410c9a2e7a36dcbab0d6b133436986bf12a603a457d464d881238c41d18e9d1789166627c82ed0016021c615856d897e03a407a8b931c6230ba27cc2ed0016021c0938493077201145de43b98bd617a41738b2e85db002c04381a50bd617a40938adb15a60b9c25f806112da11ac2488fa302f62b9c26686d30d7e2b3c56b83d500722aca017c53b0aa22bba005c087034a05ec2f585e9005e2b6c32684cd0da239e40058acf05ca124c74484f88017021c017800b15ae19340d2830f08120bb41a983b909222b9c1d1838914ba15b42f143b9805e021c0d28adb02f6002c18782ed06a611cc32684cd0da61afc17185eb0bd2179c0938aef07722b7c2b687fb14d21fe4744846b15c6059425e84e9142e1664575456d95b605ec26686d11cf2154427c43b98aae01662f585e50a360d6c55980390101002e3268087034a00bc56d849d02f6002c34986d91e722b9c2e98aee8017049c2f485eb0016021c01781a515b6193402c8abf077215b4235802700ba037c55b815d1da21fcc571456d897213e635a8ae2877312741d6831705e3015455b40598c9a00bc178400b810e06940178adb0db62b3c239864d093a2b2c171817b091a12440a1814115be2b9c45a86d30d7e024455d800b062e0eb402c8abf05e30ee457585cd15dd016635f809115761ba437c808515d602cc2af83870ada0bc417b84f9000a1aa2005c49d00b2002c3ea8abe8db7193404381a5005e2b6c0bd85eb0bd20b942498e8915c613343688e790d6b3b4455b404584ea0a0c1a58044862b0c54122464d810e06940178adb04ea0a0c194832d06622b3c56b8045808a091218ac39d167500be1878087034a09d4141802f062a0ca41998785048a319c022c39b073a08c40224315810e06940178051061e0c5435a864d0db600b458a4315805e021c0d283150bd617a417284931d122bda18ac087034a00bc028830f186600cc36d86451cf20c5457bcc8113d33b445a2499193d2322236dc087034a1b6a18ac5eb0bce12e40b3c53b0aa23232017c17b066a1334043831512da12f40b3816502f60cd424e86d11cf230741d686d904a20144033802d005e2bdc05c899095ef2c941dc8afa93232bdc7228afa862b0cd40bd831500663e9218ac315187e03d407780e9185e2da45c9839f1c5d1be62f485e7097a091c2e14315866a1274028808702f6264479c86d11cf2307418a83ad0bd6179c07780e916d22e4c37c805d010a037c4b48165167a15141b28c3a932305ec19a805100663c1c78547f38bd6179c2a2438d88e60cec76c4045871a011414382750fe51ffe2378471192a0f1c62d44d997de013c6098c811d7e19ec12884d916291fd62f5828704fa179c25b81f10a891fce4c881d480ff25b425b8c810382013c03f8c12810f021c0d747d5870e3a7236dcc4f02f6019c1948785066603bc1228b9d18cd101607a8c66810f134c093848712fe10142f585e912da11ac36d8c2b0066021c57685d718c51ebe2ac8c62810f05ec04385cb18c5021e5f3804f18be021c76e46db880609f42f3828308121b6c19787f304961ebc27187ff0faa08f42ce8c030fea175c1e647af97fe308c143827d09be138c5dc81f31946077c3d747f38db60cbc20485cb0b8e173c27183a30fe631e41c48ca88db71b6c62185cb188d1b6e5f1817b1dba19ec34986f5185e175c62344059fde049c56d848709a625b4567897f0bd617a4235840509c32bac2e58aee880b2b2c56385eb04fa179c1418595047a092c5e687d50db613842024bcd85da2bb42eb8aee92ff17ac2f482e712fd2f2607a8c70978b03d40778b70978303d45f54bbd81ea) (ReplayFast.packedGroup 6 0x24b41a2807f091a00b402c835b00660bd203fc00b18d62b7c34a809300fd0a563688543052a0b9c14385e904ea049c25f8fa703a90a561438275052a155c0ea42959806077c04a8aee831b17ac2f28b0a81fb17ac143827d0bce14ec2a084b903e101e60c68bde805b17ac2f289aa800b002c002807905c61274016810101fa041c7378aba81fb00b4002800b02022da40788ace805b0b8c24e8079000a00b418780450cee0bb426486d11cf20a5407e8ace852b0f6420483a305290bb61718079000a041c176838915cd0bb600283d908120e8c03c802d061e0a56022800b05290b8e03c800507b200b418780450016102461982e3074632141c4829485c700b46198079000a0f641878045001604043b18b7507160a561a98926818b2b7c0d08c16800b01140628295000a30bc1768471093a3ce436986bf05e22b5a002c295018a0114002832315de11c424e8f390da61afc1714323800a00b437b42e385e2311a002c0c5052a11c400280450b9a310c1718aeb06461b4c35f82f085c7068c5754295800a00b44c88c66818b001401680c518ce32142e48c88818b031423984f8818b001402280c50da61afc14a82e3187e2b9c178c0331db2106c17a42e3800a174c2e48caa818b0014062829598ea31c42e28c78818b127402280c5099200140d185c915d5031602284c9033e307a004c92f124e15ac4824005800a129c2ca802d061e0b8c022800b08061024062800918ce0f342398375052a0bb60cf8c0e852b319c26186d30b2a179c3a889311252165c2f086a90aae154463584e918dd0026004802d0016001403c8045191a10f42f28375125e105c4954079805a1bfa004c0c5000a00b437f8045094e3bd43688e790db2094436986bf00f23b445ab84a7008a3bd436986bf0db2094403c82e30aae0a540228ef50da611cc00585e515be00242e98ae6852b129c3258ef480f301e42ab855119222b8c4a98b1c80f30114577807908c10316623802d186630bc00284a705c6011400585e50aae154461b8c07187611bc72a819f0da600242e98c3e801313a42af86a90bde1daa002c005005a01140058008807b092c0c58e76800b00f40028595005a002c13e85e50bce0a0c176843d0ba618bc1fd82d7018a32046428adb05e22fbc125818b017a08f433c891b122a1a3c2b58268818b0bb401e83fb0bce179421e862f0ba600142f58295018a24ec61d40c58bd6179c49d8045193e2b8c2af80c516fa01040748ba7023639aa14ac03d05da174c33b8005008a0c941ae829517ed0d762f38540864b09f414381f085db00140168c67185e0bb463742f18bd6179c49d42ed88e601142f585e7052a24ec5f5429580b637a20c7c5e50dfe253420e893e80f30144178403d800a00b402285eb0bce32346528c4708e6309c2a0853b03b612e403c8c02800b00b414a85950bb60014227818f052a129c022800b0bd617940808c47170e11cc01e84c30da61afc17a835b0a36326c1ae8b28852b0bb40c7800b181e067c221829485db00b421e82ec852b179414a42ed8016179437f8295971e25320c7c02d008a2c54609895f16890016002800b024e17a42f5846b005a1bfc3b44005805a123423684a7008a001463e84c30da239e47688b48800b00b4248846d094e0b8c022800b09d200146198c3f0986157c36986a90dfe1d92004c6ff125900162748491091a11b4253802d05c601142f28005190a157c4f486af0d5217bc409400589d2129c17182750bca179c26186d11cf23b4400286330abe2d42002c4a709861b4473c86d30d7e00140048813102e020478b84fb0a561e5470187b8805b002c2f585e9024e121c016835106ea134423581450046005c0a786690bd6049c2f4846b0bca205420e880a828703d460740bd83163b72041cc9f02022df203fcb7902023252034cc4301060d745924053988e31e47698ca8805b002c243807f04fa0a1c0fb8045005a2c1c58e8af303c20d944d3402d8016121c03f827d050e07dc0c780450bd610342f4827508061024093802d03aa3da400b800f08d61e2c24b8069183638fc61d8799192100b6016800b090e01fc13e828703ee01142f5840d0806179420485550276050c4128e5906b6125c0e0806918362fdc71f818700a501a614a8bdf167201a40f380bc852b257c59a818703be23e20c7c18f09c22b9c5678487061e01142f585e908061024093859515de175c1d18ad7079a0e241d78a5b100a1344235418f801604042ea8abb01e62b5a09dc5eb0bca155428d407f895a0a52022c04500fe0ca409d8245031e2bb209dc07f02762bb4022818f8bae2dea09dc13b008a002c0208487029a0ca41438275009504ee022807f0016102409d89571e322bb209dc275050616241184045827601fc3c28adb189e0ccc0228b9482b72e84569832d159d04ee03f832900160a1c13a813b15da012c1c8413b82760cd41968045159d04ee03f8ad3067604ea0a1c55509c901fe0ad8143071a063c619838d024e124c1dc8bef00160e44609818700fd063e0a18329067a0bb419281a1031e0e6c75e8be28737049c24983b917bd0c96173830f001617ac20682890806049c19283910926255c4b68e3b048a07041dc8565043a125c25b835b070e0ef41e38c6f19460e6c64f855f0ae21b9c2a18eaf06422e9a1e3c96d092e))))) (q (q (q (ReplayFast.packedGroup 6 0x38201cc2e505ce01dc04080c70b9617440bd8053009e009c00f8017007200cc1978dcd1b9611ec2af81431b1206946b78f8d0442049433685ed0d1e1bac3178eff0ae20b5c69f838704d202bc0748239022603820a1c2e71b96157c05e823d01de19d433c8d3f0dd21a3c09d821d0ade09a42f682d70c5d04ee013801705ca0bac09d403985ca0b9c03b80810b96174402986fb15da009c00f801705d636c46df8dbd007235ac7b08d870d9a03bc1d683b31a76353c06f80db059a392c09dc3a3016500e602982e505ce01dc04085cb1b7e17446de855f009e009c00f801700623e3423e8221024a19b42f6868f0dd618bc2b882d7070e09a407480390472353c057811382260362092c0311f1a11f4110866d0dd615ba086c07701de014c17382e500720cbc69f40e180a601dc17382e51aa20cbc6a7405385ca0b9c03b8081009e0ca422e845506660ce407084e5046e04342e88db71b6a014c2af817b06720ccc17382e507be0f943668d85034a35a4018847d1f1a088435840e185ca0b9c03b8081010f156411b408196260ccc19e83391b6501de04080c70ab201dc04340c785ca0b9c11b407785ce0b9403b80c586560cc467540958b022542049c29b0ee9021e17382e5162d020617382e5010e020458d809319f90206043808105ca0b9c1958337012633ca043c951010e340c040838f1015021e1738081065633e417282eb074602041c4804f010d024e2e88236810f0fac404408185ca33a402783eb00a50166215805880ef339c033c33719e5016e21f804f809e0b9c02d804d0886019c1958c6080b7013c173844300b60cac631407184c61fb2034c29b0a99019e2218c7680b7110c63c405985ce0bac250404f8886013a029c46308ba115423385fa80a3179c2148dfc809f0b946228c47009b10ec6fe404b89d613bc0fb4045889e116428f403d95ca1d3a01cc0ef1a7500d655a8b26805f0d842448305072e155c2f884ed08720de2015c03f05ed002e2d983cc800b002c002839100560c341438275006900ae002896d007212f425a802f069a011437f802b09b22b6a015c005005e0d3437f896d007212f425a833f008a00f426686d10a8600ac5f38c5709ae302a015c6d11cf201140158c1b1da22ce2015c0450da201442a1802b07a22d3475f8bc0807b2b4c5658ae3158e016c7114039800a00bc1a6800b12ae00ac726402f8016001413a8391050e012a015c00b000a255c13a828306960c52003cc0b18460ebc6074005800a00ac0038adb071a2b4a003c02b000a001c6278005005e13440028487001617ac2f4812708d600e43d78768807300140ce8c0a805f121c022800b0bd617a4093802f08d6302c0ce8754805f09f414184af0966317c01e8be6800f0e34015802f190230cc0038477008a304c1ed8b14805f00ac1c685eb0bce12dc0b3402b805600e42f585e7009a2b8c25b802e809b00145694039805600e40028c570982011400581a3009a0d4c3c3892c809b315c2608787008a002c49683fb031d00e6015800708de00e41a28083068a1304022800b04fa0a0c0d1804d1c62021c1248ba717ee244c11f8076809b12fc25d8bf71752328a01cc02b001600e424f849b01ea2fac63a80e91c3e2e6a01cc4c10dfe001c02280390d7e1b4c760403985ce01142f585e90bce049c07a8c6f096e11ac29d84910aa2014a015c00708de1304022800b09d212640158039180e2b2c37f82e1009a03a45c881430bce0d141df89310ea20f2c49486a90b2e308a026c49908de011436981a3098d00e60028c0a805700ac24c800708de011401c8acf0342131c3688543009a15b45f1404d83be025201cc007008a11bc1ed802b0982002c37f8f0f0da61b4435f8543156600cc074808115f600e40ed81df04062c0a01cc05f0066126400384f7008a002c0938095160612fc07083b91c3e0c841938239092201a458883ad0b462c82016c0f518f100ae003846f000a011461583db1619001e00280591856314c5698b0d0072013c6278c0b008a17ac2f381a1000e3c3c62b854b005a00ac1ad8be701021a8c370402b8a9624ea003c473161a00e402286d30db21afc328825100560bdc03381c1070e001c0268071172e03fc04c853d16d9013e605848d008a04ec2aa8ad3009e2f9c1b68e58809f17ac2f38187009e1b8432285431d7e1d6c62b4059808a17ac2f4812705ce0e3402c8c3318fa123458a83b908d6304c01c8bef092e12dc64081df15b6061c0278f7d0dc1016617385eb0bd2179c0938059096e11ac29d848d0aa2326a041cebd0fe90166093805900f20ee424680c480f301e403fc18903422b1a02cc08300b217ac2f2807f192220941b8818c80ff011424c8f0f0da61afc015807f00662b7a03fc02b08e6011400582f700fe05342278491192a0f5463583451c622eac092407f808a002c13a804100fe2de40818345013220aa015c04500161a140c6802b018d020e0228127186e30ec603848d07722f8c711804f159d0166022812700b2020c4aa848d07722482041c473008a3c3460d4059808a1b4c35f8059182e2c1c01c808106b600b42ab8c2680b31b442a186d30d7e0b9c022800b0bd610341448403024e0164648848d163a0ee42b2803917ee328c7578ba7064231bc34a83d50105016636986bf08e601140058499052a) (q (ReplayFast.packedGroup 6 0xc475480f501de1b4c3688c79170e38dc73c80851f1a04d460e8ca9043a0eb41cf80db07fa04540584057847200145ed8aef032e00c413e82831806092c12483cb00e501260028bdb15de065c018827d0506012411c805700c2300c124805f00e7318c75386751c6e3e3407a8ca918f2171c08988fd19190186024800517b62bbc0cb80310bd617a4201827d0bce058c030805d02de05a40878c63028a01cc6468335093a24c447c88a7006a39f2039c00517b62bbc0cb82750506120c2428b0919522ddc110890480af09f4141824b00ba0932024caef009201740a14049802e012400e85eb081a0a242018c0300e632ac02b8c6300be02442b28baf18f2081c2f1848f0476323403e8c4680af300c2558073195600145ed8aef032e00c42f485e701ea31e42e48ca91f1a199c2a1840b00ae2ebc1e08b570b86079c25a8ca480e7300c024800517b62bbc0cb80310bd6179c74986750cf638dc3498f8d195206fc02f8b5718c6049403980a9194a06b42a7875a837f2bbc0a1c0e9175d049657786f516ee3b2463c4113800a2f6c11085c91951043675e8c62815309f41418595049639da04ac37b07de0e8a02dc27f04e208b202cc017091a1dea026c0131d6100d61a38df30cc1009e10285d31c01007e312868c802f009c08c80350222005c00f804d07b20fcc02c810d05a2386420c823f021a1c6c397870f056a10d436286c90e02190c08987a704023f3c3854059809a0f640138119006a044400f8059168e0d2a02cc0270232106401a404d804e044400b82e505d601641d2403385a23862013c033024a00cc00b823f02420134013805a8067050c00b83f3047e01340908033012a1f9c1ba838e812b005c0df80a9009a00d4019809504c61f0a0a1c2e1002e050c1fc8034828708fc219814285c308fc0268035028704842188143064a0dc41704017802e0b9c01a8371160101d6701805184da3862013c10d00ea014200bc027002e0e6c026811d088210dc05783b90e56026440543b9970e2e146fe43b385a207da1cdc0350826202a1c8c4290c1502561c8809506da0b821c8c36d160102561fd8094871f08fc3f7438d858208d41f0865c87170b0c7c343799a521d1c6d6436189be06ba11fc11f006a0d8416b8371047d0d8608f80350832046c395435d858208d21adcd63032e337a1a6c2a113390d2e390872f068e1c4219fc1c5181d09a61438268865b09d41438005039d0436086803505cf10fc026423f847e046c17342f185363d42086c2f105c20bc408685510a963ed411f42f186e2043214accef19f60cb46844125824a007a086c757003e10fc0864269800a07420c7c2a71f59056e0ad87848277186c1508268803f007c01a410d809a00d400f875680b3009c00b82e505d61d4c7a380ac804703bc69a401f831e0d34011829505e2118c22e8027003e0b3c2d8805903f2183406d853f1f8a04ec3b4405985e218541924023852a10cc01182a50241008e14a82f106960cfc2f3846308ba1154013801f002e008c16785b1030e392c10880db00b20fcc2e98231045e260c6fd810d15b90d2e14a835b059e0d2a1adc027003e07e406d8187069b0a541a5c2f1067d0d163d58120867f1fbc12e87de864b105c40a42958592188412882f102361cac31082c905be0a84013801f03f2036c190842505290c8e31082c904a10c8616485b1049a09bc18ac6211ea10c361548e0285ef39a42e6854885eb185410242f185e20dc417a82ad05c10bd630e8371082a0b84006880085e30dc411f418f81f2063a176c2d503f10b9e20a83710fd10b8e164868904e21dd2170c417082a200a14ac7e304b21f3a134c2c905bd094614d82de847f106420a871e83d3354c6a58d511a3e257c688418f8bce1b7a03bc50f1fc101c62868fe0806b01dc3f6859b00ee1fb403887c9101e137c1ba87f705ce0b9409b8035035e1e4c0ff87b702ba09743ed407180ee01c20b3c1b300f607a203bc077031d03fe2878fbc80ef01dc40882a101fe1f240b382df058609643ed40778bda01da0edc2a105bd03fe0ed829b01fe009c00b80af02ce01dc0c4820384ee0b7a0edc425138220420dfc2e505d60e920d2c2ad0205063e08d8726831b0a6c7cb41898b060a9c118418784220b3c3bb417b9aca35740c38cca82cf18a403b41438bca03dc6fe40c78586092202dc05b07ee031a089c7170e5e0aec391410d827205740df40e1859e1bc2026c10d009a1374070404d803e044c02385e5009904ee3f782610f95049607b805082272054212811d0e55043617382e506a6038601980e1009a17943fe8425023a1c72070c01f008d031e3fe84250e39021e21383ce80ef109440840539b3a0cdc6ca404f865a365a01cc1c31a2d00ce194845d08aa0b9c1728077010200cc04384e480670b9417380770102021c17282e700ee020406385d10b9600e42ff804f034a05ec02c80330219013e029807705ce0b940708dcd1b9636242af80bd047a12a402740e1865e36fc6de8d87094e157c05e823d009f196c33c4033827617fc0298077004e007c172863500660cbc6df8dbd1ad6129c2af80311f1a199c377859f0b420ecc11c80df1a9d00ce09d821d00a60b9c17280770df6009c00f80171b6237346e58d6f006611ec2af8f8d0cda1bac2b88387015e0a9456e80df01d2) (ReplayFast.packedGroup 6 0x13040d4828304ea08bc12580790c5a24640178bb317f60884486402f800a0a0c13a822f0057001411e8c2317ae329c5a9822103ba23ca004c007098200140d88009005e196425c802b0bce1bfc49888f91d7a24942958c57179e0eec571402f800e130400281b10dfe00ac004840304fa179c0878056805700b400380011d7a130400282750bca179c14186ff0362056c21e85d3045e00ac317802f0063243c20b890a805f04341ce83710c6d00ae002828304ea174c11785cd08061024316890d00560432004c009005a154407e402b873a39241fe808507ad0026143827d03ed00060008007000a06640cf8bb68003002475e8017005e00ac01880090252001c26080050bd610342f48403081200045df849d006e00ec25e846b08da3aa43688e79062e0154598403b800a177c7cc80f316bd00de00283ad075e0ec45eb86f91715000600b8007001200ac0188129000a17ac2f482750806179c141840908ea00042478f9908d608b424b84bd09920f343698e37006e24144f589e3026a059401d89d10b3a2e0a01bc017000e11d400480310bd217ac094802b0002123c235849709921b5c36085e5000a0a0c13a8f99045a164c1c38409080612f41e6802f015200dc1d78a5f082e0fb201bc21f16d9000600b8007001200ac09484c10bd617a4000848b08d612f42ef4001800e11d4004802f0062130401b8c53192a127475482210da61b4471b8e790bbe04d4789800117460c5c1d686f8806f001c23a8031006e01bc75486d31c6e04cc1108b20806f00141418275045e001c01884c10bbe165401b826912b500de2f3803113d600b40e289e70c5a276415a87a90d7500be0158031000e0014206840308122f0c23a81990092312c75486d31c6e39c45b88f9918e23e3401b8280805700c40048007005e30bc75e80051786066423a85e90bca312c2238ea9043a01cc36986bf1c6e00ac03683870b26122419f8c6a805f00c4003802d0092024401780f5159d00be23a81990ce2044c0838c5b017a00fc23a85e90bca1afc71b802b00da04d41c3821d0b2612240178c52822711d42f484030bca10245698ae7088e3aa410e86d30d7e38dc015840f00da0e1c2c984890b8a2b7c1e68aeb09f60ebc52f40bd8da618f42e28c5e81230014206840308122eec5df8005176e00140cf81071585012675e80088063001c00480311d7a2e346254031867a0cc475e8ad2805f07146054009800e13040168005050e0a2413a828300f206b40488031001202f45618ad715ce0cdc5678f99005e08b455d8adf1566075c02440bd800a0a1c206828904ea100c1418409067a0cec5e18c71185e3e64017822d16e231ac0eb82810093087c0e488e880632b1c19e8bea8013001414182750ad208bc26081ad00f209f40048ac315ae0884198804915a60f2c1248abf0476240a004c005050609d42b4822f00f20cf419a8bc3189600c40398f8d0012199c1e585431dca2e6a048c007098200140d6807904ea0a0c048822f120a02f41108142817b2f245734091800e01e42608005035a00b413e82830b8a092c48980bd0c5a024205ec007098200140d680791259024612e891c80e70884638406f8442316a004c28304fa092c5f5800918e901265758005158609f41418ac7049600260bf8342800f024401685d70bd200b409285d1000a17ac1438275081202f4003848509020e8c0e88009181e307c0898acb180e0e2419c89e0801310241d180050bca00f4024806f17862f4c5dd8339001101be03781c518d630dc64a8339193101be47588e9044230fc19c8c70809300f40028ac300e601bc573403d800a0512003c5e90bd602f42e58125000a0a1c13a827d0506101c003812908be222c12584e50aa618b40e88049007a05160c8819d158500f6578803c809304a437e875e800f005c2f485eb017a101c2e585e5024a1744201840912fe11ac1e684b3065a036c0248113000e1bf44844049865a0a1c13e84b303e6133c2f485eb017a0124030819d11e102f600b8ae50179050e56180f5178504960028275050604562e8822e822700145db8221183d0436002810d17a6088c5af410d84422e0206dc48101b501860028061176e2c1c0e48c1681b7154c28e40bd89a63bf2054c00517ae087c5c14091805a00145e38c13032209d414181b1012208bc6428221182600145e3832d11d2070c58a409195b6174c202407d832a05f45f74073800a2b0c0e28ade80c300140398061179501ce0e281c3163101860e38afe80af229c49888f9006a2492024c005158e2b0c5718adf03be07144ac402d95de00b4646804900ae318c1e5814280af00145ed8475032e00c419a8ea901ea1b4c63c8e3700e501260028bdb005a323423a805700922bbc0cb8cab0936018475e8c63066a3aa407480ef0da22ebc5c38e79010a3c6c60e4061805a32ac2ed8c8d000a2f6c5778197180606b405e80a90cea0cec71b8c471ce23e645c3402d95de00b403085cf1955018600b8057009200145ed8aef032e00c42f58283081217546548f8d0cce150c05e8c03025212cc5a0817680af015c086801700ae04a40028bdb0bd60a1c2f482750506018464684b308d6120c2428481161232a45bb8c9b184e074411081c512b501865778061028501ce089813480c312740028bdb08ea2bbc19a8049032e))) (q (ReplayFast.packedGroup 6 0xd43ac406181c607cc39882b30252018416c86991bea18540c18d830e9a37ac12182b91b5e16bc3ae406182f607fc3a180610ecd07ce0958127051a0a3c39e81f30e11060e167818281c7038c08e876d082e1d82071c29101c61d3a148c12b024e3bc400a4197832e0a420c1ce670b621b3c0c142c7820e00dc3c142198b56086412642af8b0218945a1850909fe17e42ec826f099e398c014429f8b021a9a144c30906160d7c1c984108507004c00780de84af095c20a882d1266098c423890684af104c12b81d70506143449f428384ae104c20c882f03ae0ab43638625127d0a0655885191c0204040e9425785ae095a062c333018909d6091875e807b00f437e41c98c2e0722099c3ef026509a61618e4a814309e4050426182de218209ac61f0269096e1548a2a816f0b2c05b40a1850e0282048c61d0121095e0eb8f43055a2d9413184a51219092621581950c1d08fe10c8566847b1854006423b859218840fc41d7882e104c4a084191066046c423892304c6243a0c1c12915710606155818082f7075c09581271de205ea03fc07f1a5e07746c9417b83ae05ec09381d282f7075c0958127047605ec13681ce82f713dc001812b025a05ec2f289ae82f7049c09581f303060a8c131817a8477075c0958127039e0aac15487f1084a1c62116c2d3051507ce15481ce83af2b9439e801504ce1dfa0c1c12b024e073a0c0c50f0e650186094812b00c1048e09187c104b61efa0bec54b03e905ee07187c080c30b4c03041158c3e07e2071c0e304ce2b943b640e3884a1cb43948377082e1c92063c8ab1f7502fe6828d5501c6350a030c53503e5007634c87a6802b0074161826d002a046c05f4015803a0054161877d018e01843a640c785860b143d0826d025204b409381fd045e1dcc2e8807d8252049c3818d66802b01f400a406184761f7200ac015003a0b243e882c304b21f9200ac01d002a0b140634015822a007416182af02f600543cd88ad0f99005600a89c102360184392841f100d018600e82af00c2104c45687c482f71f844e087d7083e046c38a41158252007438282af0c060b6c03f40c78f3a0b0c16282590f4101fe293837903c2077c692407d882e005400e82c505860b1c15787910e761f643da87c7041a0a4c32f8e6480c31e3420f870c803b01fc00e827505be18b4030807d134a1d9a030c46508ae179428e8001025204b42e584e3049601843bc873d04ae1df203fc01d04ea04b4093807f022a0b7a03fc9a5003a01f42f2876d0236031a03ec129024e01f46098bb703062f7a03ec129024e01fc03e8bc6803b04ac096801d05420a2c00184f716cd00760bd829b15ca00740be417b85be04ac09682dd03ae0a2a012c17b004a36040c08ce2803b099400e41d1998a062c6ac401d822e007412f87be82fb1db414f80c7884a1c22012c19302fa335200ec129003a009409682c303a204a409680c6843f187c1764015823a047c116811f002a087c13184250fe1087e00a821e845b08f43894015823a0054116823f083e047c13187ea847f005408f823d84c61c62116c581045908ee26f89a48247095c13087d2802b04743898015083e1f1200ac015004a3f440568122845b189c23284570bea3de41bb836f0a3d088e2c087828247189c4be858107f20eac09185e281b310ac4cb40bf804a088c00e80bf01b2045c12c825d0f8102fe0128015044602b40eb8129025604b4116823b05160abc12c825d0f820b1416382c90f3a1cdc3e880bf1cca34c4332823d0e0e34cc0ef860484772d8c11d8b5a845b0964111871304ba02643e087c51382087e21287cc83af005400e802501f203dc11180ad03ae0364116821f0e6e02fc5ac80ef1579087e012801d01f2075c06c8129024e08fc10f8b8904762ec211fcb6104762d62116c025003a03e40eb80d9002a03dc11180ad04f6049c38a87bf012e2d745ac8263044203b43e98b7f16de174c16f41d784f603e4094801d004a04b40eb4223802a00940968127045e08b42c480ae83af09240e8c9fb0495072627f81c90c221004363827109e9072613686c680f301e472941c582ba392a0dfc273037d070e0fb806f03e106fe14d81b5058a15cc02c8e98835b03146734199967e0d6c0cc81a3198906a625b83731c41067e0de8b2c82df046c509819f144e211c0b7419f823a104c51641979bee19820cac5bd0b7200a20bfc2ad069101660da81f11c0601640e741778856182a0b7c26313ad056e6fa866082b30dac330415781820f720a2c2a70b06239a02bc4590422116c227805682870aac4de85bf0d8e1414014402b896a1b1c275802a826b16c417e4133884e3c9a092c48f0bf9005e00b85608227005c2be410d802e195a083c0170aed03f600b87ba817b005c4c040b7802e1ef2054c0170a6d028600b85a48123005c0ab4079802e14ba039c01702b101be00b877a80db005c7d34057802e11e202ac0170891012600b8468807f005c7ec403b802e163201bc017014100c600b8e94805f005c744402d802e15ea015c017016d00a600b846a8013005c0144007885616bc3054001800e002403c8001098200b4002828704fa0a0c2e685d3049606a40f8802f006200141418275045e00ac4818263122100c6002828304ea08bc2f28bb317f608842208030805f0a1c13e81f1000a) (q (ReplayFast.packedGroup 6 0x2f40b18f9c86c3189434b43498b060d6a054c0a90895085e0ae836081673a7410b80b283f316540e241db8b3a0ed2094c11b14ad041e0b481a681b31784126824b09be133c32c4037858618ac0ed400b882a041c06c800b006e0ee402b8378806f105406c8107006e04a435580a4825300dc20a80d9019f105c09440a584c607e201bc00b020e00dc1e480578b6e0b2c07b82a500ae08443a28f6f06920fc401280cf00e61e5c0528009045e06ec11343c9882a0364131841713e90eae13883ab0205036600584150782041c1e48a0f082628dc3c780d8879328f401b8ad0820f0f2c1e480d5020e105407d43cb820e10541e08a3c87930f047a043c78c52063a1e0c11b06850efe12c89de877b14cc40643bb85963a321dcc25d02dd0ec60e288f6806f00dc299816b03e9012616580f7055206d470181cf04ea012401f8680875f0b2c07b82a9036a0c3413a81cf03850eae16581f51faa05a401643a3805a040a1cec1dd19a50e6e428825910b90d0e1a18880820f2204083887a8687270443d400b882a002c20b839d136226e41cd8117116617fc4e08342873b105c0058415073a08ec54689c105c10e7620b800b082a045c1ce89c1074600d417243a3882629aa1ceca71006a23621cdc23b13750e4e0d88e3b02590e3e25c86588453164405588a0844f08a411341838c3a060a0e2c2cb0389015e1658056868726cc01a82e0862f098c4fc41f984ba274a094c25d144903ee12e8a2281b309644ed4029882a0e6a005c0d90052002c20a89b3108e098c4ca400b80163d0206cc38f005300a40058417082a036456a8a8d006a29c206cc413082a036407d8035062e00d420a8a6e81f71054172810711ad036620a82e1020e2a2a014c029068600a41c9842b082a16bc20b8a7906f603641f980b9079a29c4187807b01f500a6014861503f209b411e89b2805310541c98029001610cc1ce86170252399c12e8a1b0442259a1cec4150c2a07e4136823d0737104c53b43938052002c20a88d70c3a399c12e88c2805300a4568438f882a267a014c38f082a1064587802910cd04a60948120871f105451e400b80160444440438184ba275a005c11100150c5e0838a6a833b0ac41c0400b862e0674216841500161064421400b8016106441b88790486220a005c41910f6098c0058850870307fc3d3437984c627ca0cec111082a1064433410787e6041c5a141858e8a161c012415182a201040d24127824e06740c2419b8336359a0d0c0d50e960e020c9c1a1032635d20b9c1731ec612cc2ad407f80fe0de21c4c42b0d590e0606a86c300750dae7c883cc86bf113c7a4435b827218d46ff41799c2a05e41e94185830a335a0e7c1d5091a073a1a5c56309cd0d260b480d71de50d0e20b84151371078e03d81e28637160c0c488ed1cd50abe7598e6a84470dec1e6805f1d75002e1f9874506f6163c11182af0636002a0d1c1a30ab90cfe21586150f3d088e1f9837b05561604111863f1c0235da196c417083221b2192c6250409091612281d285db187417643178c2a0bb217fc50f168508b62f381b504590bf62ac8ad8806307540e9804100610bee06b80cf0011068e28b85070049050e0d1814285d7160c70042e78b8a08c214ac147002d089e0028226825b04b414a42e188260b82172c413082a234a170c41514f50b6e00d800f01650b6625681f4858f149c0b3408b811607c215cc055169d0ad6209841514e50abe28a850500490a462c18444851f17741e485e28347068c46042758bd2393a054c1b7015107f614e81fc84bf110c21f8dc084931064449423f87162ccc134408b811608fa121c2b5051a0d1c0ff8dee847f017406f4221856607fc582866083fb18b47a84191832200920f9c2ab040a0c14570848f0bed07462c482fa831b16240c641c98bb6135411f8024838302dc2ed84d512ca0092083c1070a1213fc0cac5b30b5200920c8c3810c11062e29681c8807710b401d40298c2e3ed47e684ff030600a201dc03b021d060e298800683030ab411e417b84220bfa0aac309012905161828ae1091e17d20a1cd090316363a096c12d1b860cbc6e9412d86760cd46dc41298a1e185c7da412799ca062c6c1410d9ca60432091c041029d044e30f8390821b15240bb80dc802b00541634107802a0aba07ec015049101e600a807881cf00540ca402b802a00aa071c0150285015e00a8056818f005408940bd802a043205bc015020d02a600a80fc8123005405e4073802a02da036c0150151018600a809080ab00540394049802a01b201fc01500a900f600a80488077005401f4037802a00ea016c015006d00a600a802c804b005401440098012005601e8129025a00541258291018d00560948015024e1dcc03085d104da2c7c071802504ce1f02071c2db00c100f60948015024e1dcc2e58060804b0054094812702aa00f40128e050246088416581d101ce038a095c52b02cd018600a8129024e01840c281911abd039e00a820102f5038e00a87a503fa05ea063c01504ce097c3e9407d81ce03c465d406180fa005657280e305221d3c00a812b0bca098c3a482a70a2209743a6401581c601843a7801503021d9a030c0e3025a0b5c030817b03fe07043a187671fba0b2c13a86250289018639880610ede07cc159812905b21a6438080c70e86) (ReplayFast.packedGroup 6 0x22c2148c84d13822112059cb550149023e04780b2850310ac190408f8502023c1e083b10236105c20c884c811f0f1c0474281810a0a0206cc61d1cce0362140c0971e82211c20989c2813b14643528280812f045c04e809713be025c04e8371082a276a130c9df06e200a204ec09d012e045c3d68085082e295212ac413148d08260a08af8840b14ac521418b868e221a04ec0970832045c014809d02220ec4435409d8222105c4364097812e0274059c0851335025e04e8097013a02cc102818b12ee0e02102c205013a0dc40888856840b02741b88425141107ce20989fe816700a420c809d0166044442d8853048620d419288568167044420b8858813b029404e841902220dc4425408f882e273a046c08f014602341d3409d81661eb404e8419082e044444d40ff88262a7a04ec3710139032e065808e816702cc07f82eb0149076613082bb112103fe0ec80ff0832044444e41d981fe106408881a39076090c44340ff87620292077c1a3004902de2c4837f01462bf41d340b38166106408884170826099c44788330b120d6a059c1110832029405b83710166227205bc417107902ce1218417152d02161b880a480ef16c44b440318c3a16c433785db0a5a14c405b402780860c2200ec1e50c8e164a009c01d00ee004c28c8b66802701dc00e82eb003a01dc28c81f3002604441558e03064a009c31f85410de602c401880f301ea32da018cd4101de3402009c01d055601dc28c8e03040a38041b881f3164615040ec86f3004e171407f82db016200c42948013010a09e4059836d0d960d8c7e98619197e03d46a940ff81fe00720f9c01d05ea01da07fcab1024101f62c2807d1a6603ac659407780ee063c31480ff03e61aca07ec279037203f20f9c0770692007207fc9c7003a01dc148820904aa293a03bc01d00ee18a407f839a815b003c0564077803a0ed431282ff00ee0dd405881f30792277451d8a451466026c1778d3c87930ed400e807705fe098c42a841f13f90ed61e78a4e87631434591403796aa048200ec01d0c4a063c01b43438762294a170c2a70d39062e312850d0bea15d4346826d1326062c02a87710049072e1708e20806f00740e58b5513820ed401b834310a900de12c801d03962d5401b8a21076a108c42f43b58236072a01bc01d006e072e1e489dd076a072a1e4c3b504ce098c48543b5803a137c1b881b102a20ed4434842314750ed61318855084627c21d8c0351481007600e8a4f0236225420f89c115350e6e501862905423d4412c8a2c869b0b141a64343883e108c53a41cb84ca247a00ec3b50396007415c825584ce251a0e5c1cb1506024400ec01d15262ab44e582431315007600e8a2d04aa1eb4501401d9316272c00e8a9304862ab200ec01d12ee238200ec98b13960e6c158801d0c92272a15cc15d044a25a40fa81bd1c19067e2c18211007a0ec2048c2d30c2a264c15c809104de0d0c036819f00490d0e30a85751cc10ae622c85390571031e28980c683970d0c0e5811111c1072e1da83cb155a0ab44c583cf0b062c8c10883c909ee08bc4e5812f073602ee0d9819d0176072a1e7c26314050f2e156823d08362a6a1e4c2110b0605ec47b43b584ba28b2129c68704a505461568fb702a10e6e0ff898a871f09fc1bcc21503850d862f887888687108c44a43218c3a1e7a172c2e1063d04ae0ff812a835b2cac04081ac85c312dc15acebd03e908b607b82a904590a7e30f8fc682cb16bc08940cf8f3e0ffc2d881390dca14c429a852d064205944ba40a5812e02743d68028813b027420a83c1019e2b4204bc09d082a025c0888117053e02944ed429f8832098c433409785c202740148415012e0ab408d823d014a2c3a04bc09d0016037401484150866185414f82b5024227040588d37012e0e6a170c2e111010ad606180c111850a7e50f825913dd027604e829f00521eac15a41c9889e072215ac09d053e0a1453c409d88261054014829f05ca0ad4156809d0b0228dc13189ec85cb0a7c170c4150236105c568826313e90ad608d829f805222044bb829e812f025c04c89ec853f2204219829f024200a430d82f0853f220401484150832214413188670542186c7a841c98a6201e20e0c1c5126d036630e80d88053105401481c1151500a60e082e10052105400581c91446076e1f081da83930d0c51c402983820a7c17082b5082a28f417281c900510b9620a8378856b070420a82b485c3045c14f841500160b84172841507c2104c1b081db11850d8606489c114390b964e0841314e50b864e3829e856b106443f429f882a070420b8a888383105415a81c1082e2a3414f82e0856b070408883610826070420a800b0c4a063c14f89ed056a0b941f080c1058209ac2ce8a1d04c600dc5874361882a105c53c81c106c2044446c41db8576030c0ed43618016105454083e101820b04135859d144a0a144fa8263023628fa0e0c41503821064440887b06c2098c428434384ba287a0e0c415038107be0dd8008838310641a18866830f1b94070838f030d036610882cf0b6219bc32a81ef0a5a14c40e083fd01b102a615180f9059a08447cb88ed045e19cc0a38227007a02a216ac2d5011604c20e4c2110c9d06de5d28a9e82cb013432c81c91f923ec20b1c1651c9504e614e831480b704e46ff805b036e)))) (q (q (ReplayFast.packedGroup 6 0x206047899880170874005403980722b140e38652807335c401c8da280e707fc0cb406d857622da035c291107d012e09f800880670c2c11b40218066008410e800b05a6012c11682a3036a07540e7838e8043029401982a3043a002c0da8e27086608740058033037e008409084cb0066029410e800b054606d40ea8507039e37fc4578433037e0bac317804b1562096c1b680bd051e0ff43a2819501de176c0b682d8809708740058033086606fc025403380660292033c26704ad012e010812080670dc420b804b00ce02ec04f884700d619ac15280f7006601b410e800b08660b2c10883f100e6001411781bb001205a47d580e11c9602e43178595007a081c0a18ead0282253a036c41314920974514406b809600cc01080fe80cf046c025c1a300670294019821d00160a9c2c185fd0a06067c1e3804b108e0ee412a404b878e00847a04033889e1144063400584220eec002822e804308740058033014a0dc401080a480772cac0d68081018a019a010c21d0016012c01d858905a210cc05580b7018201ac098818d0042022c0468e690be601b410486a11f963912046c42f0bce0b442c480ab01f20274004837f0146023423f83a90d420a2204ecfcb0b4e0824036860712b9022e10e800b0f6609c406d882703b6017456c81d680d70b442c480ab018202dc01d81170c5e0274057827f0426022c0f8810f02be10040358008815f0b442c480ab018200ec05780a308fe08cc118827103e207dc72c80c2815f032c7e580ae81970b4407c83f1046208bc11381bb02c20022060c21101960344057c8af0011027605783b304fe09c404e40af815e030a05bc2d10b1202ac07c85e5054e1a5c2c7823d0b1602dc1c7814d051606ec00485a702923892055c301015608a4064818307520df40e1403b87e6030401d40c39d72176a04ec601018602742d640b7842602da0c1c301015623120b0c5a70a7605260b084d3035d012e0528371009504be1f8807281bf037c0c9874081bf36a40cd8ce480770b44457803a8097044402540db84fe09c406140c984fe09c4476404b8096063c57440c396121802057cdc51d720d442ee404b843a002c2198111022e012c05787ad15d102be10880330c5e0a9c59182b906c1012e061821d001602bc09887ad00660b44097804b0a3a209406d84a30c6a1eca061c21d001602bc2928131022210cc06181490b96174426984db0192009410a87450c120a0c06f80891f9608c20a4c131094601542a4806d0af21d1410d85df01be3f2c0f740c3843a002c05781310066044416887b304e2030c13f85d111da23ba061c21d00160b4405781310f6609c408880330316149409882d10e8a16ec06980cd0a7201b40ec818506060522057c21d001610cc08b862f0406060c1688b230a260e3c2818583054e00cc088836103120c6c47680af06da3dec06180c98b96134c10d802481870db421983fd022e04442ef85951c260f9c21983fd086a2cac36281e90e02032406181d10d762862101c21d00160b4421981170c5e0a9c5918513071e044418d878083df0b4407c85e7031a0a2c17b83fd03da25ca0a6c14d06c218d41bc41db8f62076413f88ec83b307bc3d841d1818628320c6c27f04220b520c5c28311de022e13f808a83070b4470b81f503e2382470384b7014100ce16880f9036a0a8c019857300b104be02588a28193296c20f887281830dec46f409d88a6113c2e14023804632f2005c00b07c202740478097078e04bc20b841301920b0c0608203031a060a064c2bd046a199438384130832105c1e38323019207440c5886303b6227a0e8c3ad0236076444f40c995460324514412f813a025c09783c704920a140e84249878e0bfa101c29b062904be04e809700160f1c1918417025d062e316829b04061e8a097c8c703b6239204ec085013902ee1528102813b02ec04e812f0316068e20c84171135062e42384170826099c12e894100b628a2097c32d108e292204ec0bb012e10cc090809d014902ee005808f012e02ec7a080ff108e0af411a8df50d32104c20b8a49033a261a07fc84705fd02ee04b84330242002c1f0808f01760af432e8234817703fc2c18b2309ee0a9c005808f012e0aec0c58211045e04bc46580bb1161062e04b83b9117e076c46740ff812e10cc1a240c1857a0eb4060826b0b2a3e1c5998e4a801703fc005818b049202cc0d14249823603fa0c5c0ff0016106408d88908217227401a8886801703fc124800b06e2023c11d84170236042c03d83c7152d042e15e810b0cca1c1c20c818b1139092607f8097078e0bfc3c781d081ff03fc0524241848207aa0c1ca91006a2a8a003c7450c3a16bc0c180070a5a009426a85ac81ff0dc407f420b8e8a18742d78183000e14b40c2802509aa17620e8c4170832208a07fc08f01fe293405281d1082e2aa20e8c2b1054e160c17585fd0bf226240ff81b3051a067434c869b0d2219fc10582e08347105c12440ff8016025c0478325068e03fc0d18349006a2ba40e8841911390d2620c888683470bac3d684190346227207fc097068e0d243c7841701fd0d263c7808f0f5a104c547803515410d1e1a3841910410d1e3c7841311b50c96192841910d50c963c7825485ff105c20988dc83a310ac2d781d106f60fcc11183cd1c66393215dc8cb03fe) (q (ReplayFast.packedGroup 6 0x8b612c822c80d7133c26a806a854f0a9c04841c384b2093a04cc09903850926131825d04910ac6131819a855b098c12442a384ba093a0e0c265034903ee131819e81970dec57a4015802a295a01bc0cb006e047c51e4037806e032c15180cb07f2107c53b403781960ab401b8a7701f6107c43f40fb823a032a01bc0cb088603ec5458a6f01960dcc0e08a7f06f600dc08e8a89084a21fa0e0cb370cca1c1c12e803504c61aec5118267136e01dc2ca81c0855b046446b41a9885205942d78223035204ca07dc0cb026a03ea151c11d10fd044e18f8e2b096e044a114c01304d50036313800c82c716245b5414784c6020207cc013045209740ec401784220b3407c82a3015219cc0a38579007a058c00b42a784c60742122cae104890a460098196851f063c148828f00ee0e644c7842502dd0a4608e818e851f05bc147841f13090a3e0b78425131e2704131896a82df20ec1bb816e81eb0b1414d8211025e08ba079c43f0047008c07a80f3196108f641d8de110fd04ee08f813b023608f412c824f084a08a211ec7750536047c08d814d08460dc40e3419183ae108c0b64141828206420d1c23d04ba075a04dc03b035e2b640874077834601dc42b842306de27ca005c00b0135004e0058012851b002c560428b80161862144c00b0d650a0e00589cc84d7002c555426180162a1212dc00b112d095e0058a6c84ab002c54c424f8016217a124c00b13a908f60058a208467002c50a422d80162842114c00b145d089e0058a748443002c522421d80162a7210ac00b14f9084e0058a4a8413002c552420580162a9a101c00b11a107ce005881e83df002c46a41e9801622e20edc00b11c107660058a5083af002c51d41d1801628ca0e7c00b149d07260058960838f002c4f841c3801627f20d6c00b1401069600589dc8347002c501419f801628120cdc00b140d065e005898c8327002c4bc418f8016262a0c6c00b1285062e005890a8313002c47f4187801622a20c1c00b122d0606005891e82ff002c4a4416f801620e20b6c00b10d10586005889882a3002c43a414d801621520a4c00b111904fe005894a827b002c49e4129801620c2093c00b1269048e0058946821f002c495410b80162a52083c00b152503fe005888481df002c52040e3801624e2070c00b1369036e005884881b3002c4e540d180162682065c00b1505031e0058894818b002c54d40c3801628b2060c00b13ed02f600588e28177002c53140b78016294a059c00b155902ae0058a86814b002c55740a38016298204fc00b14c9025e0058a588123002c4f2408f801626b2042c00b12e101de005811d140501c6285813c807f00fc05081f680df1204790406b8bd217ac012406785a60e8202ac26d1eb900de2c08d9112f900a600589a106862322010c62701c5005610289a28017008420c800b005202941b888568017106400580a50052019c08b83711041002e00a80290832002c20b806e8017002c1a68054802b10640338015022e00a40428820802b005401b800b021209940eb4067810a098c014886a80ab00a47a14015938e02140058029002a098c15c8265105100de20c80150052021444e4029802a00a41b88067006e008402a4067802a00a401b802102220dc445d8015005201c41b8800b004200dc03580a302a209744eb8015005222bc0d2802d020e019a038c01500520dc401b802103e501ae08d803700420054130403784c6046c20b801500520dc401b8259142500de01b80150052002c12a8a55115e0ab40bf858b034a160431f802d0a0600f47a68025149a0fcc17d831d1ddd00de01b825900d604441c688be80d7044412a8037002a00a4010800b115e0ebc1c688cd02a20694016810704ca229201bc085002a04a2005c0850016045c0058097006e1064131886a806f0444005c417006e002c03584191032098c40d8077104101ae01b800b014a01ac45e8071117501ae08d80a504c6232c03888cc806f105c20c809f006e02441c3808f04c601aa04fc037011e098c052811b06e2268a048c08f01222134131883f0166212a048c0a50826271403889c2806f105c20c8091013e00d40558889014a10cc01b40ab81220054085409f8122002c0528015113e216c0558b55013d02ae00a889c812302941b88091006a002c18b8035023602941b6820514623eec1f58b46812302941b8811b00160054048801514ad02461318a0a80ef02cc411401f8c3a16c405b4015810a008400a80910702005400f809100ee2dca048c0150176277a00fc015012e002c45d800b002a007c02ac4171411007e005801f002a023c02a8963044227e202ac2f50149007e00a80bb0016277a00ac0a506e210641318015017621aa00ac263014a007c02a85af085603dc2f3837b1c820fcc1e6835506ae088c00a802d096e184c0814055814a0dc405d8055083a291a02ac0bb14aa007c10e80bb067e02aa00fc417003e060405d808514a9007e05d8a49014a02ec30a82ad003e024402a8a4c817704ec08d8085034502de167866f030e03842f9852d09be16b401740af87fe255c09183a480df0964431405580160eb4055869f055a040c0c082db1d423ed42818fcd091201542ba86e500de093a055c3bf02dd028e28c82ab1c05027e131886e813b0bf4093408d826a0362045c4590391) (ReplayFast.packedGroup 6 0x39667d8dd3087e00fc6e740df84da3b9a06cc20f0aa2152206bc42707ea2b32036ccef00da33ea062cd09018a33ba028c0510dd903566828d0900ee33ea069c00d06bd033e2a4810d02ee394c14580cf01a607840ee8d4881a7346c0ef8d20819f351c6a681e71a390336316829d04a209e4713811f0136046c1c140c985320a5c0b740a184f209b4050400186720002063c33b0001031619b8000816b0f8c00040b3866a0002056c333000101de198800080df0cbc000406d8656000201fc33d000100ce0038112803b151c037401b8c42033a00bc01b0159001e00b811d00ee005c1fa81a9000e02c401f811504f609e4136821f053e059430f842b047616bc1b7837306ee0794323801d00023c842ec81d5095a01b40128fdf00660f1405f83e9151e078c4e14077802e045413681650c3e1b1c2fc857f001a0dbc76d403f802e045413d826d053e05941fa861f000e10ac2d78077007e12b405a854f0a7e1b1c2788106807f005c1fa8077053e059400380b101660ddc1b78647007d00ce00b83f50b5e0f4c0b2829f0c8e187c03b821f026a0dcc7598033000101de03b801681670dcc00b409581ae05a404a40a3883a10940a4404b84c607a200bc007085608ec00b81a500ae0c841164017800e005c11c8248802f001c00b82ac800f012c003805680fb3aec1bd836a809716bc30f83f500961784105837302ca12b408a826d04ee2c2427285dd0456162410f829f026a047415788fb009f05e40d3404b86de16bc30f83f502c617841b98e5b0002008c7c88236807f0004182804f096e388402f807c807b0fa40004021849e09640a6400d80263e04009843b00260aac7ba80130886004c155836f007e003408e85e50d8e13dc2828119000600f40108399016100f61c283590032391a010c03d01e50036009843f00260aac006801306e600041b782ab024a110c36385050a2a00840ca85e1096208da01fc43f0025008e011803d81ca03b40748cb480770c4400040098232015c1b8811900ae00241ba80008013046402b800905a21e0406983290396033406a8111022e0a2426f832903620e4c0c8855104923f5402540098232015c1b8837505ca0004088811705a2028c1de84df018a15447ea81f70b4e064401e803f036203240598e3b001200ec2e6821a818b0e4c00040a38232015c1b88111022e028c07a40bb800204b471d80de807f161c2bc803e80cb019400040b389be128c059403d84c600f204bc0970301028e1338190813f092415c409784ba060a048c03b0001023e177800080ef0fbc0d4400180ee00040e88377146901de08f8077018e109405d4077823a000408d81d0800301dc1bb800080ef023c53380770001023e08280018002027c06c8263012202160468056802f0a0402b40018212028c16b800104ba0a9c13380c5021e005c10b8085011e090c04b41098406097406282d7012e00d404782a704ce05ec08741078bba0d2c2f040bb802602ea03bc26300a60e6403b4105823a109406340f98232004a061c0c304ce0702061c1810133098c0c5400b801602640a6405386ee004a027c0c300a6013a06cc25d0189031e0a880c7023e2192063c0c710ee09740628151023221c440e803504c62104133884f02f620aa063c15104ba04d4062ca1706ee08ca061c30f009e0cac1988d9881670ef401f40a19e7a015204dc1fd00b501760da817d00aa07c202dc05701f2004c08d825b0026108c1b8826080b318b402bc05900ae030c12e81ce80af028402d80c700ae04440ed405b884a08a202bc059020a048402c81cf05660a14062805704122cdc0ab8df504ce165434c812300b607140c7819d01b1015e02e80b300ae036401a810680bb0a9407b8211059e2b742e083891e52093425c809b09e601740ba8185028208ba02cc01300b10286114823500ee098c0e740598236031c212826a800b047c0028117014204a408480590b2a16c42db812f035a066c35c835c825f046c1328252825307a413281868143057416280590b5616d40f8897b014104260098059025205fc08b80bd021216c4052412980260014132819e80b304a408f8059000a3f0c14641298c5a016416582df04e2376a080c26502510166165811b000a016416f811f04de0a84125815d05760404132803c820300141b8826500ed016616e811f0136046c0028059007a04040ae826501e90406165809b03e103d60948423024d026e0f68f2880b3016400282cb03e208940b5809b02960dc422886210a75026e112811f0aa20db409181990c42371202cc2cb036a09cc13a8058807b053421181c6800b06fc14d811b05e2047c009812f007a09a40e2809b03da001408085d103320aea04dc03d04d205a408b812f047e0e2c1658fd505f6010402380f4807b0bc401e824702a900160ae8169042208bc18c8004807b04bc08f811705e2084414d82cb0e7e08c42db85c51d4208bc02f81f109e617342e5803d0926026a118c117025e21f42db8ea0825f0a6c178821105ce0a6c1088231059609a40b48047025d0aee0bf8253884a04a204dc353013505560aa862d023e08d608d8425018d05561c5811f0026045c05e81550c4202920aac59505820c4c38385b70cca08d410240958596094a021c155012a010c5b54125860a2b84092404f9b42013c6cd42b9834a))) (q (q (ReplayFast.packedGroup 6 0x2a029c39100150146099800a8097109c005404986e6002a022c36f001500fe221800a807710ec00540018016110c000403581a60112018c11f001500be08c800a805b07c40fb8e07005d00a608e800a804b02fc01287391981009607880eb1a6d008621f800a803f0d4c048401381aa002e00280568003002c000825f018e3762000c03f0002370a005c0c51a090016002800b06ee004c1b8802506ea007c210819303ae095c070819d00e6090c34c81ef01561adc176813101b2008410a401f8216065c0ec8283033a007c34c815b0179008605c859501090016005800506ee00240148121108e027a005c00b06ee046c21180208017046c1bb83710042004c2128260800b0ddc002805b005a046c2128020800b00b41bb800b002600140258031014a042c1418035017900c61b88377001600b4002804b084202ac12b81ef006a0382016c377005a00a401d805a805b0ddc005801306e20094018801f084200b201dc3710842068a018c0a50216065c0ec8283009204ac05e402d815603840c981d704ae04ac0f7402986ee004c1b88029005a087420d8260805b108420e8226805300a400280090c7100a60148005044a0ddc029402986e206ec0de8359050e09c407b802900120dd41bb8103075600b405381ed006202a421883951d4a02ca018c09505f60f0c03140298d1609c429a81f505a63f541bb800b001200a40af82e307460482014c2710eea002c0048053024100960288029004a14d403a402580ba01440e9802506ee00a4005803100760164029c847018500ee31d8495068100a602881d300620174012837700aa00ec6d580290f1500ee02983770062014402a837106ea074c71d805d004a0dd475e809107e600ea02ac009061a048201dc3751d7a00ec2ad84b90a8a007c0dc8529024100ee1ba855100d20194133803a80a70dc41ba805103a638ec02a803100ba3af4012837700a615442ac8075012201841fe82670342028a029c05103a600c402e802506ee014c036854f096601d40b981750053003c014814e80db0dc41ba805d1d7a02ea029c18101323dac034405180620dd4012837706e2152c2aa855700da00240288e19024238ec165806f00a6019404b405380d6014c677406f839a211c1a7406d86e20ddc1ba802500ba3af4018854b0aaa155c285850100de02ec034c0e300da0622030c18100c201a40328cec80df002c7cf8e6900f21b8c0b8800f092a0282028c6d500a100ee0778061042600ec67b405d813a0ddc012837101c601740c4837500de15542a7855900da002c02a81d3019e18442e783ff15ea02ba037c377004a038c02e818900de1874036406f86ee0094071805d031201b41bb802501c601740c4837500de061c0ac807b0cc2149c331855b019e1904285850101ce0da401d818c80df0ddc07183751cd2036409882ed0a4e165405c818d016a00ec074836680db04fc2958159003e061a035c0bb1d7a050a014c21104e61554259806b00aa196410c8294804b0dd41b8806d0a96074c71d805500e215441bb806f0552075413f81b90052002c29880fd004a3be455880b3073e3982037c03106ee007c090406d89be00c41bb8137005219bc04f402989be00c41bb8137013e007c4d480290562051c13180c1006a07a2030c0b701de14ac068403186ee046c018809a80a704f40478126803f018402b805300da0984211801e80db0444018406186e2015a025c111009200c621280308093044401880f9083e087200fc1110061002e0038375003e002c1ba861d000e018404683fd051603746aa401f807a02d412a401b80da37040378d048017007c049800b0236018400d8fb30cde149c024804b04c607240608081015a059a00dc00b0236027a005c0610242001c030801b000e188c058800b00c20a2c06e8d36803f007c045809f05e60a22045c13b003f007c049813900931074110401f86ea187416b80590092007c55882db000e022c193866f06e209141fe80b38a9e0242049c00700c202cc049805b05ae01640248013003e03ea059c00700c202cc049c01300b60764049801a8167001c0098205043a018405e829100b602cc7d9866f02160b1c14140b38566016c0ff8201050605fc131815703f2067a030c61d041e045c088805900c2081c04f84a3051102b604081ff039101b603680ad000236e2037c06f1b9d02a67158ef91a3207ea03bc0a9019201dc0598cfe819333d401f8dc88153341c6eb80ad1ba1028e0c380e3027e00d40c440698442023c0eb405980ae25bc090403180d2004c12d803102de032402c814d0152162405140c980420a8c0b64085807602d41db4031804205b4018816100d2002406d824301fd00c602c814d0062021412740698042048202cc02104c605b2018c02104ba05b2010c02101b600c40a6806900ad00c601881c2804300c41278059029a0834010816f056e045c0f982930cbe039202cc0c900b20942064c11703e600840b781b30062093c15b801304b6032416481611cca197c33186310d0603fc03d852b04820afa010c021019a015a010c0310041039633080fe8063015c161862d04a205340fe8117000a07cc06d80ff02020af403d86610cc61a0c26f816f0366014c12d81af083a054c0a481eb006214ac0b040d58886035407280ad01663762074c6bd076d) (ReplayFast.packedGroup 4 0x2242001c0210092016400080050092000c019854080070014000804500923c8c00c82e9005200fc02f8ef90096020c75e800901be1b1c701800b00060f0c11188fb0045002e01b8423047900260008045000a012401f80351dae3894169805500123bec2908bd1005609c401082f9003d00260248045000a000401a8ed71c4a0b4c006801d1e42122c0048021003d002675e8e7a8003002402280050092000471d803f001601ac75e81f5035601fc480400180120002005c0490042004a000c04900420002004c031000a012400484b1095e12cc010803f0076014c26981f500162b2401e80b5002a251403e893e802b07d40328015195e0e74670401584ce0052005c9bf1202002c0328cad1a020d94678400b807a02d44e18051139100260028049001213942428207004200fc01d802900362d2c7198f9100fa23ec012400989b600240248045004200fc01d802f0052009c026802300163af471981a711f6032c00b400b80163bbc766808911f60104027404d808a01247c8801b060a01741bd8056804f136c5a5801b004e0c2402680228013016c26d8049056a00240228021007e07d40ae801b00bb009c1848eb30045016e02482b5000a1394242802100b300fc00d400b810e002a02bc0d70015010e021800a806700cc005405580ce)) (q (ReplayFast.packedGroup 2 0x12400480031c76074c010803f0052000472d8305060e0514227800f1c4201dc11e841f036d000601d8003000201140028049000e123c1cb83090022003c17480471c5a3f7c2b185e704fa0a1c0168540800f00140148021008a01240018e3b0012000401b800b000e381c021400b83a60a3c01c80b50846) (ReplayFast.packedGroup 0 0x45000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24746 : (runProg 6 (evenMask 217) (s24746,get4 s24746 0) p24746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h46 h56 h64 h72 h76 h80 h88 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4596,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1212,Z5638,Z1212,Z1212⟩,⟨(R u109 Z2319 109),(R Z6446 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u1 Z408 1),Z5163,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1494 93),Z5805,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2549 113),Z6660,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3531⟩,⟨⟨(R u80 Z709 80),(R Z5336 u56 56),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1756,(R Z6050 u70 70),Z1756,Z1756⟩,⟨Z2764,(R Z6865 u68 68),Z2764,Z2764⟩,Z3880⟩,⟨⟨Z992,(R Z5482 u103 103),Z992,Z992⟩,⟨(R u109 Z2121 109),Z6224,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2984 124),(R Z7575 u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5069 u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z1322 28),Z5675,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u46 (R u45 Z2337 45) 46),(R Z6486 u88 88),(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,(R u124 Z3297 124)⟩,⟨⟨Z492,Z5193,Z492,Z492⟩,⟨(R u93 Z1530 93),(R Z5849 u56 56),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2586 49),Z6694,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3632⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5369 u56 56),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R Z1813 u103 103),(R Z6092 u70 70),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2784,(R Z7064 u71 71),Z2784,Z2784⟩,(R Z4160 u103 103)⟩,⟨⟨Z1008,Z5537,Z1008,Z1008⟩,⟨Z2182,Z6274,Z2182,Z2182⟩,⟨(R Z3021 u60 60),(R Z7667 u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5105,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1375,(R Z5727 u103 103),Z1375,Z1375⟩,⟨(R u80 Z2480 80),Z6562,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3335⟩,⟨⟨(R u12 Z519 12),Z5248,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1569 29),(R Z5974 u68 68),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2628,(R (R Z6778 u64 64) u68 68),Z2628,Z2628⟩,Z3729⟩,⟨⟨Z924,Z5401,Z924,Z924⟩,⟨Z1846,(R Z6142 u71 71),Z1846,Z1846⟩,⟨(R Z2837 u103 103),Z7274,(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z4257⟩,⟨⟨Z1095,Z5566,Z1095,Z1095⟩,⟨Z2225,Z6374,Z2225,Z2225⟩,⟨Z3044,(R Z7753 u64 64),Z3044,Z3044⟩,Z4426⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5134 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 Z1424 28),(R Z5779 u56 56),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u113 Z2515 113),(R Z6598 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3463⟩,⟨⟨(R Z563 u76 76),(R Z5303 u56 56),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6014 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2673,(R (R Z6825 u68 68) u88 88),Z2673,Z2673⟩,Z3816⟩,⟨⟨Z969,Z5438,Z969,Z969⟩,⟨(R u104 Z1962 104),Z6182,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2921 113),(R Z7505 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4294⟩,⟨⟨Z1158,Z5610,Z1158,Z1158⟩,⟨(R u12 Z2249 12),Z6410,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 (R Z3103 u92 92) 124),Z7835,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4656,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5648 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u109 Z2323 109),(R Z6458 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3245⟩,⟨⟨(R u65 Z441 65),(R Z5170 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1498 93),(R Z5812 u56 56),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2553 113),Z6668,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3546⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5346,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1761,(R Z6062 u70 70),Z1761,Z1761⟩,⟨Z2771,(R (R Z6873 u64 64) u68 68),Z2771,Z2771⟩,Z4126⟩,⟨⟨Z996,(R Z5495 u56 56),Z996,Z996⟩,⟨Z2150,Z6238,Z2150,Z2150⟩,⟨(R u124 Z2988 124),Z7598,(R u124 Z2988 124),(R u124 Z2988 124)⟩,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5077,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1350,Z5691,Z1350,Z1350⟩,⟨(R u109 Z2411 109),Z6534,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u124 Z3303 124)⟩,⟨⟨Z504,Z5203,Z504,Z504⟩,⟨(R u93 Z1534 93),(R Z5858 u56 56),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2590 49),(R Z6708 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5376,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1818,(R (R Z6100 u64 64) u70 70),Z1818,Z1818⟩,⟨Z2805,(R (R (R Z7117 u64 64) u71 71) u88 88),Z2805,Z2805⟩,(R Z4174 u56 56)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5544,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z2187 u110 110),Z6284,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u124 Z3028 124),(R (R Z7677 u64 64) u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩,Z4381⟩⟩,⟨⟨⟨Z88,Z5110,Z88,Z88⟩,⟨(R Z1407 u92 92),Z5736,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2497 49),Z6574,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3353⟩,⟨⟨Z531,Z5263,Z531,Z531⟩,⟨(R u93 Z1583 93),(R (R Z5982 u68 68) u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2652 u60 60),(R Z6800 u68 68),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3764⟩,⟨⟨Z929,Z5410,Z929,Z929⟩,⟨Z1852,(R Z6152 u71 71),Z1852,Z1852⟩,⟨Z2868,Z7328,Z2868,Z2868⟩,Z4262⟩,⟨⟨Z1114,(R Z5573 u56 56),Z1114,Z1114⟩,⟨Z2234,Z6382,Z2234,Z2234⟩,⟨(R u124 Z3081 124),Z7777,(R u124 Z3081 124),(R u124 Z3081 124)⟩,Z4452⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5143,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u28 Z1435 28) u60 60),(R Z5785 u56 56),(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,⟨(R u113 Z2519 113),Z6634,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3489⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5314,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6022 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2682 49),(R Z6841 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3843⟩,⟨⟨Z979,Z5448,Z979,Z979⟩,⟨(R (R (R Z1999 u37 37) u40 40) u47 47),Z6196,(R (R (R Z1999 u37 37) u40 40) u47 47),(R (R (R Z1999 u37 37) u40 40) u47 47)⟩,⟨Z2946,Z7522,Z2946,Z2946⟩,(R Z4300 u56 56)⟩,⟨⟨Z1172,Z5615,Z1172,Z1172⟩,⟨(R u12 Z2257 12),Z6422,(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u109 (R u93 Z3150 93) 109),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4704,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1281 93),Z5658,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6470 u88 88),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3261⟩,⟨⟨Z459,(R Z5179 u56 56),Z459,Z459⟩,⟨(R u29 Z1504 29),(R Z5821 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2557 113),Z6676,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3589⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5352,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1770,(R Z6076 u70 70),Z1770,Z1770⟩,⟨Z2776,(R Z6925 u70 70),Z2776,Z2776⟩,Z4136⟩,⟨⟨(R u28 Z1000 28),(R Z5505 u56 56),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z2156,(R Z6248 u88 88),Z2156,Z2156⟩,⟨Z2992,Z7625,Z2992,Z2992⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5083,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1356 u92 92),(R Z5709 u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2433 u103 103),Z6546,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3317⟩,⟨⟨(R Z508 u76 76),(R Z5218 u56 56),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1555 29),(R (R Z5954 u68 68) u70 70),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2604 113),(R Z6748 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3645⟩,⟨⟨Z904,Z5381,Z904,Z904⟩,⟨Z1826,(R Z6116 u71 71),Z1826,Z1826⟩,⟨Z2818,Z7175,Z2818,Z2818⟩,Z4190⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R Z5551 u103 103),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z2198,Z6350,Z2198,Z2198⟩,⟨(R u124 Z3032 124),Z7734,(R u124 Z3032 124),(R u124 Z3032 124)⟩,Z4388⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5118,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1411 u92 92),Z5745,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2507 113),Z6582,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3373⟩,⟨⟨Z555,Z5272,Z555,Z555⟩,⟨(R u93 Z1593 93),(R Z5994 u68 68),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u124 Z2662 124),(R Z6812 u68 68),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3793⟩,⟨⟨Z934,Z5418,Z934,Z934⟩,⟨(R u104 Z1861 104),(R Z6160 u71 71),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u104 Z2874 104),Z7363,(R u104 Z2874 104),(R u104 Z2874 104)⟩,Z4273⟩,⟨⟨(R Z1143 u88 88),Z5588,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2238,Z6390,Z2238,Z2238⟩,⟨(R u124 Z3089 124),Z7782,(R u124 Z3089 124),(R u124 Z3089 124)⟩,Z4466⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z5149 u103 103),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1486 93),(R Z5794 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2524 49),Z6644,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3496⟩,⟨⟨(R u12 Z580 12),(R Z5323 u56 56),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1733,(R (R Z6030 u70 70) u71 71),Z1733,Z1733⟩,⟨(R u113 Z2719 113),(R Z6849 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3854⟩,⟨⟨Z983,Z5468,Z983,Z983⟩,⟨(R u104 (R u72 Z2072 72) 104),Z6208,(R u104 (R u72 Z2072 72) 104),(R u104 (R u72 Z2072 72) 104)⟩,⟨(R Z2970 u60 60),Z7547,(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4313⟩,⟨⟨(R (R Z1195 u71 71) u88 88),Z5620,(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2270,Z6430,Z2270,Z2270⟩,Z3195,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5060,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1293 93),Z5671,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u46 (R u45 Z2333 45) 46),(R Z6478 u88 88),(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,Z3293⟩,⟨⟨(R u12 Z472 12),Z5186,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1510 29),Z5838,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2576 49),Z6684,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3614⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5359 u56 56),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1791,(R Z6084 u70 70),Z1791,Z1791⟩,⟨Z2780,(R Z7029 u70 70),Z2780,Z2780⟩,Z4146⟩,⟨⟨(R u28 Z1004 28),Z5516,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z2171,Z6266,Z2171,Z2171⟩,⟨Z3012,(R Z7646 u88 88),Z3012,Z3012⟩,(R Z4356 u56 56)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5097,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1360,Z5719,Z1360,Z1360⟩,⟨(R u104 Z2469 104),Z6554,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3325⟩,⟨⟨Z512,Z5242,Z512,Z512⟩,⟨(R u29 Z1565 29),(R Z5962 u68 68),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2614 113),(R (R Z6763 u64 64) u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3716⟩,⟨⟨Z920,(R Z5392 u103 103),Z920,Z920⟩,⟨Z1833,(R (R Z6124 u71 71) u88 88),Z1833,Z1833⟩,⟨Z2831,(R Z7231 u88 88),Z2831,Z2831⟩,Z4213⟩,⟨⟨(R u93 Z1077 93),Z5557,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2217,Z6362,Z2217,Z2217⟩,⟨Z3037,(R Z7740 u64 64),Z3037,Z3037⟩,(R Z4405 u56 56)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5125,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z5763 u103 103),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u113 Z2511 113),Z6590,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3388⟩,⟨⟨(R Z559 u76 76),Z5283,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6006 u68 68),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u124 Z2668 124),(R (R Z6819 u68 68) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3799⟩,⟨⟨Z960,(R Z5427 u56 56),Z960,Z960⟩,⟨(R Z1920 u103 103),Z6170,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u104 Z2883 104),(R Z7489 u88 88),(R u104 Z2883 104),(R u104 Z2883 104)⟩,(R Z4282 u103 103)⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z5598,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2242,(R Z6398 u64 64),Z2242,Z2242⟩,⟨(R u124 Z3099 124),(R Z7822 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩,Z4494⟩⟩,⟨⟨⟨Z317,(R Z5157 u103 103),Z317,Z317⟩,⟨(R u93 Z1490 93),Z5800,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2529 49),(R Z6652 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3503⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5330,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1737,(R Z6038 u70 70),Z1737,Z1737⟩,⟨Z2742,(R Z6853 u68 68),Z2742,Z2742⟩,Z3861⟩,⟨⟨Z988,Z5476,Z988,Z988⟩,⟨(R u104 (R Z2077 u103 103) 104),Z6216,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u124 Z2976 124),(R Z7560 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩,Z4318⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R (R Z5628 u56 56) u103 103),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u124 Z2280 124),Z6438,(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R Z3207 u110 110),(R Z4573 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4616,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5643 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u109 Z2320 109),(R Z6448 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R (R Z429 u13 13) u41 41),Z5164,(R (R Z429 u13 13) u41 41),(R (R Z429 u13 13) u41 41)⟩,⟨(R u93 Z1495 93),(R Z5807 u56 56),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2550 113),Z6662,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3540⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z5340,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1757,(R Z6052 u70 70),Z1757,Z1757⟩,⟨Z2768,(R Z6866 u68 68),Z2768,Z2768⟩,Z3881⟩,⟨⟨Z993,(R (R Z5484 u56 56) u103 103),Z993,Z993⟩,⟨(R u109 Z2128 109),Z6228,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2985 124),(R (R Z7577 u64 64) u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5071,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z1323 28),(R Z5676 u56 56),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u46 (R u45 Z2338 45) 46),(R Z6488 u88 88),(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,Z3299⟩,⟨⟨Z495,Z5194,Z495,Z495⟩,⟨(R u93 Z1531 93),Z5852,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2587 49),Z6696,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5371,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1814 u103 103),(R Z6094 u70 70),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2785,(R Z7100 u71 71),Z2785,Z2785⟩,Z4168⟩,⟨⟨(R u28 Z1009 28),(R Z5538 u56 56),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R Z2183 u110 110),Z6276,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3023 u60 60),(R Z7668 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4376⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5106,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1380,(R (R Z5728 u56 56) u103 103),Z1380,Z1380⟩,⟨(R u104 (R u80 Z2481 80) 104),Z6564,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,Z3339⟩,⟨⟨(R u12 Z522 12),Z5249,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1580 93),(R Z5976 u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6793 u68 68),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3756⟩,⟨⟨Z925,Z5403,Z925,Z925⟩,⟨Z1847,(R Z6146 u71 71),Z1847,Z1847⟩,⟨(R Z2838 u103 103),(R Z7277 u64 64),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z4258⟩,⟨⟨Z1107,(R Z5568 u56 56),Z1107,Z1107⟩,⟨Z2229,Z6376,Z2229,Z2229⟩,⟨Z3051,(R Z7758 u64 64),Z3051,Z3051⟩,Z4432⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z5136,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5781,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u113 Z2516 113),(R Z6600 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3464⟩,⟨⟨(R u12 Z567 12),Z5305,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6016 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2674 124),(R (R Z6826 u68 68) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3823⟩,⟨⟨Z970,(R Z5439 u56 56),Z970,Z970⟩,⟨(R (R Z1975 u70 70) u110 110),Z6184,(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,⟨(R u113 Z2927 113),(R Z7506 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4296⟩,⟨⟨Z1160,Z5611,Z1160,Z1160⟩,⟨(R u12 Z2251 12),Z6412,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7844,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4660 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1254,(R Z5649 u56 56),Z1254,Z1254⟩,⟨(R u109 Z2324 109),(R Z6460 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3258⟩,⟨⟨(R u65 Z446 65),Z5172,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1499 93),(R Z5813 u56 56),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2554 113),(R Z6670 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3547⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z5347,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1762,(R Z6066 u70 70),Z1762,Z1762⟩,⟨Z2773,(R Z6876 u68 68),Z2773,Z2773⟩,Z4128⟩,⟨⟨(R u28 Z997 28),(R Z5499 u56 56),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z2151,Z6240,Z2151,Z2151⟩,⟨Z2989,Z7599,Z2989,Z2989⟩,(R Z4340 u103 103)⟩⟩,⟨⟨⟨Z35,Z5078,Z35,Z35⟩,⟨Z1353,Z5693,Z1353,Z1353⟩,⟨(R u109 Z2420 109),Z6536,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3305⟩,⟨⟨Z505,(R Z5204 u56 56),Z505,Z505⟩,⟨(R u93 Z1535 93),(R Z5864 u56 56),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2591 49),(R Z6712 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5377,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1820,(R Z6102 u71 71),Z1820,Z1820⟩,⟨Z2807,(R Z7154 u71 71),Z2807,Z2807⟩,(R Z4176 u56 56)⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5545,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R Z2188 u110 110),Z6288,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u124 Z3029 124),(R Z7680 u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩,Z4382⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5111 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1408 u92 92),Z5738,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2498 49),Z6576,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3357⟩,⟨⟨Z550,(R Z5264 u56 56),Z550,Z550⟩,⟨(R u93 Z1590 93),(R (R Z5984 u68 68) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6803 u68 68),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3765⟩,⟨⟨Z931,Z5411,Z931,Z931⟩,⟨(R u104 Z1855 104),(R Z6154 u71 71),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u104 Z2869 104),(R Z7336 u88 88),(R u104 Z2869 104),(R u104 Z2869 104)⟩,Z4265⟩,⟨⟨Z1117,(R Z5577 u56 56),Z1117,Z1117⟩,⟨Z2235,Z6384,Z2235,Z2235⟩,⟨(R u124 Z3083 124),Z7779,(R u124 Z3083 124),(R u124 Z3083 124)⟩,(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R Z5144 u56 56),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5789 u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2521 113),Z6636,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3491⟩,⟨⟨(R u12 Z574 12),Z5317,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6024 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2708 113),(R Z6842 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3847⟩,⟨⟨Z980,(R Z5460 u56 56),Z980,Z980⟩,⟨(R (R (R Z2001 u37 37) u40 40) u47 47),Z6198,(R (R (R Z2001 u37 37) u40 40) u47 47),(R (R (R Z2001 u37 37) u40 40) u47 47)⟩,⟨Z2965,Z7524,Z2965,Z2965⟩,Z4305⟩,⟨⟨Z1174,Z5616,Z1174,Z1174⟩,⟨(R u12 Z2260 12),Z6424,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u109 (R u93 Z3151 93) 109),Z4526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4713 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1286 93),(R Z5659 u56 56),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u46 (R u45 Z2330 45) 46),(R Z6472 u88 88),(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,Z3263⟩,⟨⟨(R u12 Z460 12),Z5181,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1505 29),(R (R Z5828 u56 56) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2558 113),Z6678,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3591⟩,⟨⟨(R u80 Z806 80),Z5353,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1787,(R Z6078 u70 70),Z1787,Z1787⟩,⟨Z2777,(R Z6952 u70 70),Z2777,Z2777⟩,Z4138⟩,⟨⟨Z1001,Z5511,Z1001,Z1001⟩,⟨Z2164,Z6256,Z2164,Z2164⟩,⟨Z2997,(R Z7629 u64 64),Z2997,Z2997⟩,Z4352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5086,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1357 u92 92),Z5712,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2435,Z6548,Z2435,Z2435⟩,Z3318⟩,⟨⟨(R Z509 u76 76),Z5226,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1556 29),(R (R Z5956 u68 68) u70 70),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2605 113),(R (R Z6752 u68 68) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3649⟩,⟨⟨Z906,Z5383,Z906,Z906⟩,⟨Z1827,(R Z6118 u71 71),Z1827,Z1827⟩,⟨Z2820,(R Z7176 u88 88),Z2820,Z2820⟩,Z4194⟩,⟨⟨(R u29 Z1044 29),Z5552,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2209,Z6352,Z2209,Z2209⟩,⟨(R u124 Z3033 124),Z7735,(R u124 Z3033 124),(R u124 Z3033 124)⟩,(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5119 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1412,Z5746,Z1412,Z1412⟩,⟨(R u113 Z2508 113),Z6584,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3375⟩,⟨⟨Z556,Z5278,Z556,Z556⟩,⟨(R u93 Z1594 93),(R Z5996 u68 68),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u124 Z2663 124),(R Z6814 u68 68),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3794⟩,⟨⟨Z936,Z5422,Z936,Z936⟩,⟨(R Z1868 u68 68),(R Z6164 u71 71),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2877,Z7379,Z2877,Z2877⟩,Z4274⟩,⟨⟨(R (R Z1144 u70 70) u88 88),Z5589,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2239,Z6392,Z2239,Z2239⟩,⟨(R u124 Z3090 124),(R Z7786 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩,Z4470⟩⟩,⟨⟨⟨(R Z269 u8 8),Z5151,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1487 93),Z5796,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2525 49),Z6646,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3498⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5327,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1734,(R (R Z6032 u70 70) u71 71),Z1734,Z1734⟩,⟨(R u113 Z2720 113),(R Z6850 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3855⟩,⟨⟨Z984,(R Z5469 u56 56),Z984,Z984⟩,⟨(R u104 (R u72 Z2074 72) 104),Z6210,(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,⟨Z2971,(R Z7551 u64 64),Z2971,Z2971⟩,Z4314⟩,⟨⟨(R Z1196 u88 88),(R Z5621 u56 56),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u124 Z2271 124),Z6432,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3197,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5062,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1299 93),(R Z5672 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u46 (R u45 Z2334 45) 46),(R Z6480 u88 88),(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,Z3294⟩,⟨⟨(R u12 Z475 12),(R Z5188 u56 56),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1527 93),(R Z5843 u56 56),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2577 49),(R Z6688 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3615⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5361,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1799,(R Z6086 u70 70),Z1799,Z1799⟩,⟨Z2781,(R Z7055 u71 71),Z2781,Z2781⟩,Z4148⟩,⟨⟨Z1005,(R Z5517 u56 56),Z1005,Z1005⟩,⟨Z2176,Z6268,Z2176,Z2176⟩,⟨Z3017,(R Z7653 u88 88),Z3017,Z3017⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5098 u56 56),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z1368 28),Z5720,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6556,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,Z3326⟩,⟨⟨(R u12 Z513 12),(R Z5243 u56 56),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1566 29),(R Z5964 u68 68),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2615 113),(R (R Z6767 u68 68) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3719⟩,⟨⟨Z921,(R (R Z5393 u56 56) u103 103),Z921,Z921⟩,⟨Z1834,(R Z6130 u71 71),Z1834,Z1834⟩,⟨(R Z2834 u103 103),Z7250,(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z4234⟩,⟨⟨(R u93 Z1082 93),Z5558,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2220,Z6364,Z2220,Z2220⟩,⟨Z3038,Z7748,Z3038,Z3038⟩,(R Z4408 u56 56)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5126,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u28 Z1418 28),Z5768,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u113 Z2512 113),Z6592,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3405⟩,⟨⟨(R Z560 u76 76),(R Z5294 u56 56),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u80 Z1642 80),(R Z6008 u68 68),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u124 Z2669 124),(R (R Z6820 u68 68) u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3800⟩,⟨⟨Z962,Z5433,Z962,Z962⟩,⟨Z1924,Z6172,Z1924,Z1924⟩,⟨(R Z2888 u88 88),Z7495,(R Z2888 u88 88),(R Z2888 u88 88)⟩,Z4288⟩,⟨⟨Z1148,Z5599,Z1148,Z1148⟩,⟨Z2244,(R Z6400 u64 64),Z2244,Z2244⟩,⟨(R u124 (R Z3100 u92 92) 124),Z7825,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩,Z4496⟩⟩,⟨⟨⟨Z320,Z5158,Z320,Z320⟩,⟨(R u93 Z1491 93),Z5801,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2530 49),Z6654,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3505⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5331,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1749,(R Z6040 u70 70),Z1749,Z1749⟩,⟨Z2754,(R (R Z6855 u64 64) u68 68),Z2754,Z2754⟩,Z3866⟩,⟨⟨Z989,(R Z5477 u56 56),Z989,Z989⟩,⟨(R u109 Z2110 109),Z6218,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2978,(R Z7565 u64 64),Z2978,Z2978⟩,Z4319⟩,⟨⟨(R Z1200 u71 71),Z5632,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u124 Z2282 124),Z6440,(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R Z3208 u110 110),(R Z4576 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4652,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5645,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u109 Z2321 109),(R Z6454 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R u65 Z434 65),(R Z5167 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1496 93),Z5809,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2551 113),Z6664,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3542⟩,⟨⟨Z724,Z5342,Z724,Z724⟩,⟨Z1759,(R (R Z6054 u70 70) u88 88),Z1759,Z1759⟩,⟨Z2769,(R (R Z6868 u64 64) u68 68),Z2769,Z2769⟩,Z3882⟩,⟨⟨(R u28 Z994 28),(R Z5490 u56 56),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z2133,(R Z6230 u64 64),Z2133,Z2133⟩,⟨(R u124 Z2986 124),Z7588,(R u124 Z2986 124),(R u124 Z2986 124)⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5073,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1327,Z5678,Z1327,Z1327⟩,⟨(R u46 (R u45 Z2339 45) 46),(R (R Z6490 u64 64) u88 88),(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,(R u124 Z3301 124)⟩,⟨⟨Z502,Z5197,Z502,Z502⟩,⟨(R u93 Z1532 93),(R Z5853 u56 56),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2588 49),(R Z6700 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5374 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1815,(R Z6096 u70 70),Z1815,Z1815⟩,⟨Z2786,(R (R Z7106 u64 64) u71 71),Z2786,Z2786⟩,Z4170⟩,⟨⟨Z1019,Z5542,Z1019,Z1019⟩,⟨(R Z2184 u110 110),Z6278,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3025,(R Z7669 u88 88),Z3025,Z3025⟩,Z4378⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5108,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1400,Z5733,Z1400,Z1400⟩,⟨(R u49 Z2490 49),(R Z6566 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3351⟩,⟨⟨Z524,Z5253,Z524,Z524⟩,⟨(R u93 Z1581 93),(R Z5978 u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z6794 u68 68) u88 88),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3758⟩,⟨⟨Z926,(R Z5404 u56 56),Z926,Z926⟩,⟨(R u104 Z1849 104),(R Z6148 u71 71),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2839 u103 103),Z7285,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4259⟩,⟨⟨Z1108,Z5570,Z1108,Z1108⟩,⟨Z2230,Z6378,Z2230,Z2230⟩,⟨(R u124 Z3079 124),Z7761,(R u124 Z3079 124),(R u124 Z3079 124)⟩,Z4442⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5138,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5782,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u113 Z2517 113),Z6630,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3465⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5312,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6018 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2677,(R (R (R Z6828 u64 64) u68 68) u88 88),Z2677,Z2677⟩,Z3830⟩,⟨⟨Z971,Z5442,Z971,Z971⟩,⟨Z1996,(R Z6186 u88 88),Z1996,Z1996⟩,⟨(R u113 Z2933 113),(R Z7509 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4297 u56 56)⟩,⟨⟨Z1165,Z5612,Z1165,Z1165⟩,⟨Z2253,Z6414,Z2253,Z2253⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7846,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4694 u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1255 29),Z5653,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2325 109),(R Z6466 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3259⟩,⟨⟨(R u65 Z447 65),Z5173,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1502 29),Z5816,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2555 113),(R Z6672 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3550⟩,⟨⟨(R u80 Z757 80),(R Z5348 u56 56),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1763,(R Z6068 u70 70),Z1763,Z1763⟩,⟨Z2774,(R (R Z6877 u64 64) u68 68),Z2774,Z2774⟩,Z4130⟩,⟨⟨(R u28 Z998 28),Z5501,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z2152,Z6242,Z2152,Z2152⟩,⟨Z2990,Z7614,Z2990,Z2990⟩,Z4342⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5079,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1354 u92 92),(R Z5698 u56 56),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2421 109),Z6542,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u124 Z3308 124)⟩,⟨⟨(R Z506 u76 76),Z5213,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1536 93),(R Z5865 u56 56),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2602 113),(R (R Z6741 u68 68) u71 71),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5378 u56 56),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1821,(R Z6106 u71 71),Z1821,Z1821⟩,⟨Z2815,(R Z7165 u71 71),Z2815,Z2815⟩,Z4182⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z5546,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z2189,(R Z6290 u64 64),Z2189,Z2189⟩,⟨(R u124 Z3030 124),(R (R Z7684 u64 64) u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩,Z4383⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5113,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1409 u92 92),(R Z5739 u56 56),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2505 49),Z6578,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3359⟩,⟨⟨Z551,Z5266,Z551,Z551⟩,⟨(R u93 Z1591 93),(R Z5990 u68 68),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z6805 u64 64) u68 68),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3767⟩,⟨⟨Z932,(R Z5413 u56 56),Z932,Z932⟩,⟨(R u104 Z1856 104),(R Z6156 u71 71),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2871,(R Z7339 u88 88),Z2871,Z2871⟩,Z4266⟩,⟨⟨Z1139,Z5579,Z1139,Z1139⟩,⟨Z2236,Z6386,Z2236,Z2236⟩,⟨(R u124 Z3084 124),Z7780,(R u124 Z3084 124),(R u124 Z3084 124)⟩,Z4462⟩⟩,⟨⟨⟨Z256,Z5146,Z256,Z256⟩,⟨(R u93 Z1484 93),(R Z5791 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2522,Z6638,Z2522,Z2522⟩,Z3493⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5318,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1712,(R (R Z6026 u64 64) u68 68),Z1712,Z1712⟩,⟨(R u113 Z2713 113),(R Z6844 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3848⟩,⟨⟨Z981,Z5464,Z981,Z981⟩,⟨(R u104 (R u72 Z2069 72) 104),Z6200,(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,⟨(R Z2967 u60 60),(R Z7530 u64 64),(R Z2967 u60 60),(R Z2967 u60 60)⟩,Z4306⟩,⟨⟨Z1187,Z5618,Z1187,Z1187⟩,⟨(R Z2263 u60 60),Z6426,(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3158,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4716 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1287 93),Z5667,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u46 (R u45 Z2331 45) 46),(R Z6474 u88 88),(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,(R u124 Z3291 124)⟩,⟨⟨Z465,(R Z5183 u56 56),Z465,Z465⟩,⟨(R u29 Z1508 29),(R Z5830 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2574,Z6680,Z2574,Z2574⟩,Z3593⟩,⟨⟨(R u80 Z807 80),Z5356,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1788,(R Z6080 u70 70),Z1788,Z1788⟩,⟨Z2778,(R (R Z6975 u70 70) u88 88),Z2778,Z2778⟩,Z4142⟩,⟨⟨Z1002,Z5512,Z1002,Z1002⟩,⟨Z2166,Z6258,Z2166,Z2166⟩,⟨Z2999,(R Z7643 u88 88),Z2999,Z2999⟩,(R Z4353 u56 56)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5089,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1358,(R Z5713 u56 56),Z1358,Z1358⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),Z6550,(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,Z3319⟩,⟨⟨Z510,(R Z5227 u103 103),Z510,Z510⟩,⟨(R u29 Z1557 29),(R (R Z5958 u68 68) u71 71),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2612 113),(R Z6757 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3651⟩,⟨⟨Z907,Z5385,Z907,Z907⟩,⟨Z1828,(R Z6120 u71 71),Z1828,Z1828⟩,⟨Z2822,Z7181,Z2822,Z2822⟩,Z4196⟩,⟨⟨(R u93 Z1070 93),Z5554,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2212 u41 41) u47 47),(R Z6354 u88 88),(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨(R u124 Z3034 124),Z7738,(R u124 Z3034 124),(R u124 Z3034 124)⟩,Z4402⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5122,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u28 Z1414 28),(R Z5748 u56 56),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u113 Z2509 113),Z6586,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3382⟩,⟨⟨Z557,Z5280,Z557,Z557⟩,⟨(R u93 Z1595 93),(R Z6002 u68 68),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u124 Z2665 124),(R Z6815 u68 68),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3795⟩,⟨⟨Z957,(R Z5423 u103 103),Z957,Z957⟩,⟨(R u109 Z1905 109),(R (R Z6166 u64 64) u71 71),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u104 Z2878 104),(R Z7382 u64 64),(R u104 Z2878 104),(R u104 Z2878 104)⟩,Z4276⟩,⟨⟨(R (R Z1145 u70 70) u88 88),Z5593,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2240,Z6394,Z2240,Z2240⟩,⟨(R u124 Z3092 124),Z7789,(R u124 Z3092 124),(R u124 Z3092 124)⟩,Z4476⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5152,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1488 93),Z5797,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2526 49),Z6648,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3500⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5328,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1735,(R Z6034 u70 70),Z1735,Z1735⟩,⟨Z2731,(R Z6851 u68 68),Z2731,Z2731⟩,Z3856⟩,⟨⟨Z985,(R Z5473 u103 103),Z985,Z985⟩,⟨(R u104 (R u72 Z2075 72) 104),Z6212,(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,⟨(R u124 Z2973 124),(R Z7556 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4315⟩,⟨⟨(R (R Z1197 u71 71) u88 88),Z5623,(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R u124 Z2274 124),Z6434,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R Z3205 u110 110),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5063,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1307,Z5673,Z1307,Z1307⟩,⟨(R u46 (R u45 Z2335 45) 46),(R Z6482 u88 88),(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,(R u124 Z3295 124)⟩,⟨⟨Z478,(R Z5189 u56 56),Z478,Z478⟩,⟨(R u93 Z1528 93),Z5845,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2578 49),Z6690,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3617⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5363,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1811,(R Z6088 u70 70),Z1811,Z1811⟩,⟨Z2782,(R (R Z7056 u71 71) u88 88),Z2782,Z2782⟩,Z4152⟩,⟨⟨(R u28 Z1006 28),Z5522,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z2177,Z6270,Z2177,Z2177⟩,⟨Z3018,(R Z7654 u88 88),Z3018,Z3018⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5100,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z1369 28),(R Z5721 u56 56),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u104 Z2478 104),Z6558,(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3328⟩,⟨⟨(R u12 Z515 12),Z5245,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1567 29),(R Z5966 u68 68),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2616 113),(R Z6772 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3721⟩,⟨⟨Z922,Z5398,Z922,Z922⟩,⟨Z1838,(R Z6132 u71 71),Z1838,Z1838⟩,⟨Z2835,(R Z7256 u64 64),Z2835,Z2835⟩,Z4254⟩,⟨⟨(R u93 Z1083 93),(R Z5560 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2223,Z6366,Z2223,Z2223⟩,⟨Z3042,Z7751,Z3042,Z3042⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5129,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R Z5770 u56 56),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u113 Z2513 113),Z6594,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3460⟩,⟨⟨(R Z561 u76 76),Z5296,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u80 Z1648 80),(R Z6010 u68 68),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u124 Z2671 124),(R (R Z6822 u68 68) u88 88),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3811⟩,⟨⟨Z967,Z5434,Z967,Z967⟩,⟨Z1943,Z6178,Z1943,Z1943⟩,⟨Z2893,Z7498,Z2893,Z2893⟩,Z4290⟩,⟨⟨Z1154,Z5603,Z1154,Z1154⟩,⟨(R u12 Z2246 12),(R Z6402 u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7826 u64 64),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩,(R Z4498 u56 56)⟩⟩,⟨⟨⟨(R Z321 u8 8),Z5160,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1492 93),Z5802,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2531 49),Z6656,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3506⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5333,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1751,(R Z6046 u70 70),Z1751,Z1751⟩,⟨(R Z2757 u56 56),(R Z6863 u68 68),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3868⟩,⟨⟨Z990,Z5479,Z990,Z990⟩,⟨(R u109 Z2115 109),Z6220,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2979,(R Z7571 u88 88),Z2979,Z2979⟩,Z4322⟩,⟨⟨Z1202,Z5633,Z1202,Z1202⟩,⟨(R Z2290 u76 76),Z6442,(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R Z3209 u110 110),Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4654,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5646,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u109 Z2322 109),(R Z6456 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3242⟩,⟨⟨(R u65 Z440 65),(R (R Z5168 u56 56) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1497 93),Z5810,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2552 113),Z6666,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3545⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z5343,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨Z1760,(R (R Z6056 u70 70) u88 88),Z1760,Z1760⟩,⟨Z2770,(R Z6869 u68 68),Z2770,Z2770⟩,Z3885⟩,⟨⟨Z995,Z5492,Z995,Z995⟩,⟨Z2136,(R Z6232 u64 64),Z2136,Z2136⟩,⟨(R u124 Z2987 124),Z7590,(R u124 Z2987 124),(R u124 Z2987 124)⟩,Z4336⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5074,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1341,(R Z5689 u56 56),Z1341,Z1341⟩,⟨(R u109 Z2409 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u124 Z3302 124)⟩,⟨⟨Z503,Z5198,Z503,Z503⟩,⟨(R u93 Z1533 93),Z5855,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2589 49),Z6704,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3637⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5375,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1817 u103 103),(R (R Z6098 u64 64) u70 70),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2787,(R (R Z7111 u71 71) u88 88),Z2787,Z2787⟩,Z4172⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z5543 u103 103),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R Z2185 u110 110),Z6280,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u124 Z3026 124),(R (R Z7672 u64 64) u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩,Z4380⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z5109,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1406,(R Z5734 u56 56),Z1406,Z1406⟩,⟨(R u49 Z2494 49),(R Z6568 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3352⟩,⟨⟨Z525,Z5256,Z525,Z525⟩,⟨(R u93 Z1582 93),(R Z5980 u68 68),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2651 u56 56),(R Z6799 u68 68),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3763⟩,⟨⟨Z927,(R Z5408 u56 56),Z927,Z927⟩,⟨(R u104 Z1850 104),(R Z6150 u71 71),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2867,(R Z7320 u88 88),Z2867,Z2867⟩,Z4260⟩,⟨⟨Z1111,Z5572,Z1111,Z1111⟩,⟨Z2232,Z6380,Z2232,Z2232⟩,⟨(R u124 Z3080 124),Z7776,(R u124 Z3080 124),(R u124 Z3080 124)⟩,Z4450⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5139,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R Z5784 u56 56),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u113 Z2518 113),Z6632,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3488⟩,⟨⟨(R u12 Z569 12),Z5313,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6020 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2681,(R Z6839 u68 68),Z2681,Z2681⟩,Z3842⟩,⟨⟨Z972,Z5445,Z972,Z972⟩,⟨(R (R (R Z1998 u37 37) u40 40) u47 47),Z6194,(R (R (R Z1998 u37 37) u40 40) u47 47),(R (R (R Z1998 u37 37) u40 40) u47 47)⟩,⟨Z2942,(R (R Z7511 u64 64) u88 88),Z2942,Z2942⟩,(R Z4298 u56 56)⟩,⟨⟨Z1167,(R Z5613 u56 56),Z1167,Z1167⟩,⟨(R u12 Z2255 12),Z6416,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7848 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4696 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1266 29),Z5654,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2326 109),(R Z6468 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3260⟩,⟨⟨Z455,Z5176,Z455,Z455⟩,⟨(R u29 Z1503 29),(R (R Z5819 u56 56) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2556 113),Z6674,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3585⟩,⟨⟨(R Z776 u71 71),Z5350,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1765,(R Z6074 u70 70),Z1765,Z1765⟩,⟨Z2775,(R (R Z6882 u64 64) u68 68),Z2775,Z2775⟩,Z4132⟩,⟨⟨Z999,(R Z5504 u56 56),Z999,Z999⟩,⟨(R u46 Z2153 46),(R Z6246 u88 88),(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨Z2991,(R Z7622 u64 64),Z2991,Z2991⟩,Z4346⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5081,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1355 u92 92),Z5700,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2424 109),Z6544,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3314⟩,⟨⟨(R Z507 u76 76),Z5216,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1553,Z5868,Z1553,Z1553⟩,⟨(R u113 Z2603 113),(R (R Z6744 u68 68) u71 71),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3644⟩,⟨⟨Z883,Z5380,Z883,Z883⟩,⟨Z1822,(R Z6114 u71 71),Z1822,Z1822⟩,⟨Z2817,(R (R Z7169 u64 64) u71 71),Z2817,Z2817⟩,Z4188⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R Z5547 u56 56),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z2197,(R Z6292 u64 64),Z2197,Z2197⟩,⟨(R u124 Z3031 124),(R (R Z7687 u64 64) u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩,Z4384⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5117,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1410 u92 92),(R Z5743 u56 56),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2506 113),Z6580,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3372⟩,⟨⟨Z554,Z5267,Z554,Z554⟩,⟨(R u93 Z1592 93),(R Z5992 u68 68),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u124 Z2659 124),(R (R Z6806 u68 68) u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3774⟩,⟨⟨Z933,Z5417,Z933,Z933⟩,⟨Z1858,(R Z6158 u71 71),Z1858,Z1858⟩,⟨(R u104 Z2872 104),Z7355,(R u104 Z2872 104),(R u104 Z2872 104)⟩,Z4270⟩,⟨⟨(R (R Z1142 u70 70) u88 88),(R Z5582 u56 56),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2237,Z6388,Z2237,Z2237⟩,⟨(R u124 Z3086 124),(R Z7781 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩,Z4464⟩⟩,⟨⟨⟨Z267,Z5147,Z267,Z267⟩,⟨(R u93 Z1485 93),(R (R Z5792 u56 56) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2523 49),Z6640,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3495⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z5319 u103 103),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1723,(R (R Z6028 u64 64) u68 68),Z1723,Z1723⟩,⟨(R u113 Z2714 113),(R (R Z6847 u64 64) u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3850⟩,⟨⟨Z982,Z5467,Z982,Z982⟩,⟨(R u104 (R u72 Z2071 72) 104),Z6206,(R u104 (R u72 Z2071 72) 104),(R u104 (R u72 Z2071 72) 104)⟩,⟨(R Z2968 u60 60),Z7532,(R Z2968 u60 60),(R Z2968 u60 60)⟩,Z4310⟩,⟨⟨Z1192,Z5619,Z1192,Z1192⟩,⟨Z2269,Z6428,Z2269,Z2269⟩,(R u46 Z3175 46),(R Z4540 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4717 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1292 93),(R Z5668 u56 56),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u46 (R u45 Z2332 45) 46),(R Z6476 u88 88),(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,Z3292⟩,⟨⟨(R u12 Z471 12),Z5185,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1509 29),(R (R Z5833 u56 56) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2575,Z6682,Z2575,Z2575⟩,Z3613⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5358,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1789,(R Z6082 u70 70),Z1789,Z1789⟩,⟨Z2779,(R Z7017 u70 70),Z2779,Z2779⟩,Z4144⟩,⟨⟨(R u28 Z1003 28),Z5514,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z2170,Z6260,Z2170,Z2170⟩,⟨Z3011,(R Z7645 u88 88),Z3011,Z3011⟩,(R Z4354 u56 56)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5093,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1359 u92 92),Z5718,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u80 Z2468 80),Z6552,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3320⟩,⟨⟨(R Z511 u76 76),(R Z5231 u56 56),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1564 29),(R (R Z5960 u68 68) u71 71),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2613 113),(R Z6760 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3684⟩,⟨⟨Z908,(R Z5386 u56 56),Z908,Z908⟩,⟨Z1832,(R (R Z6122 u71 71) u88 88),Z1832,Z1832⟩,⟨Z2828,(R Z7187 u64 64),Z2828,Z2828⟩,Z4202⟩,⟨⟨(R u93 Z1076 93),(R Z5555 u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2214 u47 47),(R Z6356 u88 88),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u124 Z3035 124),Z7739,(R u124 Z3035 124),(R u124 Z3035 124)⟩,Z4404⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5123 u56 56),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u28 Z1415 28),(R Z5749 u56 56),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u113 Z2510 113),Z6588,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3385⟩,⟨⟨Z558,(R Z5281 u56 56),Z558,Z558⟩,⟨Z1606,(R Z6004 u68 68),Z1606,Z1606⟩,⟨Z2667,(R (R Z6817 u64 64) u68 68),Z2667,Z2667⟩,Z3797⟩,⟨⟨Z959,Z5425,Z959,Z959⟩,⟨(R u109 Z1906 109),(R (R Z6168 u64 64) u71 71),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u104 Z2880 104),Z7390,(R u104 Z2880 104),(R u104 Z2880 104)⟩,Z4278⟩,⟨⟨(R Z1146 u70 70),(R Z5594 u56 56),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2241,Z6396,Z2241,Z2241⟩,⟨(R u124 Z3095 124),Z7818,(R u124 Z3095 124),(R u124 Z3095 124)⟩,Z4486⟩⟩,⟨⟨⟨Z314,Z5156,Z314,Z314⟩,⟨(R u93 Z1489 93),(R Z5798 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2528 49),(R Z6650 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3501⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5329,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1736,(R Z6036 u70 70),Z1736,Z1736⟩,⟨Z2734,(R Z6852 u68 68),Z2734,Z2734⟩,Z3857⟩,⟨⟨Z986,Z5474,Z986,Z986⟩,⟨(R u104 (R u72 Z2076 72) 104),Z6214,(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,⟨(R u124 Z2975 124),Z7559,(R u124 Z2975 124),(R u124 Z2975 124)⟩,Z4316⟩,⟨⟨(R (R Z1198 u71 71) u88 88),(R Z5627 u103 103),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨Z2279,Z6436,Z2279,Z2279⟩,Z3206,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5068,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z1321 28),Z5674,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u46 (R u45 Z2336 45) 46),(R Z6484 u88 88),(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,(R u124 Z3296 124)⟩,⟨⟨Z491,Z5192,Z491,Z491⟩,⟨(R u93 Z1529 93),(R Z5848 u56 56),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2579 49),Z6692,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3619⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5368,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1812 u103 103),(R Z6090 u70 70),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2783,(R Z7061 u71 71),Z2783,Z2783⟩,Z4156⟩,⟨⟨(R u28 Z1007 28),Z5533,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z2178,Z6272,Z2178,Z2178⟩,⟨(R Z3020 u60 60),(R (R Z7659 u64 64) u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩,Z4372⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5104,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z1370 28),Z5723,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z6560,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,Z3333⟩,⟨⟨(R u12 Z518 12),Z5247,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1568 29),(R Z5968 u68 68),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2617 113),(R Z6775 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3722⟩,⟨⟨Z923,(R Z5399 u56 56),Z923,Z923⟩,⟨(R u104 Z1845 104),(R Z6134 u71 71),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2836 u103 103),Z7258,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4255⟩,⟨⟨Z1091,(R (R Z5562 u56 56) u103 103),Z1091,Z1091⟩,⟨Z2224,Z6368,Z2224,Z2224⟩,⟨Z3043,Z7752,Z3043,Z3043⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5133,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5777,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u113 Z2514 113),Z6596,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3462⟩,⟨⟨(R Z562 u76 76),Z5298,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6012 u68 68),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u124 Z2672 124),(R (R Z6823 u68 68) u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3813⟩,⟨⟨Z968,Z5436,Z968,Z968⟩,⟨(R u104 Z1951 104),Z6180,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u49 Z2895 49),(R Z7500 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4292⟩,⟨⟨Z1155,(R Z5604 u56 56),Z1155,Z1155⟩,⟨Z2247,(R Z6404 u88 88),Z2247,Z2247⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7831 u64 64),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩,(R Z4500 u56 56)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z5161 u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1493 93),(R Z5803 u56 56),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2532 49),Z6658,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3528⟩,⟨⟨Z671,Z5335,Z671,Z671⟩,⟨Z1753,(R Z6048 u70 70),Z1753,Z1753⟩,⟨Z2762,(R Z6864 u68 68),Z2762,Z2762⟩,Z3875⟩,⟨⟨(R u28 Z991 28),Z5480,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u109 Z2116 109),Z6222,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2983 124),(R Z7572 u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩,Z4326⟩,⟨⟨Z1203,(R Z5634 u56 56),Z1203,Z1203⟩,⟨(R u109 Z2318 109),Z6444,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3211,Z4588⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24746 ok24746)
