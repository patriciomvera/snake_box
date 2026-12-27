import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s35234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 7674728341350577111096) (lf 57349)) (node (lf 100617059360903) (lf 7084369465202851627036) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 9371909858729212428340) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 936857584546742342) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3375457) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 7822230222052832739358) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 139652204838996) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307497500845) (lf 127552476479496) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013723795) (lf 7379400274593406222360) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 116560447045686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 747682759824424974) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662547) (lf 130851414065166) (lf 16443662547) (lf 16443662547))) (node (node (lf 1261021641035644936) (lf 9371810764144247308312) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1400987) (lf 112161729380396) (lf 1400987) (lf 1400987)) (node (lf 761941) (lf 16846258284) (lf 761941) (lf 761941)) (node (lf 1148555360443678910) (lf 96768163708966) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4630618117) (lf 3375413) (lf 936856483223175236) (lf 4630618117)) (node (lf 1053937981860438154) (lf 9371846795140289593372) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 126458200121478) (lf 116560447045686) (lf 126458200121478) (lf 126458200121478)) (node (lf 15638257831) (lf 138002668978256) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093899) (lf 3260777) (lf 112710479093899) (lf 112710479093899)) (node (lf 62126769446957) (lf 9371810767442782191646) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854107422429315212) (lf 747682759421771784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735727) (lf 8560117987306438590472) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86321931657349) (lf 94568200896536) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015777091751) (lf 131954818023496) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 1130537656418992142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1103514964915290292) (lf 127553281785876) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 253979) (lf 9371909843336049639448) (lf 253979) (lf 253979)) (node (lf 12953559213) (lf 98967723868206) (lf 12953559213) (lf 12953559213)) (node (lf 8523603999) (lf 1130504672680280102) (lf 8523603999) (lf 8523603999)) (node (lf 3219847) (lf 127555697705016) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 3473729) (lf 1071984263253835880) (lf 1543577607)) (node (lf 97318390292621) (lf 98966650126366) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399367) (lf 131954281152576) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404873) (lf 76974940848136) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3154370575) (lf 3195253) (lf 3154370575) (lf 3154370575)) (node (lf 11289920813158069854226) (lf 95669054717996) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 132506252353737) (lf 1130538755527983112) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084202577) (lf 9076734907762302648328) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 47830433718291) (lf 94568200896536) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339772813337) (lf 131956428636256) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843401) (lf 16845553686) (lf 1843401) (lf 1843401)) (node (lf 17114783927) (lf 101165136543766) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302559) (lf 98966515908636) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 7822338317239982850094) (lf 12953575607) (lf 12953575607)) (node (lf 15101305041) (lf 882802294390292528) (lf 15101305041) (lf 15101305041)) (node (lf 3457297) (lf 134153707094086) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349391) (lf 7895981169550786134046) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560226109437932765320) (lf 139651399532616) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742797) (lf 666607520231620616) (lf 7315742797) (lf 7315742797))) (node (node (lf 3288440841) (lf 3473789) (lf 3288440841) (lf 3288440841)) (node (lf 64324987297813) (lf 117659421818926) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158293) (lf 936833944040112140) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192074449) (lf 9396289548) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118209782145171) (lf 7527082313574408159256) (lf 118209782145171) (lf 118209782145171)) (node (lf 516147) (lf 9371756731943835041836) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 11007123492) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 7674737329858134196246) (lf 2089211) (lf 2089211))) (node (node (lf 1315106070263537668) (lf 94568469331996) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 11806492703664705568816) (lf 7896071253637961613364) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7047258149) (lf 1130531062167699512) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 16375611508) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 8560181064089500958776) (lf 1204357)) (node (lf 126456052433063) (lf 7896026204447548293148) (lf 126456052433063) (lf 126456052433063)) (node (lf 954875284611965060) (lf 105565330604086) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7986815079) (lf 1130533262130511942) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 7084369466302363254814) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323589) (lf 139654083887216) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994218401956012) (lf 135249057988616) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 29138736029715) (lf 86871619387416) (lf 29138736029715) (lf 29138736029715)) (node (lf 1499191) (lf 112163071557696) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 1130504671069667342) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 936826796409225230) (lf 2007157) (lf 2007157))) (node (node (lf 84122774184073) (lf 112160387203096) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548349) (lf 9371864818334892130348) (lf 1548349) (lf 1548349)) (node (lf 761885) (lf 16509747227) (lf 761885) (lf 761885)) (node (lf 8658083953) (lf 135251071254566) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 9076734941847163109446) (lf 9463472261)) (node (lf 59926403964965) (lf 8855355975473992138780) (lf 59926403964965) (lf 59926403964965)) (node (lf 40136939708425) (lf 7896161326730020814902) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 1130538761970434152) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835717) (lf 3195245) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751783085) (lf 7896125284738862252062) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436448841) (lf 1130504670667014152) (lf 5436448841) (lf 5436448841)) (node (lf 1080995317913796782) (lf 8560172030501967134728) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136316053) (lf 105563317338136) (lf 117110136316053) (lf 117110136316053)) (node (lf 100617327796375) (lf 117661435084876) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430150809) (lf 738675560972320788) (lf 14430150809) (lf 14430150809)) (node (lf 65428660084791) (lf 7674674278363839266836) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1269907) (lf 6420178592157042720796) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 100067235512366) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 1130512369261789222) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 12349079608) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 2617368583) (lf 2617368583)) (node (lf 97318390243469) (lf 112160789856286) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512009) (lf 9371900858127027437632) (lf 13490512009) (lf 13490512009)) (node (lf 16175145161) (lf 78074452492296) (lf 16175145161) (lf 16175145161))) (node (node (lf 783713206178758790) (lf 3211639) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282388627) (lf 109962706092076) (lf 12282388627) (lf 12282388627)) (node (lf 131956429430984) (lf 1130484879725854732) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129722695761) (lf 1062924287440945160) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 30238650327059) (lf 9371720692151699734552) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288719541) (lf 6715398563727063498796) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008923978503880856) (lf 1130504671606538262) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 140204310323383) (lf 127553416003606) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10551960982613777399822) (lf 112160655638556) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 117659421818926) (lf 12819292335) (lf 12819292335)) (node (lf 1594336947366314084) (lf 936845489918836784) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3227925) (lf 129756331606096) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3277139) (lf 1122313) (lf 1122313)) (node (lf 61026049810471) (lf 6715398556030482104350) (lf 61026049810471) (lf 61026049810471)) (node (lf 128656552321162) (lf 116561923440716) (lf 128656552321162) (lf 128656552321162)) (node (lf 7584194637) (lf 7305586267904576503816) (lf 7584194637) (lf 7584194637))) (node (node (lf 1225005487863463944) (lf 3383707) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 101716973740181) (lf 100067638165556) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262509879316) (lf 1062934733606715404) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507057856689) (lf 8707908114877520871436) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118209782145159) (lf 7084369463003828371480) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564861) (lf 7822239236948668891180) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 16845766704) (lf 1728715) (lf 1728715)) (node (lf 1711438234930479196) (lf 8707908120375079010326) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 125906229436549) (lf 6715398554930970476572) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115624304824) (lf 7822320306140008218676) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564549) (lf 891820488761327684) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 8707800042780114944038) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 80273610948740) (lf 3457325) (lf 7674737355146901635140) (lf 80273610948740)) (node (lf 1400875) (lf 105563585773596) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 9371810780636921724982) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1130538759688732742) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957888523) (lf 3195235) (lf 24740957888523) (lf 24740957888523)) (node (lf 1450033) (lf 8855256897381701435422) (lf 1450033) (lf 1450033)) (node (lf 130306960629957) (lf 698134917183275016) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574767) (lf 6789194527430081380360) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801155093) (lf 6715326495137909162008) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508519) (lf 123158187999296) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134423) (lf 1130512367651176462) (lf 14430134423) (lf 14430134423)) (node (lf 7852564533) (lf 7674521155976508391444) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893321) (lf 9371864807339775852568) (lf 10268893321) (lf 10268893321)) (node (lf 532541) (lf 139649520484396) (lf 532541) (lf 532541)) (node (lf 14832804045) (lf 2056320) (lf 14832804045) (lf 14832804045)) (node (lf 70927023743041) (lf 114361021104176) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 8707908152260916215888) (lf 10000375941)) (node (lf 59926672416781) (lf 131951865233436) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874309) (lf 112163071557696) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 138004548026476) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 3244399) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105564995961004) (lf 117658348077086) (lf 105564995961004) (lf 105564995961004)) (node (lf 62128917192777) (lf 1130512367248523272) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 882780302345797640) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283269) (lf 116558433779736) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 1736788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761481) (lf 1130511268542185492) (lf 1761481) (lf 1761481)) (node (lf 13798732086116386390102) (lf 7674737328758622568468) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10478164998020038606860) (lf 7379409283991684235292) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592287) (lf 7527136368864564609070) (lf 4362592287) (lf 4362592287)) (node (lf 70925010313297) (lf 1130531060959739942) (lf 70925010313297) (lf 70925010313297)) (node (lf 3514795) (lf 129755526299716) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 4765048839) (lf 4765048839)) (node (lf 130303739076749) (lf 139648580960286) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 9371954901322555981888) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 7231790284410349322248) (lf 7315742763) (lf 7315742763))) (node (node (lf 95668115988614) (lf 3342711) (lf 95668115988614) (lf 95668115988614)) (node (lf 1482805) (lf 139649520484396) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 738675560435449868) (lf 14430150867) (lf 14430150867)) (node (lf 70926084153425) (lf 81373255860236) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 87421443301523) (lf 7527055291976643887128) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526455) (lf 8855220876281263800364) (lf 12953526455) (lf 12953526455)) (node (lf 778315) (lf 936833944711200790) (lf 778315) (lf 778315)) (node (lf 2023657) (lf 135249997512726) (lf 2023657) (lf 2023657))) (node (node (lf 855771350710796430) (lf 131951865233436) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325167) (lf 7084369478396991160372) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 1130533260654116912) (lf 1925351) (lf 1925351)) (node (lf 3277079) (lf 130857453863016) (lf 3277079) (lf 3277079)))) (node (node (node (lf 83572078723204) (lf 3490133) (lf 83572078723204) (lf 83572078723204)) (node (lf 91277957943850287122169870) (lf 7895990176750040891422) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388872717) (lf 7896161338824648720460) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 675614719486377992) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 1474612) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916693) (lf 1130537656284774412) (lf 14295916693) (lf 14295916693)) (node (lf 1085498367919587504) (lf 90169483231246) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7896026202252887867526) (lf 7896026202248525037592) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056381) (lf 7527136367765052981292) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 16845930564) (lf 1663131) (lf 1663131)) (node (lf 1711431637323710524) (lf 107763145932836) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 125356406513796) (lf 8855220867485170778140) (lf 125356406513796) (lf 125356406513796)) (node (lf 1613893) (lf 7896125296833490157620) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1130531062973005892) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 8560118009296671146032) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 2483101701) (lf 3506479) (lf 891820486949388356) (lf 2483101701)) (node (lf 11611234443) (lf 9371810766343270563868) (lf 11611234443) (lf 11611234443)) (node (lf 126458200129735) (lf 7822338321638029361206) (lf 126458200129735) (lf 126458200129735)) (node (lf 6912794663) (lf 1071971070926241872) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167620109) (lf 3342691) (lf 5167620109) (lf 5167620109)) (node (lf 4362477615) (lf 105563719991326) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132676) (lf 1130484879457419272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735787) (lf 792708309798223880) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516071190675) (lf 7822131139562495524888) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 1638472) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650839) (lf 1130531059349127182) (lf 16577650839) (lf 16577650839)) (node (lf 16443662517) (lf 101165002326036) (lf 16443662517) (lf 16443662517))) (node (node (lf 12416393365) (lf 139648178307096) (lf 12416393365) (lf 12416393365)) (node (lf 4094009373) (lf 9371909854331165917228) (lf 4094009373) (lf 4094009373)) (node (lf 8523620447) (lf 891802896575283236) (lf 8523620447) (lf 8523620447)) (node (lf 8657838145) (lf 11812208688) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221666949) (lf 3522875) (lf 1071971069114302544) (lf 13221666949)) (node (lf 90673421238059478307651620) (lf 8855401011470265925660) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12101532526851584983048) (lf 9371864829330008408128) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1621353597059760200) (lf 1130538762775740532) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 131954281685164) (lf 9371900839435329765406) (lf 131954281685164) (lf 131954281685164)) (node (lf 12396716473473078755400) (lf 1130533257969762312) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946225) (lf 9076689871766028861448) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822230218758660702340) (lf 6641602569237720039448) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651826838) (lf 2080894) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101239449) (lf 1130533258775068692) (lf 15101239449) (lf 15101239449)) (node (lf 16577880279) (lf 8707908119275567382548) (lf 16577880279) (lf 16577880279))) (node (node (lf 990878240020267148) (lf 8855148809891132719132) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341879) (lf 9371810776238875213870) (lf 8523341879) (lf 8523341879)) (node (lf 12987084341976450695248) (lf 1130537658029604902) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3293449) (lf 114362497499206) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 13355786375) (lf 13355786375)) (node (lf 8707709976289488486540) (lf 7084324430306089467934) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638077641) (lf 9371864833728054919240) (lf 15638077641) (lf 15638077641)) (node (lf 16040943787) (lf 8707529810309797806088) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435940877) (lf 3375485) (lf 5435940877) (lf 5435940877)) (node (lf 33538930286629) (lf 109962840309806) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 882790748511567884) (lf 14430134419) (lf 14430134419)) (node (lf 111225898279995991730552880) (lf 108861046964236) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 100615582834823) (lf 9371729699350954491928) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416622745) (lf 7527082324569524437036) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 1130534358420930582) (lf 1810643) (lf 1810643)) (node (lf 16443580601) (lf 828744803398647830) (lf 16443580601) (lf 16443580601))) (node (node (lf 8191210140077751713934) (lf 6715389547731715719196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 70922862534705) (lf 7379562419573154644020) (lf 70922862534705) (lf 70922862534705)) (node (lf 1876069) (lf 138000521494576) (lf 1876069) (lf 1876069)) (node (lf 3473689) (lf 15838740588) (lf 3473689) (lf 3473689)))) (node (node (node (lf 109961364447366) (lf 3490135) (lf 109961364447366) (lf 109961364447366)) (node (lf 131403519221927) (lf 7084360459103108497438) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 9371909871923351961676) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 101164197019656) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 82814444134824463330082835) (lf 6420169582758764707864) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103915996881045) (lf 105565330604086) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443416773) (lf 698140415144149006) (lf 16443416773) (lf 16443416773)) (node (lf 1085497268139327664) (lf 108861181181966) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 13745439023113) (lf 105563317338136) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056383) (lf 8855301941074556616748) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 16846028880) (lf 6510321741) (lf 6510321741)) (node (lf 14093889002893308837950) (lf 129753378816036) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1324114369164197927) (lf 7527082315773431414812) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 11953940565911115726917) (lf 131953475846196) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 15906676933) (lf 1130537660042870852) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 7674737344151785357360) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3260711) (lf 8560172056890246201400) (lf 1161938600137375748)) (node (lf 127005875364007) (lf 7527091322972686172188) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377247941) (lf 9372026952319524274228) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 1130517868967493702) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624254603) (lf 3408225) (lf 13624254603) (lf 13624254603)) (node (lf 131404458745999) (lf 7896017198347805163550) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886871749) (lf 131955757547606) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218402152652) (lf 129751499767816) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14161207443) (lf 85772107743256) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 117659958689846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1130494775464869902) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 135249460641806) (lf 16577880275) (lf 16577880275))) (node (node (lf 1261038683667218452) (lf 109961363914776) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 2056363) (lf 7822338316140471222316) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 15973179502) (lf 6241820701) (lf 6241820701)) (node (lf 1148555360443547838) (lf 108862791794726) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2483200005) (lf 3391797) (lf 1044942874280263748) (lf 2483200005)) (node (lf 1417261) (lf 112160655638556) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 117659958689846) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 1130533264412213352) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835723) (lf 3309929) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703085) (lf 109961766567966) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898083468) (lf 1130494775062216712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773485231) (lf 828737106817253384) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516339658901) (lf 95667712540696) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107859607) (lf 139651399532616) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101255893) (lf 1130538755930636302) (lf 15101255893) (lf 15101255893)) (node (lf 2023543) (lf 129752305074196) (lf 2023543) (lf 2023543))) (node (node (lf 221203) (lf 9372026936926361485336) (lf 221203) (lf 221203)) (node (lf 12953559197) (lf 8855247898978539700270) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 882796796832153638) (lf 15101321431) (lf 15101321431)) (node (lf 3260675) (lf 129754720993336) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 1071986462277091436) (lf 2617319431)) (node (lf 95119232770189) (lf 100066161770526) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035271) (lf 139650862661696) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 7674476113383164837896) (lf 15638257865) (lf 15638257865))) (node (node (lf 25840603750407) (lf 3277173) (lf 25840603750407) (lf 25840603750407)) (node (lf 12282405043) (lf 98967589650476) (lf 12282405043) (lf 12282405043)) (node (lf 123159329734856) (lf 137997837139976) (lf 123159329734856) (lf 123159329734856)) (node (lf 70926084202545) (lf 936823497874341896) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 30238650343447) (lf 7822194189957278826520) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558553) (lf 139653010145376) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101141145) (lf 738675561106538518) (lf 15101141145) (lf 15101141145)) (node (lf 16577781943) (lf 107762206408726) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551816850382935736334) (lf 100066027552796) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575599) (lf 7896125293534955274286) (lf 12953575599) (lf 12953575599)) (node (lf 123709958095056) (lf 1130511270421233712) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490065) (lf 135253218738246) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355901063) (lf 3293515) (lf 13355901063) (lf 13355901063)) (node (lf 26941189316623) (lf 8855211861385427648542) (lf 26941189316623) (lf 26941189316623)) (node (lf 1486246156249423882) (lf 9371900862525073948744) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 7315742765) (lf 82472499068936) (lf 7315742765) (lf 7315742765))) (node (node (lf 5435924489) (lf 3506557) (lf 5435924489) (lf 5435924489)) (node (lf 93089501971846011145191444) (lf 123156980039726) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 1130517865075179532) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074417) (lf 747674512547692556) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 100615985488007) (lf 98966247473176) (lf 100615985488007) (lf 100615985488007)) (node (lf 516139) (lf 7084369473998944649260) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 11141341222) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 8560181045397803286550) (lf 2056435) (lf 2056435))) (node (node (lf 10773348927599370608644) (lf 7822194192156302082076) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 11806492703664571351088) (lf 8855301945472603127860) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7852630117) (lf 1130533261190987832) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 16509829238) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 8560226100085774745656) (lf 1138823)) (node (lf 126455515504774) (lf 9371765730346996776988) (lf 126455515504774) (lf 126455515504774)) (node (lf 1026932878649892996) (lf 7822284278442500816950) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047274567) (lf 1071965573368102982) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 7527091324072197799966) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724033677) (lf 9372026969911710318676) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 9127854088) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46731190509587) (lf 6346391613663047041048) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772796951) (lf 1572928) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104422856248672278) (lf 882790748645785614) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852679253) (lf 8707908115977032499214) (lf 7852679253) (lf 7852679253))) (node (node (lf 101715094462613) (lf 7822338305145354944536) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575925) (lf 116559775957036) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 16510050422) (lf 15101305045) (lf 15101305045)) (node (lf 8658083937) (lf 11141120038) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 10000343173) (lf 3506487) (lf 936857582734803014) (lf 10000343173)) (node (lf 59926403964941) (lf 9371864809538799108124) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874311) (lf 9372026953419035902006) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 138004279591016) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552966797) (lf 3244397) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030849709) (lf 8855355976573503766558) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192781) (lf 882790748243132424) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788374702) (lf 8707745983091911983112) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 99516339626117) (lf 109961363914776) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418967) (lf 123158993305676) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101255881) (lf 1130494775867523092) (lf 15101255881) (lf 15101255881)) (node (lf 69826975162455) (lf 828743703887020052) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1269899) (lf 6641539521041959993372) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 7822239238048180518958) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 936839992360697894) (lf 14967038111) (lf 14967038111)) (node (lf 3416479) (lf 108864805060676) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577765) (lf 1294366) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 8855401031261475225664) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 639585922467348488) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 86871016292486) (lf 3228023) (lf 86871016292486) (lf 86871016292486)) (node (lf 16308953267) (lf 1409068) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 1130485979237498892) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695729) (lf 78074720927756) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47830836371475) (lf 6641611576436974796824) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107974297) (lf 7527055302971760164908) (lf 101717107974297) (lf 101717107974297)) (node (lf 778333) (lf 882790749182656534) (lf 778333) (lf 778333)) (node (lf 140204310192311) (lf 129752439291926) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572064459407374) (lf 1277980) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 131953073193006) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 1130517867491098672) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 135253889826896) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1677795335) (lf 3391829) (lf 1677795335) (lf 1677795335)) (node (lf 34637770711055) (lf 7527055295275178770462) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 117661435084876) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 7674521149379438624776) (lf 7584194605) (lf 7584194605))) (node (node (lf 1225023082331226124) (lf 3408255) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 134702591025331) (lf 105565196386356) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544308434414017740820) (lf 1130533258238197772) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507057660081) (lf 81373390077966) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6715326495144419672198) (lf 7527091320773662916632) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548467) (lf 7896026213243641315372) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 12349300792) (lf 2056403) (lf 2056403)) (node (lf 1711438234930479164) (lf 91270471270436) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 98967590576260) (lf 7527055294175667142684) (lf 98967590576260) (lf 98967590576260)) (node (lf 106115624304816) (lf 8855337974269622157364) (lf 106115624304816) (lf 106115624304816)) (node (lf 7852564517) (lf 1130512371275055172) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 936839990548758566) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1089541) (lf 3506477) (lf 8560181070686570725444) (lf 1089541)) (node (lf 3154485291) (lf 7822284264148849655836) (lf 3154485291) (lf 3154485291)) (node (lf 47833655336967) (lf 7527172402059630149686) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449927719) (lf 138001997889606) (lf 7449927719) (lf 7449927719))) (node (node (lf 1946263557) (lf 3228003) (lf 1946263557) (lf 1946263557)) (node (lf 35737416622125) (lf 9371765731446508404766) (lf 35737416622125) (lf 35737416622125)) (node (lf 121509793800333) (lf 1130480481410842632) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438324271) (lf 7231916385199915925512) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46732801187861) (lf 7084261376612771282968) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508503) (lf 131954281152576) (lf 65424767508503) (lf 65424767508503)) (node (lf 14967038151) (lf 936833944174329870) (lf 14967038151) (lf 14967038151)) (node (lf 7852433461) (lf 675621316556144660) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393367) (lf 116558433779736) (lf 12416393367) (lf 12416393367)) (node (lf 4094074925) (lf 7896161321232462676012) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 792723704772952100) (lf 14832803997) (lf 14832803997)) (node (lf 70927023611969) (lf 129754184122416) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 9076843033735778336848) (lf 11074117765)) (node (lf 59927477723173) (lf 139648446742556) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120437257) (lf 7822338327135587500096) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 1130537662861443182) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918828892453707914) (lf 3285391) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131953275027628) (lf 131951999451166) (lf 131953275027628) (lf 131953275027628)) (node (lf 6510223433) (lf 936833943771676680) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946281) (lf 7674737322161552801800) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6641530511650192507012) (lf 131951596797976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925158) (lf 1753174) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761433) (lf 936833944576983060) (lf 1761433) (lf 1761433)) (node (lf 13798732086116386390070) (lf 8560181044298291658772) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 85837127663780156267462668) (lf 7526983236581629083676) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523358271) (lf 105564793733166) (lf 8523358271) (lf 8523358271)) (node (lf 12987084341976450695248) (lf 1130533259983028262) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3547567) (lf 130855037943876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 9597689991) (lf 9597689991)) (node (lf 6936768500368374268044) (lf 6420241643651337650206) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012101) (lf 9372026958916594040896) (lf 15638012101) (lf 15638012101)) (node (lf 7449960523) (lf 7305577260705321746440) (lf 7449960523) (lf 7449960523))) (node (node (lf 783713206178758790) (lf 3449251) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638579237) (lf 98967723868206) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309199059) (lf 1130494775330652172) (lf 16309199059) (lf 16309199059)) (node (lf 70926084153393) (lf 82472767504396) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 87421443301511) (lf 95667712540696) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639129) (lf 9371729710346070769708) (lf 12416639129) (lf 12416639129)) (node (lf 679963) (lf 1130517865746268182) (lf 679963) (lf 679963)) (node (lf 16577798329) (lf 10067378198) (lf 16577798329) (lf 16577798329))) (node (node (lf 999886538786652302) (lf 139648446742556) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325151) (lf 7527091336166825705524) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 1071953478740197424) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 135255500439656) (lf 3375385) (lf 3375385)))) (node (node (node (lf 900803497552822404) (lf 3539285) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318524510375) (lf 8855220868584682405918) (lf 97318524510375) (lf 97318524510375)) (node (lf 59929625501773) (lf 8855392030659290234956) (lf 59929625501773) (lf 59929625501773)) (node (lf 110016382146554406048989228) (lf 90169080578056) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1543675923) (lf 5829873772398985314328) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 116560312827956) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 1130538755796418572) (lf 117112149942421) (lf 117112149942421)) (node (lf 8892402629997261095088) (lf 91268994875406) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7896026205551489900678) (lf 8855256894083166552088) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564851) (lf 105564659515436) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 13288824902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 108862657576996) (lf 2089087) (lf 2089087))) (node (node (lf 1026919682631049348) (lf 9371729701549977747484) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 46734412161093) (lf 8855355988668131672116) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 1130533261996294212) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 7305793455477668479024) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 4630585349) (lf 3244337) (lf 8560226106682844512324) (lf 4630585349)) (node (lf 15772000427) (lf 7527172387765978988572) (lf 15772000427) (lf 15772000427)) (node (lf 117661167575174) (lf 7896125297933001785398) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040927463) (lf 1130534362313244752) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167751181) (lf 3178857) (lf 5167751181) (lf 5167751181)) (node (lf 62126769446959) (lf 7822284265248361283614) (lf 62126769446959) (lf 62126769446959)) (node (lf 8117504253868195217548) (lf 1130485978969063432) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090799) (lf 7231952413996934955016) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626131) (lf 7895918115857467949080) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 116561655005256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 1130533258372415502) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443547861) (lf 107762072190996) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416393353) (lf 8855392002071987912728) (lf 12416393353) (lf 12416393353)) (node (lf 499757) (lf 9372026947921477763116) (lf 499757) (lf 499757)) (node (lf 6510338079) (lf 1062939682415673380) (lf 6510338079) (lf 6510338079)) (node (lf 70926084087873) (lf 107764488110136) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 1098992666878574672) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 9372026939125384740892) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455614661) (lf 116561118134336) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621357445551800392) (lf 138005084897396) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 2080497675) (lf 3482023) (lf 2080497675) (lf 2080497675)) (node (lf 1466419) (lf 8855401012569777553438) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 1071941932593037320) (lf 123709085556937) (lf 123709085556937)) (node (lf 70926084202601) (lf 891787501600555016) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7822230220957885309060) (lf 6715389545532692463640) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653868811560468630) (lf 131955623329876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745097) (lf 1130537656821645332) (lf 1745097) (lf 1745097)) (node (lf 16577880247) (lf 90170020102166) (lf 16577880247) (lf 16577880247))) (node (node (lf 990895282651873428) (lf 9371657643955939688476) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228243487) (lf 109962840309806) (lf 4228243487) (lf 4228243487)) (node (lf 1585337444088922192) (lf 1130538757541249062) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3326217) (lf 127556637229126) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 10134610055) (lf 10134610055)) (node (lf 8707709974640019669132) (lf 7527046288075924013086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399305) (lf 116561655005256) (lf 14027399305) (lf 14027399305)) (node (lf 9224444023324234301610) (lf 8781316786604770230280) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3288457225) (lf 3391869) (lf 3288457225) (lf 3288457225)) (node (lf 31339638464533) (lf 112161863598126) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 1130511268005314572) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107241) (lf 114358605185036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782161559) (lf 6715425574329711493144) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526425) (lf 98967589650476) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 1107970730551590934) (lf 1810635) (lf 1810635)) (node (lf 2007225) (lf 7305793441184017317910) (lf 2007225) (lf 2007225))) (node (node (lf 1351717) (lf 7084324429206577840156) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241712) (lf 7527136372163099492404) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315726437) (lf 1130511270958104632) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 135255903092846) (lf 3375389) (lf 3375389)))) (node (node (node (lf 109961364447364) (lf 3359067) (lf 109961364447364) (lf 109961364447364)) (node (lf 131403519221903) (lf 7379508364282998194206) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947084) (lf 117661971955796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823949) (lf 107761266884616) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10134659219) (lf 6641530511643681980440) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 109963377180726) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295802005) (lf 1130485979371716622) (lf 14295802005) (lf 14295802005)) (node (lf 7986913395) (lf 114358739402766) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759301653) (lf 7822284261949826400280) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466539) (lf 9371810775139363586092) (lf 1466539) (lf 1466539)) (node (lf 794717) (lf 15570526312) (lf 794717) (lf 794717)) (node (lf 14093889002892771967038) (lf 134151425392676) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 1324114368627269638) (lf 98966515908636) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 11953940561512800755716) (lf 139650057355316) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906676901) (lf 1107993270875504708) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 891809491833110576) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 1106053) (lf 3309863) (lf 9076680890955053170744) (lf 1106053)) (node (lf 127005338427527) (lf 100066027552796) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111747289221) (lf 7379562420672666271798) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1044943975603830854) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3440993) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 8855247890182446678046) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 112713566560397) (lf 139652339056726) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218402152620) (lf 130851011411976) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7748434236364146507923) (lf 8855139800492854706200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 139650191573046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426781003847) (lf 792718756098211854) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880243) (lf 9530507278) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261038683667218440) (lf 7822320290746845429784) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 2056347) (lf 7896125292435443646508) (lf 2056347) (lf 2056347)) (node (lf 761933) (lf 16846274670) (lf 761933) (lf 761933)) (node (lf 1148555359906676926) (lf 114360350015526) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630683653) (lf 3506485) (lf 8560226107782356140102) (lf 4630683653)) (node (lf 59926672416811) (lf 7822338307344378200092) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535120453701) (lf 131953610063926) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 1130534363923857512) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 3342697) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583834161) (lf 9371846796239801221150) (lf 7583834161) (lf 7583834161)) (node (lf 1712209) (lf 792718755695558664) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 7305793433487435923464) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525703317) (lf 98966247473176) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669479) (lf 1671244) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430150857) (lf 137998239793166) (lf 14430150857) (lf 14430150857)) (node (lf 69826975260759) (lf 135249863294996) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1286299) (lf 86871887822876) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 9371756733043346669614) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 1130511269750145062) (lf 17114603743) (lf 17114603743)) (node (lf 3293443) (lf 130854232637496) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125925) (lf 105563719991326) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 7896161332227578953792) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145189) (lf 630578723212591112) (lf 16175145189) (lf 16175145189))) (node (node (lf 96217938911371) (lf 3342709) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148170899) (lf 100067101294636) (lf 12148170899) (lf 12148170899)) (node (lf 131955422757064) (lf 698136016963354636) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856716849) (lf 9076842994153359736840) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47830836387863) (lf 7895981166252251250712) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953542169) (lf 139654083887216) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843353) (lf 1130494776001740822) (lf 1843353) (lf 1843353)) (node (lf 16577650871) (lf 108861718052886) (lf 16577650871) (lf 16577650871))) (node (node (lf 10551960965571011592206) (lf 105563585773596) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 9371864819434403758126) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 891809493645049904) (lf 843877) (lf 843877)) (node (lf 3522833) (lf 13288603718) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3457357) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060967) (lf 9371720695450234617886) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772262603) (lf 8855401035659521736776) (lf 15772262603) (lf 15772262603)) (node (lf 59930564993069) (lf 6789077433839769534472) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 5436219405) (lf 3539325) (lf 5436219405) (lf 5436219405)) (node (lf 93091568025198314593337364) (lf 131953073193006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879364) (lf 1044920335097200652) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507191877809) (lf 792710508821479436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118208171532423) (lf 7896017195049270280216) (lf 118208171532423) (lf 118208171532423)) (node (lf 417835) (lf 7527091331768779194412) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 16845684774) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 8560226081394077073430) (lf 2056427) (lf 2056427))) (node (node (lf 99517413499013) (lf 7895981168451274506268) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118384) (lf 9371810779537410097204) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693637) (lf 1130534360702631992) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 828752499980042276) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3375405) (lf 936849886153408568) (lf 1204359)) (node (lf 126456052375686) (lf 7379562406379015110684) (lf 126456052375686) (lf 126456052375686)) (node (lf 1026937276696404100) (lf 7896071254737473241142) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7047274535) (lf 1130534361642156102) (lf 7047274535) (lf 7047274535))) (node (node (lf 1946263563) (lf 3539297) (lf 1946263563) (lf 1946263563)) (node (lf 8781505959783715618958) (lf 100066161770526) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301325) (lf 9372026971011221946454) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080994217999302828) (lf 738665114269679624) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 29139004497941) (lf 6420178589958019465240) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508531) (lf 116561118134336) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430134471) (lf 1130511268139532302) (lf 14430134471) (lf 14430134471)) (node (lf 7852679221) (lf 82473304375316) (lf 7852679221) (lf 7852679221))) (node (node (lf 10268893333) (lf 7896125281440327368728) (lf 10268893333) (lf 10268893333)) (node (lf 4362575917) (lf 117659287601196) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 16846340214) (lf 15101305037) (lf 15101305037)) (node (lf 8658083905) (lf 107763951239216) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 11074084997) (lf 3178809) (lf 9076843028238220197958) (lf 11074084997)) (node (lf 26941055082509) (lf 116558702215196) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453641) (lf 109964048269376) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 1130534364192292972) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907278172292) (lf 3309933) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132504104607919) (lf 9371864810638310735902) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510223437) (lf 1130511267736879112) (lf 6510223437) (lf 6510223437)) (node (lf 1144046262788341934) (lf 9002893888271801679880) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117108525670533) (lf 112160387203096) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 131955086458956) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843415) (lf 1130500273425743892) (lf 1843415) (lf 1843415)) (node (lf 69826975162423) (lf 7305793440084505690132) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10478020865789331144716) (lf 6715326497336932417564) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592311) (lf 7896026214343152943150) (lf 4362592311) (lf 4362592311)) (node (lf 17114587295) (lf 1130517866820010022) (lf 17114587295) (lf 17114587295)) (node (lf 3449251) (lf 114362363281476) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 2617434119) (lf 2617434119)) (node (lf 103915728511117) (lf 116558836432926) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 9371909865326282195008) (lf 14027399365) (lf 14027399365)) (node (lf 7449976939) (lf 5534689829625983565832) (lf 7449976939) (lf 7449976939))) (node (node (lf 95667109314694) (lf 3252619) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308920467) (lf 116559775957036) (lf 16308920467) (lf 16308920467)) (node (lf 5839151123) (lf 10403020812) (lf 5839151123) (lf 5839151123)) (node (lf 70926084186161) (lf 7674485122781442850828) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 47832447049751) (lf 6715398552731947221016) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 95669054717996) (lf 12416639157) (lf 12416639157)) (node (lf 761939) (lf 1130511268676403222) (lf 761939) (lf 761939)) (node (lf 9372058511608756486326) (lf 130851950936086) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 105014031999119) (lf 116558702215196) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325175) (lf 139649654702126) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 1044931880975925296) (lf 1925349) (lf 1925349)) (node (lf 3162391) (lf 13959692368) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4899151881) (lf 3424597) (lf 4899151881) (lf 4899151881)) (node (lf 61026049777679) (lf 95668115193886) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710733) (lf 131955086458956) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693645) (lf 8559964864919107715080) (lf 7315693645) (lf 7315693645))) (node (node (lf 1225023082331226120) (lf 3441023) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 99517816152213) (lf 109963242962996) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262509764628) (lf 1130534357749841932) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132506789224625) (lf 82472901722126) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7895918115861830975622) (lf 100065759117336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548459) (lf 8855256905078282829868) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 16845832248) (lf 1728667) (lf 1728667)) (node (lf 1711438234930348092) (lf 96768029491236) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 125356406571173) (lf 95667980976156) (lf 125356406571173) (lf 125356406571173)) (node (lf 106115624272048) (lf 9371846808334429126708) (lf 106115624272048) (lf 106115624272048)) (node (lf 6778560549) (lf 936856485035114564) (lf 6778560549) (lf 6778560549)) (node (lf 3473695) (lf 8707908129171172032550) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 872488965) (lf 3359023) (lf 9002902928456405270596) (lf 872488965)) (node (lf 10994736874783114616842) (lf 7896071240443822080028) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1468229558448218118) (lf 109963377180726) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7986798663) (lf 1130531063778312272) (lf 7986798663) (lf 7986798663))) (node (node (lf 3020005381) (lf 3260771) (lf 3020005381) (lf 3020005381)) (node (lf 3288719405) (lf 7379562407478526738462) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 698136016694919176) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438291503) (lf 7305703361494888349704) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980840614172431630340) (lf 7526983234382605828120) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 30239992635415) (lf 139650862661696) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650887) (lf 1130517865209397262) (lf 16577650887) (lf 16577650887)) (node (lf 13724904574675183108148) (lf 90169885884436) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101715094446217) (lf 117657945423896) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074909) (lf 8855392013067104190508) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 828752501791981604) (lf 14832738461) (lf 14832738461)) (node (lf 8657969249) (lf 130853695766576) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221601413) (lf 3473723) (lf 1044949471350030416) (lf 13221601413)) (node (lf 59926403915789) (lf 8855392004271011168284) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 7896125303430559924288) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621357445551800420) (lf 1130538762373087342) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 7527046286980775231620) (lf 3309935) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1080969475564880044) (lf 139648580960286) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7583965257) (lf 1130517864806744072) (lf 7583965257) (lf 7583965257)) (node (lf 70926084202605) (lf 8560181037701221892104) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7822122132367603810436) (lf 139648178307096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925142) (lf 1835104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101239497) (lf 1130517865612050452) (lf 15101239497) (lf 15101239497)) (node (lf 13798700558169410289718) (lf 8560226080294565445652) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 103914386137229) (lf 86871887822876) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309039) (lf 7822284274044454305838) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 1071947981182058534) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178761) (lf 135253084520516) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488486564) (lf 6641602572536254922782) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490495625) (lf 112163608428616) (lf 13490495625) (lf 13490495625)) (node (lf 16040960235) (lf 7674512142180183867400) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739465) (lf 3187075) (lf 1006739465) (lf 1006739465)) (node (lf 31339638579221) (lf 100067235512366) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295916691) (lf 1130500272888872972) (lf 14295916691) (lf 14295916691)) (node (lf 62129454063665) (lf 90169349013516) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100615985504407) (lf 7822203197156533583896) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288703129) (lf 6715425585324827770924) (lf 106115288703129) (lf 106115288703129)) (node (lf 12765570287955020955674) (lf 1130531059885998102) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2023609) (lf 7305739397988488773654) (lf 2023609) (lf 2023609))) (node (node (lf 999903581552459926) (lf 6420241642551826022428) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 100067638165556) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1130534360165761072) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 15570305128) (lf 3408153) (lf 3408153)))) (node (node (node (lf 109960357789828) (lf 3359063) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015240155303) (lf 9371729702649489375262) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928820162573) (lf 9371900864724097204300) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873101) (lf 91268592222216) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3422724115) (lf 85772107743256) (lf 3422724115) (lf 3422724115)) (node (lf 101716973625493) (lf 131953475846196) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832804037) (lf 137998105575436) (lf 14832804037) (lf 14832804037)) (node (lf 1085498367919390896) (lf 96766553096206) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7896026205551422750854) (lf 9371765728147973521432) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564843) (lf 7822284272944942678060) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 16845946950) (lf 1810525) (lf 1810525)) (node (lf 70927023792239) (lf 114360215797796) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1368103) (lf 6715425576528734748700) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 9371864822732938641460) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 1071964473856475204) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 7674728336952530599984) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1409392645) (lf 3195187) (lf 9002947964452679057476) (lf 1409392645)) (node (lf 11745452171) (lf 109961632350236) (lf 11745452171) (lf 11745452171)) (node (lf 126457260597382) (lf 8855355989767643299894) (lf 126457260597382) (lf 126457260597382)) (node (lf 16577798375) (lf 1130537660848177232) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217805837) (lf 3211625) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703087) (lf 7896071241543333707806) (lf 7583703087) (lf 7583703087)) (node (lf 8707800064226900869260) (lf 10402988040) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735783) (lf 7305739390291907379208) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108525670547) (lf 8855148807692109463576) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730988573316399126) (lf 117661166649416) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068487) (lf 1071941932995690510) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443547829) (lf 108861583835156) (lf 16443547829) (lf 16443547829))) (node (node (lf 828746454143238280) (lf 9371900836136794882072) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499741) (lf 6715425586424339398702) (lf 499741) (lf 499741)) (node (lf 8523604055) (lf 792724804284579878) (lf 8523604055) (lf 8523604055)) (node (lf 3187075) (lf 108863999754296) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1107999866133332048) (lf 1105927)) (node (lf 90673421238057828838834188) (lf 94568603549726) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13490512069) (lf 117660629778496) (lf 13490512069) (lf 13490512069)) (node (lf 1621357445551784008) (lf 138005219115126) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 2080497671) (lf 3539315) (lf 2080497671) (lf 2080497671)) (node (lf 3691421747) (lf 9371909846634584522782) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579145) (lf 1130534357481406472) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 8560226073697495678984) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237015) (lf 7084324427007554584600) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 139652204838996) (lf 1515577) (lf 1515577)) (node (lf 14295834777) (lf 137998642446356) (lf 14295834777) (lf 14295834777)) (node (lf 17114783975) (lf 91269531746326) (lf 17114783975) (lf 17114783975))) (node (node (lf 990895282651873420) (lf 94568469331996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341871) (lf 8855337970971087274030) (lf 8523341871) (lf 8523341871)) (node (lf 1585337444088905808) (lf 137999850405926) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 3408145) (lf 129755660517446) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488437388) (lf 94568603549726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035209) (lf 117661166649416) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 9002677715489687502856) (lf 1941613) (lf 1941613))) (node (node (lf 5435940873) (lf 3416479) (lf 5435940873) (lf 5435940873)) (node (lf 64325255864357) (lf 1425454) (lf 64325255864357) (lf 64325255864357)) (node (lf 1089988771796639890) (lf 891797947766325260) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507192107217) (lf 129751768203276) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 100615985488019) (lf 7084360455804573614104) (lf 100615985488019) (lf 100615985488019)) (node (lf 864792845495992472) (lf 7822230229749414133804) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056413) (lf 82471962238998) (lf 2056413) (lf 2056413)) (node (lf 1908921) (lf 7674728322658879438870) (lf 1908921) (lf 1908921))) (node (node (lf 1315106070263595045) (lf 7379472334386467536924) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 11806492703664705601592) (lf 105565196386356) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852597349) (lf 1130512370469748792) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 15972958318) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006739467) (lf 3391835) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 7527082316872943042590) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082885) (lf 123159530176596) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823917) (lf 108860778528776) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013707411) (lf 6715317487938654404632) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 112162400469046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416725) (lf 10403037198) (lf 16443416725) (lf 16443416725)) (node (lf 7852679219) (lf 127552879132686) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759301641) (lf 7896071238244798824472) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466523) (lf 8855337969871575646252) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 16846225512) (lf 6510321693) (lf 6510321693)) (node (lf 14093884494345342271550) (lf 135250937036836) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1324114369164140550) (lf 8855247889082935050268) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 11953940565910847266820) (lf 8855392017465150701620) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16443547845) (lf 1130538759554515012) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 936845488106897456) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 1138821) (lf 3326247) (lf 7674737348549831868472) (lf 1138821)) (node (lf 100067236438150) (lf 7822239228152575868956) (lf 100067236438150) (lf 100067236438150)) (node (lf 1026937276964864197) (lf 7527136373262611120182) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7449944167) (lf 1130531063107223622) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3473761) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 9371756724247253647390) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301381) (lf 131956428636256) (lf 121510062301381) (lf 121510062301381)) (node (lf 8855504637150434525356) (lf 134149546344456) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220629) (lf 9371648634557661675544) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 109964048269376) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003799) (lf 1130500273023090702) (lf 65426781003799) (lf 65426781003799)) (node (lf 9224480056519836713138) (lf 792711608333107214) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261038683667202056) (lf 8855337958876459368472) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 9224227824150015983770) (lf 8855355984270085161004) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 16846323828) (lf 6241755165) (lf 6241755165)) (node (lf 9408965512754617893054) (lf 130853024677926) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 9002947965552190685254) (lf 4630814725)) (node (lf 24741897609229) (lf 7896125283639350624284) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 139650191573046) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1130537662458789992) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093893) (lf 3178861) (lf 112710479093893) (lf 112710479093893)) (node (lf 11216124835161333678124) (lf 112160789856286) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53331750395977) (lf 1130500272620437512) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788374758) (lf 7674728314962298044424) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 99516071190661) (lf 100065759117336) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669463) (lf 116561923440716) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761493) (lf 10403086356) (lf 1761493) (lf 1761493)) (node (lf 69826975260727) (lf 9933160468) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1302683) (lf 6346391615862070296604) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 7527091332868290822190) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 891803996086911014) (lf 15101321375) (lf 15101321375)) (node (lf 3326211) (lf 135252279214136) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 1543626759) (lf 1543626759)) (node (lf 103915728511141) (lf 109961766567966) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012103) (lf 8855392024062220468288) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388489) (lf 5460875831733246869512) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 96217938911367) (lf 3162487) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308936883) (lf 105564659515436) (lf 16308936883) (lf 16308936883)) (node (lf 131956429430988) (lf 698139315498287116) (lf 131956429430988) (lf 131956429430988)) (node (lf 70926084186217) (lf 1044909888931430408) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 47832447000599) (lf 8855211858086892765208) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405154423445291032) (lf 6641611587432091074604) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1646745) (lf 1130500273559961622) (lf 1646745) (lf 1646745)) (node (lf 140204310421687) (lf 114359276273686) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10551960982613777399830) (lf 109961632350236) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 116559910174766) (lf 17114341567) (lf 17114341567)) (node (lf 942187) (lf 1130512369932877872) (lf 942187) (lf 942187)) (node (lf 3358995) (lf 127557308317776) (lf 3358995) (lf 3358995)))) (node (node (node (lf 7305658333200028598407) (lf 3178833) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026184060943) (lf 6641611579735509680158) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980235) (lf 9372026963314640552008) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 7231799291609604079624) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436219401) (lf 3359103) (lf 5436219401) (lf 5436219401)) (node (lf 101716973740197) (lf 139649654702126) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544200348022960848916) (lf 1130531059214909452) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507057856721) (lf 936825696897597452) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118209782210711) (lf 9371756720948718764056) (lf 118209782210711) (lf 118209782210711)) (node (lf 11584834534455200006170) (lf 100067101294636) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826971) (lf 11812429872) (lf 1826971) (lf 1826971)) (node (lf 8658002029) (lf 8707800033984021921814) (lf 8658002029) (lf 8658002029))) (node (node (lf 125906229502117) (lf 9371720694350722990108) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194305118384) (lf 109963242962996) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693605) (lf 1130537659237564472) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 8707908128071660404772) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3391789) (lf 1062950675720011832) (lf 1204363)) (node (lf 1035927981531652230) (lf 7527136358968959959068) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1026937276964839556) (lf 8855301946572114755638) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7986864231) (lf 1130537660177088582) (lf 7986864231) (lf 7986864231))) (node (node (lf 3020005387) (lf 3162467) (lf 3020005387) (lf 3020005387)) (node (lf 8781505959233624260750) (lf 7822239229252087496734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 9372026976508780085344) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 9002758780282980319240) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 6641539518842936737816) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772698647) (lf 117660629778496) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650899) (lf 891797947900542990) (lf 16577650899) (lf 16577650899)) (node (lf 7852564565) (lf 7305586274501646270484) (lf 7852564565) (lf 7852564565))) (node (node (lf 101715094462601) (lf 8855355973274968883224) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575901) (lf 131952938975276) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 1269888) (lf 15101304989) (lf 15101304989)) (node (lf 70927023743073) (lf 108863462883376) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13221568645) (lf 3211577) (lf 1044943973791891526) (lf 13221568645)) (node (lf 59926672416805) (lf 117658213859356) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259986953) (lf 7822320312737077985344) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 1130537662727225452) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918820095354028164) (lf 3211631) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 132504104607917) (lf 116558836432926) (lf 132504104607917) (lf 132504104607917)) (node (lf 7583965261) (lf 891797947497889800) (lf 7583965261) (lf 7583965261)) (node (lf 1144045712696983726) (lf 9076680864566774104072) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136348821) (lf 1245208) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 139651667968076) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101255833) (lf 1130504671472320532) (lf 15101255833) (lf 15101255833)) (node (lf 69826975031351) (lf 9076680871163843870740) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478164998020038606868) (lf 7084261378811794538524) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592303) (lf 9371765740242601426990) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1044926383417786406) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 127556503011396) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577741) (lf 131951999451166) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035269) (lf 8855446067257749012544) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742795) (lf 81372987424776) (lf 7315742795) (lf 7315742795))) (node (node (lf 95668115988618) (lf 3277175) (lf 95668115988618) (lf 95668115988618)) (node (lf 1089971177462849682) (lf 131952938975276) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12470512451469814947858) (lf 16845471756) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 62129722499121) (lf 8707502790911056789516) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 84023517546404981246148614) (lf 7084333434206809341976) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719513) (lf 7822203208151649861676) (lf 106115288719513) (lf 106115288719513)) (node (lf 778323) (lf 1130512368188047382) (lf 778323) (lf 778323)) (node (lf 2023669) (lf 134150485868566) (lf 2023669) (lf 2023669))) (node (node (lf 122606218043535) (lf 117658213859356) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 9371900848231422787630) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 1130531061630828592) (lf 1990885) (lf 1990885)) (node (lf 3211543) (lf 129757942218856) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9740205143286557491204) (lf 3473749) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 91276186993368266130636814) (lf 7822203200455068467230) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162629) (lf 139651667968076) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693613) (lf 9076473698983914684424) (lf 7315693613) (lf 7315693613))) (node (node (lf 1225023082331209736) (lf 3506559) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 134702322573477) (lf 112162266251316) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295916741) (lf 1098963530625744908) (lf 14295916741) (lf 14295916741)) (node (lf 1085498367919587536) (lf 675618018021261326) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7896026205551489900690) (lf 7822239225953552613400) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548443) (lf 9371765739143089799212) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 13154607172) (lf 2056395) (lf 2056395)) (node (lf 1711438234393477180) (lf 101166076067876) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 125355869642884) (lf 7822203199355556839452) (lf 125355869642884) (lf 125355869642884)) (node (lf 106115490054320) (lf 112162266251316) (lf 106115490054320) (lf 106115490054320)) (node (lf 15906709733) (lf 1130517868833275972) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 7305739412282139934768) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1409359877) (lf 3457327) (lf 9076689904751377694788) (lf 1409359877)) (node (lf 11745468587) (lf 8855301932278463594524) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504451858438) (lf 112162400469046) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7986798631) (lf 1130533262801600592) (lf 7986798631) (lf 7986798631))) (node (node (lf 3020136461) (lf 3309923) (lf 3020136461) (lf 3020136461)) (node (lf 62125695688749) (lf 7527136360068471586846) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306960629901) (lf 1130481580922486792) (lf 130306960629901) (lf 130306960629901)) (node (lf 13503521126143666995246) (lf 7674638242969750470664) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 86321931657363) (lf 86871619387416) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633258007) (lf 112163608428616) (lf 65424633258007) (lf 65424633258007)) (node (lf 14430036119) (lf 1044920335231418382) (lf 14430036119) (lf 14430036119)) (node (lf 16443662549) (lf 96766955749396) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268876937) (lf 131951596797976) (lf 10268876937) (lf 10268876937)) (node (lf 499765) (lf 9371900847131911159852) (lf 499765) (lf 499765)) (node (lf 6510338135) (lf 882795697320525860) (lf 6510338135) (lf 6510338135)) (node (lf 8657969217) (lf 135251742343216) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 1062963869859545168) (lf 11074183301)) (node (lf 90671650296583557193433100) (lf 9371900838335818137628) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874249) (lf 8855355995265201438784) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040712) (lf 138004682244206) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918828892453707908) (lf 3408241) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131954281685166) (lf 8855392005370522796062) (lf 131954281685166) (lf 131954281685166)) (node (lf 7584096337) (lf 1130531058946473992) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946257) (lf 9002902895471056437256) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230220957885309074) (lf 6420241640352802766872) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076626847213796245654) (lf 1966192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843413) (lf 1130531059751780372) (lf 1843413) (lf 1843413)) (node (lf 17114783987) (lf 8707800032884510294036) (lf 17114783987) (lf 17114783987))) (node (node (lf 846763051944411276) (lf 7822131141761518780444) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309023) (lf 8855301942174068244526) (lf 4228309023) (lf 4228309023)) (node (lf 1585337444088922204) (lf 1130534359494672422) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3211529) (lf 13154385988) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 11208302727) (lf 11208302727)) (node (lf 8707655931444491223180) (lf 6715389548831227346974) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595131529) (lf 8855355999663247949896) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 8559955857719852957704) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288457229) (lf 3219847) (lf 3288457229) (lf 3288457229)) (node (lf 64325255864371) (lf 105564793733166) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309215443) (lf 1130504670935449612) (lf 16309215443) (lf 16309215443)) (node (lf 111225898279995991998988336) (lf 96766418878476) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 118208171548823) (lf 8855220865286147522584) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526453) (lf 7084360466799689891884) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 1130533258909286422) (lf 1827037) (lf 1827037)) (node (lf 2007273) (lf 7674674279463350894614) (lf 2007273) (lf 2007273))) (node (node (lf 999903581552459918) (lf 6641602571436743295004) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 70922862567473) (lf 9371765743541136310324) (lf 70922862567473) (lf 70922862567473)) (node (lf 133056612319460) (lf 1130538758212337712) (lf 133056612319460) (lf 133056612319460)) (node (lf 3424537) (lf 135255768875116) (lf 3424537) (lf 3424537)))) (node (node (node (lf 900803497552822404) (lf 3424599) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318524477583) (lf 6715425577628246376478) (lf 97318524477583) (lf 97318524477583)) (node (lf 59929625468997) (lf 8855401037858544992332) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873069) (lf 96766150443016) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3422740499) (lf 6346382606463792283672) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025317) (lf 139650057355316) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832803989) (lf 698139315632504846) (lf 14832803989) (lf 14832803989)) (node (lf 1085498367650955440) (lf 107761669537806) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1253401) (lf 7527136356769936703512) (lf 1253401) (lf 1253401)) (node (lf 1564827) (lf 7896071249239915102252) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 13959913552) (lf 6510321749) (lf 6510321749)) (node (lf 14093889002893308969054) (lf 127554355527716) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 1324087980348203014) (lf 7379508363183486566428) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 46734412128261) (lf 116560312827956) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 1130534361507938372) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 882802292578353200) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 2483134469) (lf 3277107) (lf 9076734940747651481668) (lf 2483134469)) (node (lf 15772016811) (lf 7822320292945868685340) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575462789254) (lf 9371864823832450269238) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638257863) (lf 1130538760359821392) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049483) (lf 3228009) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362477613) (lf 8855301933377975222302) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898132620) (lf 16845438984) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192058031) (lf 7674674271766769500168) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283283) (lf 9371657641756916432920) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957927) (lf 123158724870216) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 1130534357884059662) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443416757) (lf 114359142055956) (lf 16443416757) (lf 16443416757))) (node (node (lf 237595) (lf 8855401009271242670104) (lf 237595) (lf 237595)) (node (lf 12953559221) (lf 7527082325669036064814) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 1130500274633703462) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 114361557975096) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 1062977063999078504) (lf 1006706695)) (node (lf 97318390292645) (lf 95668115193886) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 123158187999296) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145191) (lf 5460866824533992112136) (lf 16175145191) (lf 16175145191))) (node (node (lf 3154239495) (lf 3178869) (lf 3154239495) (lf 3154239495)) (node (lf 3557187603) (lf 9372026940224896368670) (lf 3557187603) (lf 3557187603)) (node (lf 132506252353741) (lf 1130537656016338952) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913457) (lf 9002947931467330224136) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 17044108140563) (lf 7527046284777389129752) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953558581) (lf 139652339056726) (lf 35737953558581) (lf 35737953558581)) (node (lf 1745049) (lf 10403102742) (lf 1745049) (lf 1745049)) (node (lf 17114783959) (lf 96767089967126) (lf 17114783959) (lf 17114783959))) (node (node (lf 8117414155484147122316) (lf 95667980976156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341855) (lf 112161863598126) (lf 8523341855) (lf 8523341855)) (node (lf 15101321425) (lf 1130504673351368752) (lf 15101321425) (lf 15101321425)) (node (lf 3440913) (lf 130855172161606) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 7822194193255813709854) (lf 1433647) (lf 1433647)) (node (lf 15638012041) (lf 131954818023496) (lf 15638012041) (lf 15638012041)) (node (lf 7584194667) (lf 9076464691784659927048) (lf 7584194667) (lf 7584194667))) (node (node (lf 5436219407) (lf 3441021) (lf 5436219407) (lf 5436219407)) (node (lf 64325255864341) (lf 116559910174766) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 1130512367516958732) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 135249326424076) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118208171532435) (lf 7379508360984463310872) (lf 118208171532435) (lf 118208171532435)) (node (lf 516157) (lf 8855247897879028072492) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 137998776664086) (lf 1810587) (lf 1810587)) (node (lf 135256306679992) (lf 8560172038198548529174) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1315106069726666756) (lf 7527046286976412385308) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 11806492703664705601584) (lf 7822284277342989189172) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7047258181) (lf 1130517868027969592) (lf 7047258181) (lf 7047258181)) (node (lf 3440925) (lf 135256305746036) (lf 3440925) (lf 3440925)))) (node (node (node (lf 5033287691) (lf 3318163) (lf 5033287691) (lf 5033287691)) (node (lf 131403384971407) (lf 98966650126366) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323595) (lf 131955623329876) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057627309) (lf 114358336749576) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161191059) (lf 7084252369413516525592) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1490998) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 738675560569667598) (lf 134704470204565) (lf 134704470204565)) (node (lf 13651122103080490516530) (lf 129751902421006) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 31337759285257) (lf 8855301930079440338968) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056371) (lf 9371846803936382615596) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 15838961772) (lf 6241820749) (lf 6241820749)) (node (lf 1148555360443678942) (lf 11006902308) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10847144912193109417990) (lf 9371756723147742019612) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11953940565911115702276) (lf 9371900851529957670964) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16443547813) (lf 138001863671876) (lf 16443547813) (lf 16443547813)) (node (lf 3162407) (lf 7305793459875714990136) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p35234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x142420b5197a2ee0114451919580de1ee643f87b8a247064489143398c52016420f4337866e0dcc19c5193805245728c8c517083d463e002816ca31b183402681fc8fa322cc3e8518b88be01e28c4c05f08390c1e39f874102dd0c0e183836b0605461e0d08599077e1de482b81c6a157019485551858a2a10628c1c39107362d5a5a1c7990f1a2d0a8c0c55d0aae0f343c14173805201c400580b082df05cc006816ea1d31d04874517f806607aa8bec3b10b36441a346c00f0142419a344c68d0b9a1a228bdc58501364434338823b22f32384408c8bb102145de3058638a2eb084c13851738c0207ca8b8c0810159075e1b783690b4e075a8b7c3c9066145b607d816ca2d717e484b5169a2ae18f28b3c01f046a077a8b2c0fb0271458e0978300a2c30204066515f810203228aec0810161456638282cea0ef069c83b857298a304748ac48ed8786314241cc367108e20e2469c31b11da20a64698828a2b717f4207859309fe0f8a8acc59307c5455e44d8853082906f60d281bca2ab0204057515383560694057515189a61c1a460c8d71181453e04080caa29b0864008514b862207f28a4c3c307c9451e30c8414a28b014420b48c39166230a8a1c2c3070d450601c8134a27f189c2eb45118206144426e47f58fea235c3db481b919a206a89ec637227707ec89cc6ad1135219e4298866a26f003400780caa26b085c142486d91a621b2899c455226300bc206512f8bae1d8c3818572a25b427c0f148db875e0f6a3d5c8db0f5644ae44185b6a25315ec3b451278fe6214e46a8852a24b0c4457d512380aa01ca88fc763223d44862ef843107f5447e3808572905b0b6c2f0802303c11ffe1a387ff11aa20b288ec0fb0269446e0ea83d3079e1aaa05bc5ad07a61e12059c0b3000e02da88cc4ad01d5418e1e59062a20f441c2db51178ec216a43a58782a22b1e04192828ca22706841db8143038d444632484bd0df1443e1e387610e6e1e0a86ec3af21b944361cd86710edd442e1c8857b0b2e44262dc910787be4416444888b108507560d381d4a20716946274c51842e0aa41454c4f8ec20f1c3c247ad8a161eb43f543ef87de31443c48c4e87df1e5c3c68c8e82770ab43784137826e002409d43ed8bfe0bdc0f8407b87de0da41f6407980f6001403c5101807210223d0c00f001a16ac065479f80061e843cf46578cae11a287fc083090202c2858c063216143f63b087370f06158438350fb8b7243e63bd90f791ce2202845c2a921151f5e46987d6a163147c85850f587a21e1a86bc5f3080d3e0e2fa864a9e7b1afc303863a81a301040218045007e01ac0708f3d1df23d147c78f83007a09dc06882069f0b17840ef40d181a205544974f3d81c20104021803f007a3e1469f8eed1e7a3cfc13b862d01a2108410785ab079607527c2c0e101c6010c01f803d21ae3e4477d8f8504ee43ce316820aa1e30c8c10650ef849643b62fd81eea1d70bec0f850e9879a1e02873c621041543961658386a1c7187c20f50e185860cca86fc039027143761c883dea1b7432441750d981f605c23c3c7610f0d435e01e90c6a1ab00ec00850d38bf2124420350d189121bac26250cfa19a18e268fcd1f1a3a15ca866d0c91139432e300803b0815213e43f884ea193235c3fa50c78a2e110420d50c58886430e30f841ca183145c220841e8ffb00dc17d81388f531ea43fe40898356022213ac27504e60e1a85fd09b07f942f631290b58c5a0a1a3f8d0991a091ece3f885b90f6622323f3d0b50fcd42ee347828aa17318b420e50b78c560832825c58f209504961d48124a16b23a444050b3825a047400841258b260492858c629084142be43c85b8a1470694851420f8c5a083a268c4d10a0142860d290a08f9722cc3e548ab919a22aa856c58d0935212e46b884aa15718b410650a991562334426487591d221d2853c7c31105203e46e880e90f341744414877911621e23d6c7ad10ed429643c888b1055428e2ca90a1874606f284fc84f10fe1fea84ec3a1210941362ca904c8f031d843c0509b9096235c44e5099834e06ac06550518b92414445350978caa1a1284ac217050d424e2e985d50d4d42462e585cd0d4d423e3de88e29173022c32e90848f5f1ebc45c5073873241ca846c8e711b1422e1d083e4a0a70d54829508986f60a3a843c0a70379421610b8258a1071ffc46a8848a103119c2b9507f80b6032a83ed06b07b941ee3d787c101d51f7641f87c391ba1f723d8c7b10f8541e606381d6a0ef040c0ea482391ba208a83ac4cb0a1541ce2c4866b0edd41c6161906f842e0e941c3506d833e16240d7506ba0ba20fa834c3a702460f8a833c1bd03720e9c09c50658b121db2831c1a702aa0752447c5fd08191ab646a87fe8d571aac2e886ac819f033c00580d0908b1ecc422479d8f3a223c2e448179176205a40ac8e91029418607d8010a0bf069c0eb48b78dae1dbc45b905d91ba236a82dc83d20b323a43f3505791de1fbe44587ee91cf23a4473505581160962829c39f07c9414646a888ea09f239c474883ca09b0694055904b875206f23dec7b10fc506ee0cf8097036203ac3ee88dd0f7904960d2812503750f8e0d281ba87c30f8c1af83e0a093067c2be838f035d411e0d0859b0762071a2dec465093116ee2de854b0b7541161a183ad07c1) (ReplayFast.packedGroup 6 0x479e84d83f8a35b051c20b4f7b89f61032523c92b163a05145234f6fa3fa1d747b791fd24ca3dac92b8f3b1eea46b48ce91bb1ef60c0c78a817b23cd49562b185c29ed74994930925524ae00a4938819b1ee63cec7b791ab1ed549de1d183e2a4eb0f2c0e851ab861e46aa935c2c5020949867ba926124d549ce5e4814d175149c602b8074a4c349540149260a4df0b24082526d8b2a06e2935d265235b3dcc2128f708c7b46b420b463b80ae44ea2e2c63d0b8a18ea934c5a703a51e7e079801d00fa1e7a933c4ff111d499602c841aa4c701648715261a3fa17cc92fc53f081949762d681d8a3fb3dd492e805923f949767ba841b23f9496e2338088a4b311c41fd5255a4aa3dd292bcf75224600a492acef101b23b52929d09b244d44e689c9226a17f489c2ef8025217d494682c81c6a49f012413192318c1a07ea913c5df0c6d485e312841ea357451c8d591bea41f11c489051f3809647ca8dbd1b7228d47fe2ee863ca3fb3ddc2158f72a3e7451c30c8263236d479e16f8962a3bf169c82f51978b1e06e28bdc5a50b1a170a89dc279222b189c105510b8f96000a843c8b10d2d41e6316841ea0cf15f42db48e9885e465a46ec7992215235e1e6911491ab069483341bb873206ea467c60d246123362ed920e917b183489d48bb8c1a485a459c60d244d226602191fe912f0e6c8bd4895805201c2449c05300e1222e30d92028c2f0c4430b48898d7247f243fc043237121f602691e690f701448ef487180a247ca0d7c19f035d070e0d081c2839306840e448698b2a421a0d8c19f036106ce0cf81b2835b067c0d641cb8342072a0e3c1a1038d07160d081c4908f0f3c83c47e5908e1f923e2c8470f89219644588889077222c43847a790761e9a3ddc83b0f75207643f881c8f4b21fc3d2485990fe2162431c8bb10c9217645d885c8f8322ec3e0483391ba20ca404c8dd10111556474855481f323a407c482791d2209a267c8b3099d1f1e45987c690c322cc4674463919a118a160c8d705811e8e46b87a2903f235440f46ff917a1bfa2e4c8990b91217e44b85c8906f22542e44835912617222aac87b0aa920ce43e8554899f21a4267446390c2118a40fc85f08c52076431846286cf20dc1b3480b906a0d9a404c83306cd0b0640e82c08f8f207c1604215901608523d1c809042903e63e380f880071e8c00147a58f4a000a3d3c7a7000549362ea8684a3b3012c8ec518b8336462a8dfc051237d45463b19150a2cf179c8b3514780a2451a845c3c32115431e03190c6a1e3018487850c180c643027c1c6211f05412e0d2904a820b06a408247078ec61c1a3bfc7610efd1e0e3b087828f0b1d843c241b7834a06da0dcc1a5037106fe0d281be8cb71d9432d41d3834e074a0ecc1a703b107460d381d0a0cb0e7483250b780c242da28fc6290a3d46f603091bca3c701748f15117879a445a05bc761016d083e032820ea497122c205524986f60dd4199524782a2004212ec60d244a07f212bc25706da0972922c4490839490e21f841ca4831acc319523f801e02b291ec0592477189420e43398892145419c5239a35a1052179c5f905e541c61e490708fc71f8c1b3888b106d48de1688138900f20ec4035235832e00ac914523388ce127a89dcf3d04ca44ea918c2650d7e44f2917c02f08aa448a916c171001e033287ac5a921e948ae04380cca453015c03b5227a296489689c8638a44701c4910c007019942de19790b6a43f18ac104431f841a082c18f82748d1b165434651858c524612435c8dd10d5487688f85730207040c26e521b8c1a477290cc60b0829485e369863aa42b0c8c85552138bbe181c35f8636864b18ac1925211a13645da907c6cb0c6d111e031844689e313c42b9451f80c6147c20f520d8c9a224634b85c9115e235c44848d18c3e016420e46178086185c46850fb8b3243ea905c60f24131934903c735240b474c46452038dc6192a454c8d7115148062f484e30e2947fe18887ff229522c646688b0a3fb08c42f2847923c946ee2f991baa3f716942e151bb89f646ea418c8e910620d9a8fcc3c707d547de2ea86a8a3eb138c57951f3861e46fa8f5c19723d547c630f844b083923468a586fb0e6a234440351ef8e8a0cda8f6c18900ed47ae0158076a3d3173435447cd91aa1f328f3c5c523bb0c3c0fe42f3806a4772174c2f305d20e1a8f2c64d0ce54646079814e888f187c2239190a3c709dc87351e184be03328efc319233246fc8d5d1ab10b1477624a840aa3b7124c2428572a3b3184420a51d78e6e175a8eac6db21b1234641d88d0a3a7235c44885c8918f235446351d190b21a5c43f88b4a39f010c8a5c6172295473632a8686864b0c9410651cb80360ff286cc6550d51062e0c590d8a3931b6c30d86a8a38f1f0c3f451c5843e0e1a8e1c617063207f28e0c61f088e10728ddc039237546fe30c81fca37b188487851bb88a610328dcc26303f546de42c91ab03f546d60cd8078a3670f4c2d681d4a363228c31c48a5914a201a8c6c30f05be1ffc8c651af800a17f427c840c849b13ec09a4241849a09041c351ad909621528d5c87f100946a62b18498a34f093c24a80b0a34b1eec41d885b0829468e31c91a190a6226a8cfc26503f542e603290b8a33b17f427c9132a3370c648c648a59076229431a51998c2a)) (q (ReplayFast.packedGroup 6 0xf2c2d5816703a94f7e2cb859918994f762be93cca7b70f2c0aa81d082af16ac0ab81d4a7b315f49e690a70b6d4f5e2be93cd214e16e29eac5bb01d61f163e2888ca7a7029c0df53d183924f3e3f385b6a79b0e6404b81b0a04b16642cd8aa0a037132424e4ebda0363af42149024a39b1b748e653cb884a10cc74e450f8a1e15ca9e4c4cb09d14f1e0918302a78b17fc0f953c387a20a3639f85a90f050a26146837505114e9e1d393a6a21b15e4857910ca7831a849e053af8e964eba9e0c3d10f094efe2c79068a77b413c3bc53bb878e4eca9dcc213052a225a9dbc3c707c94ed61ad8820a73f16841df872f273d4ece1cf835507d14ec602e8206a727147c83c833291bf4e4c46f53af82b60cd29d6c3bf0b421dea9d5c3c707d14ea60458236a74f048c0db536f820e4dba9d2c5850edd4cb6109932ca74703fc9d0c70309b94e7e0a6877d20ae072a85dc0b921752036418880d04714e761e1939b86ae0fa28bdc7410f0520663f7881890770e8c9b14825897e45ea410c3a307d1154e1e182ad07d50b961728821104a20c441d855309d14e662c2910ca72f1a8487453958b46170a9c9c86d09d145be100916ea7231e9442f46778cfa19dc2eb538f87661de294dc3c125354e361cb87130ed94e2e43b850aa7130abc8fc53878d221dea9c2c2c306014e0e2fc840ca7031c8c09e8336a6ff41ac3b750a5a14a0c6a9bec8290fd54dee3138208a6f3163c1f148738fca21ca9bbc3c707424dd61ad83e8a6e70e742c4865d0edd4dc60918300a6af0e841549356a6df1c24180536d855e4dae1ad807aa6d321942d9536785ea00dc0f850938c46424a9b2c3c106a20f929b1c3c106a20fa29b0c62908314d7e32e8258a6bb04340d7535b825e0f8a9acc35700f54d5e1e183eaa6ab163c93b53538e5e1de29a8c2bd10614c9e848932690ef21dc477534f88d215ca9a6c8e110c611ea3eac7c30fa94d2e01b81eaa6930d4403d5347827a4d16391833483db17d40f650a18b1e42829a1c58f03794d06031841aa67f0f041a783e8a233026c0608295039244643e087eca5cf17b4973533d8bea4cee01681eea4c7112c93150dba5ee0b7486d506180b6418299cc61903f5202e07e82ce8ffb4c6c1c344fd89fa1ff2068c0d100dd09c63068043246207f415e83b504e2205c40553378b4a1e0a99ac05f2475497e2fa803b24bd31762718c5ca4bf114c92f53338c021134925511580ba4452998c8a3265f183431c532d9062203411d51f78ba647da995c6e10c95124e01a849308154ca601981eea64f186c325530b8c024c2a97ec03725f944e62f69138a64b16ac82f53238c0200ec96050eb806e17fc8755321806a10227bdc43d1ef54c7e2f092e6a63b180401d840ea63719641105319803601ba98bc573262b03fc26e53138c0e18e2988c27705654c3e07d82f502714c3628b843d20f14c2e01d840ca613144c28685728f971f2c0f051b18f7246c2983c26d24614c1621d924aa60713ec88051698c0e1af48b453018bda0fec0ef846b0446457297fc5f3089e492a933c03924cd492e01a924aa33f184c8cf52fd8bea0bd40f852f785ba4bda97dc06321854be62f683fa848f187c12352f78bd6078292cc5ed24b14bd6232865aa5e70b0c19a50dba1b60d1a3e5c7cb02290c8630981fa863f0cdc1878afa84eb1bb415c42478886462211fc247063e172c0f881ef05ce08fc13a83870642081a123c24705e207aa978c23f070d4bbe36a842b0c6d4bb621291f2a5d74a341fd52e980a6020495152e7803e08b40ef52e5804a0b6c0f052e388be00b489151dd809a4772970c51724c94b7e0f090cd0b894b2e01384272596078296ed2af11394b6e16183c906694b662e5841ca5af172c0f752d5874a4212969c26315b14b46016805725854b3e2fa81eea59b43247b852cba19222748bb52c98c5a490a963c8510f520782962c18900e14b0e31085f52583083410581f120e207ba95fc60103e14af622e92bb8dda192a95cc60103dd4ade12481ee831f01540c78070a56b00b40f552b3805e01d2958c05700e14abe86481e08ff311ac26247cb8f961fe2956c02f08ae01d2955c33d066e0c3c58152a9888a01d2953c123254b0e9c2ca83e2a46f009c2f08637113a212c86483fb03be11ac1119192a273009c1fe81e109be48da251c60d2271127624e855b094547f635692a3237e003c8fe51b78c32014413291b6a547186402886ad23c207ea950c67f0de54a7e2ef92111e7544561409114a4a7494c79d529d87960cd227bc60b22ad13c627b84f0982b3054778529b869e0f9294cc81110154a5e2db883311054a5607d90dea5270b0c17e52918c56082a450c73510c32184450528f859645427bbc21f0bad3dce84d85c49ee322743194c159ee6012c60a842308be11547bb91a31ee149fe2e886829ee749fc7b9528da13618ca945c3c507d54a262379120a50f093c0b95285879a0e1a849d0930e994a0e3e19048a503176c3648632a437013490d527f8892305293ec625084144e692786d5227149ee424927990a6451a8d1c60b082a177c8d1527587a616b482f52618bbe18e292bc58d0931483e44d9176a3fb0c240b84f6f823e04127b5c5dd0c713cee010920e982b3dac92b8f6f182a3cea62ec5e907f930564c18c5d028e051460a92751545) (q (ReplayFast.packedGroup 6 0x350ea17945c99f333142ef87f1082a0e041bb828719f236746e48dd30882034ca2f8ad89a5351446bf4cf9a132036c6808cf919ef010c4674cc58fe210546638065287e00c46b380db198a3664a1f80330c5a01942ef80db19f2350c30386bf113a228c85f90c90f7233dc03790991a513666032940519a2365e6e48d1381b6344a6a1ccf92426359a694c03f2836344a67cc5710ace157c2b690991a3d33de6a1811103c11fc667b800501ce03743f84cf799ee331c67c8d7f034a06ac07380ad22ae427c91c4cf9a2a6331a67bccc71afe039c8664c5fa8a6365a20accc71afe317c20a8cf70026006c00c801719f212546b74cf9834a06ac05a82511b2e34a42fc84fb081d33de6bf81a5035633dc07380af28a202b467c822304a221446cc8f7499f311aca32946c99ef35fc002803119f2502c2358cf710965194073946c99f300cc0188005044633dc8648f851ac133de6d381a9034e1edc42a806f01b605dc6b9860b082e140c84c816d19ee05e467c4da78356069c0228043007e369aa05c1a50165105620a8dc4a47311ac24784951b9244846e051579afe088c1288f851b2543360d281ab28d510560228d7f034a06aca358d7f034a06ac20a80af28a202b423584951b92088c1288dc12242364c4288d998f523e1220ac60b034a00cc6c98415006a3704a05860b08d648e41fd4c5f998e01a46bf8d991b8a374c0228c5f0026433262fcdd3034a06ac0579451015a12546e484610cfe317a866c60b1afe0694019940b1b2645a46e4848f082b02cc11184149b3335fc2b885670abe15b406d80e71b32433468f8e1928d2514220acf85224e1052866c60b1afe069435f90cd28da454c0598013006a00cc1118d970bc24fe2866c60b008a455c9094d999afe06947058e01091e5144a2380b3002600cc6f482231b32484c8668f84a8df09447ba546d891e12546f6546b8026006c00c8dc11b26125412880b4a8d3001484c546788d651962ef83fa90ff186443f54638876503aa30cdcd086a3702a2fc26d1a09516621d9458a8bb195431286dd0d51516e3ca90af0edd516624490caa8a700cca295457807643ba126c0390499317e35e8c5ea8ab1ba43108ccca8a717ec12881eea8a3123c8a9527384da49cc536544f805a43baa26c6230d51512e2e886848f9717ac17087caa8931d7418052bb8bea4aea3fac7f51059511e01a848b22a551161c0836f034a06ac05780b300660952a21c429082951060148074a87f06a40d58065002150f613d80ce8a87150c2978418a87716840e454398bb618daa19cdc91c32467c6d553fd8b120e743b74d5b829a1cbc6ad53eda0b60f72879c06521e509360d481a50499442e8858114999b17bc3254cc79922359c66680d701c233f40298c9c992332449f694331b2a331a973c0270bda50e49734d958bf200bc2288d94998f0dbc1c093ed27e600b412993fd2866359ca1d8ccd1ade08b422d8ac9198e48ec06980d719f950ee0168d60a853331c6b753fda8664fb46b38c9107020ddc2f786e708ba192c30d8621050e4ff4a145439a13e0fea966d31f0bc24b32a1bcd8f07b235aa8e4c655239150d61318adca86735dc6b380e5199950c601793f2a84f0e041bb9426a85f42641424b2b8a822caaa16cdab0866368aa15c6db0d0550a69ff8adca84f0a1c9fe527f8bde49fc32554259ade10a46b954238dce1a22a10c28b0415507e1a6830085f700dc17d541d8c361a9aa0cc4232476507421a842f283150766578427195542d685a8435086e37b285accb3086232aa069c38106ee06ac0d380d3216a4622a0dc03f0082430467c541999a237a29f6d3ed1939505e226848909f2101aa0ac7830d4d4fb66b380e127d9504e0228416a823195489f540f8bf23652a06c1a9034e145c0b6540b8bbe17846e0803b1b2550263048638a80f079412954018bf211346cac489081533be1368bbe99d31dd462c4ce58c42192a66ec6e70c95336635986349923359c6488d7e99a3110491d4cc5a13233da648c36f070209649f98cc5280e3274648802f1ade157c2b8802f094208c4a004cc79ae6109c6bd4c9180263244017802d005633646748cd119ba33943ab8cc719a233641b7855f06fa15b467783050a02365266ec5e50d963e143fd90c9109e22749448ce108b648ec66e84270c1618daa03c0e11999500e23c843507f5369e68794031b4d50160d581a728070a0406953ef915a213c1fd4d9589c60b845ae4cc587020ddc66290990515350e0d481a702ee05fc0bc8d951a860c8c0b54d838b364f42662ccc501ae06ac0d380d319f933169f78d8319d233129f8c503061246460208179232133161b7838104b206ac0d38cc515814fbe2af8571035606a486a84a127e600b41b7838104b24fbc11893f1280311e45c053f181c232aa6cdc5150669331613380d3198933a66cd93f119d1366e11682311b354ffe9ff826704c636d29ffc5710ace157c2b68d0104ca347a9fec1ab034e034a9fdc3b107b94fe69668f84a7ef43249fac89d0c694fce0d481ab00214fc61178cd0a7df00b464893ed8356069c06d80cb19894fae0a281c4a64718b40329322a7d302740d846758cea19ec2eb53e78f3215ec83e876ea7cb164c04380810ae60dc40de53c58afa4d720b2c15f02ca004217dc2fb27894f8e10e828aa7c3) (ReplayFast.packedGroup 6 0x68c07c513982f646326e9c3991ba537062d08dc09b570ee46d54d17873a345a67ec05919f9442e01392f8a19b014499c50b580c6503284fc581271931760128c5ca107164c9ad4f7b80723dea83cc0632619386602791989c170f148ef4e058d721844133864d0d2d21a60d28868908f069c42341f38bf607ca700c03b257137ee03290789beb00ec8b94ded878a055a6f4c579095616e26e9c58727d137361f181bd010242ca6e4c12d037d3716161812f283d37061df87789b6b0e742c487c320ba06bc9b790649b5f1604087839d035d36ae2ce93529b4f1cec3a186749b4716941e687829b3b160c9e64d998b42416447381c706261de2687c5871a1d365e3c985990b6d364e2ae81be9acf050c8234d638e820cd26adc59720cd354635080b68f5b1eb40e34d4b80fa00748854d438b3e05140e341bb854606ea476c59b0f1e16e487d88810d1e416447680b9039134ce2db8d29a1ee1de268fc5ad07a61e0a68bc5890361344e1e38c2c9a1f02640d84d0b87a21a843c04d058e7a475a680c3d30b5a02dc3c1869d23ad12461e9925c83e700cc12881f28907120c248857299ff010c9184cfd888a5102672c84b219244e2670c5db2481331e01385ed07f9331602a80fb031205c2659c1a903561052657c2e103c132962fc941695c301448b447f1861e09723cfc4890d051b6e02d81748abf17b40138ae0816b32cc05a8059195d02d605a8c9d194a4fcc36d87f10abe014c662879f1c02037c687479f80a633f42af87f10db6331402b8055007a2c646bf8427085637b46d58d510bf244cc179924f09f63384400879f1a6533166e28dc9197710ac58c46db994a157c36d8d7f07020ddc6ca94511922015c0298285198a32ec6b34cc580a633f265dc05728524b4c6b147f18db635ea2afc6db035206ac21187f11966115422d8ca50abe3734702801100ae014c6d791f31a2d329600280291921157e2af8d7f034a06ac66382510159157e66384231afe0e040d2856706ee15b40d580ad015e088c2358679194a4fcc01e805700a601542af8285289a148460a85e1197637a46d191f31a1532ee0138d42994b364c6e080271b3132861338bca95c3317417092c68fe302d464e8cc71afe00a43f846db816a1b6c22f8c9c8db735fc2f786db19ca1b6c6bf856706ee2b8432a861b0ea25052570c6db1afe02d41c0856706ee0df42b68287194a3284659805300aa4ffc666861d0eba1e1c199852115c1157e2af8d7f034a06ac05682511975157e2b885670abe15b46da8df51c32382c9768d1e997732ec6628cab0fe61ab48cf943301be3402662cded01be342a65dcf7501be33fa659c0b5193932ae01385ed03bd328605a8d7f194a324417993f30052365c6504ca587020ddc1438ca51b3a32ac657ccaf192132ae6e980531a0a09b456e4ae1834e28fc5738ae11ab62b5236dcd7f0dce02d436d8c9105e61fc40148caa995f00a49f94cab995e32cc6558c95884a2c6236dcd7f0db61b9c05a838106ee331c1798cc500ae01746528caf196632ec6558c95051610941338bba998b359c1c08377050e328402993ff198932866578cb3197632ac6508425236d33161b7837707d61d74a1b8ad68fe306940d580ad0cfe02ba05acd7f1a26352c21180b51a520bcc66340b59afe1fc46898d4b016a3314a124d4b998e1fc40d481ab1a96017c0084d4b9afe1fc4a1f80b507020ddc14290831a26108c05a92fb0fe250fc6b393ff06ee0e041428d13084635fc179837d1b4e50b48c2833b1aee10cc6a58dfb06322ea26d3cd13084635fc05a861f19bb17bc66e4d138fe235fc6899451198d344e6898da71ae5344e3f881ab035200446b3805f1a25420e30f91d49b4f331c6d380191ac2514c6bf4da78fe235fc66394511b4e331c6b390831a26069c84cc05d229d420e1c08377034e0a1c0678d129b4f331c6b38d7f016a17bc32a86db0d061a1424782511b4e35fc247861b0db61954354825f21060a04689c0e71a25420e6bf848f08d601140738dab28da4ce484192f89b4f039c7ba4d999afe06940d580af015a11ac11182511b2617b46a1c3fb213e077a662c44f281d1fc66b38005016a0e041bb87f10c423314a34942099f3317c0bf91950ff5331605a8005192233e46bf47f18fe200146488d7f016a17bc6628005284e036c6804d1d8ace0ddc3c247f18fe200146488d7f016a17bc6a18cc503ea0014a1380db1a1e46dc68e4d97800a3244373848f08b249fa6a1c005192200d42118d290dce123c93f4d299a5210a42198e009a5337a42168dec99f317bc662c6550db61a0c05486848fe31fc405a4c5f8bda4b923f8c0052381034e3f987cd029d02d60348d7f198e02d421182f328c235ec2178435216a37a469480052832034c6cc44158066004205acd7b198e35fc0d281ab082a1fc4662801300360064a368c5f016a365ca374cc58fe210546638cc519f242646a18cf9287e501401a8da6a133331c20a87f1198a33e4866943f006a4262866ccc7082a1fc46628cf91afe06a40d5909921aa365c7ba8e191b9236ac2f08cf6a13342646d3cdc11b33036c6854d978bf24c1267ccd7f28da00148a94cc58fe210546638d7f198a001402f94511b2d331666287f1082a33e46a1cd991a8642646894d439afe0e041bb8d429b3335fc1c083771b92)))) (q (q (ReplayFast.packedGroup 6 0x23c43bd551f840245bc02d8288a2f345e43b5551d874e4f940979328aa370bf4a8181ee8d0b17ec342477d8e5e1df2a8cc2c30e3a1c6497751c58eca4712108c8e704221a3c9d64211876e068482c88e728760c5c05c883104220a2aa8bc16302ba0042106c20d00c20a1218bc3b90b42370418b81c6a82f1d8ca0b5515806200cc181420d85160a14313820caa270f4ca3f5511800a033298dc0852635543e44a8029001602b29e9c595074e4f4aa86c4d90ae5542e1898180aa130e341ef55078fd654163eb8182a85b4d4c1d381a50b2a4a9c434868d285a4b4aa5fc3cb297d458e38f9162a653540c99482fca68f16841df905911ce4d1a8bdc3cd22f5540e17e85ff06014d6e161935aa9bf167ca6f55018fde0d9aa7fc2ff0bf650e2110c221070d520e01581348477520c11d54fd87661e341ef416b80b605aaa7dd06b07bd52f616194bca9f311bc88554f7878a417aa7ac5910931059e2d5816703b11dc63f28770a9e71f6c1de9059282905d60ce853302e953c609e8182a9df21ac27447dd8fba0f723d6c59f0f591f563ea818695c7160c57154ed9156227aa75c583071e2b8e08781ae82b305648b742e795c62c42122c3a505ce0912a74c10f279153061d281e52981539e1e283e8a9cb002c10340898ac6027c04454e3873a343aa70c0cf1dd9510e1ce906c8e73135c39c8719288539be39781471cdd537e26587aca0af0efc2d09057275953762138eb2a9b70b0c1984749873a1d223b8c8e50ee109161228386a9b3075402d905ea9af01c444a802b036d3e562b081d49f033e0477a826d1f29535601480729b270e94978824905ea364aa69c0c1028a3bbaa68c59f077e36ac0a69056a99f0bb41c3522380a6488aa66c2c30e820cca9bdc05502e1487e9bd921f0f01532e0048170a993080c14354c780ae0832a48c3d1292153163a08d1ea9870f3c83752cb8cfa4b2aa60c0a504a552fe3a294bd82ce0cd2a5dc14306354f962c993e4a973161423a876ea96f001410354a9858620548388763295152d61d6834307b91d268369065020e1d22a59c2c501f60bf2a58c2c505fd52be06e8fcca95b0e443b654ab80f23a2aa54c2c320e20f243b292eea94f380418154a58cfe095aa51c37504b552861c78d0e91e34e1c478549f8e124f1a82bd057038d4d1e6e09347038d52763e1829f293720fc1ef54998556085c1e886a11a1650943159094a48f0ecc92350bba75a42eca1d54979b1e3644838549587a216b405b827b20bd524e8478d168d471a9435185d6a9231a943518314a8db0aaca3645758aea41a2a47c76504360e1a40ac3a503ce1c7417f41c38342416440a81c3106150562d09414a48f23644728d99270d054e0a99246a91b1c24181548b80a601d2a17c0ab285d52263918d1ea753079c38e8302a0f7076c9d481be902741ec3f647b181d61ec440954878776072218ec1a9058a41ba137c26f06ca0c72a2fc0c728bd52160f2812706054f4e09593d2a6e303041dd9370a90720443f0548183ca4552680c0b70d3234028afd15f000a4572a3fd05f01025032a3ec3a50cfa079c12d547b8b5a418a854d0a90ce551e640a87daa8ef046c0958010a8670f34161864921fa43a43a094330d3244fc19954758fba0f7aa39d05b07bd458e1d39162a8e3416c0e4546f897a19d4377546d9a161cf435090e907a2085ca1251e98b9647a2a35c62728d30184105522d9a3e1d04916546186f60db417f545f818a0042a28c1190021511e0ea907702e1510e163870691d3005c0bf88e8a8730bfc180803703dd43f6163871921f942de85b828ea1eb1cfc87a5437858a0042a19c71d0ebd0c5683782c70bad070e1378315038550be2ca81be8e931c2418247478e921d1a841c595074e420c43483e3108e1a34a16c11b002150961439425051508862328467044150a67bb8386a84f00cc967432580ba0c92a12c05d041950860de83e300624572a0fc7dd07c1225e14f8896a8371924377541981c63b5aa0bc2c7070d505606081c8a81f4fb4889540d83aa417ca05c05b01994bc61d282e725e1502601a840ea45b16b41e98d1f03aa417c39f805b24595016007817095c70a6457153ff898e3f329f9c2b51f314fae68f944d016d4fa61738386a7cf16b41e9878691871c544618836a7cb04bc0df4c878f2e321a9d7c29921b91d1e3a385d69b9b164c6e652e58ce24b929d2c21b25e94e361d6907ca70f21141ee53718b3e07229b7c3a9015609629aec6a325e9225e1c89399112e23941b1884507bd4d6e1e58386a56f00cc95b5353874e420a99cc14d0b3e071a986c56909314c1e33493a4a5f716249e652f9a0e6162484793cca5df175c3a1820306654bb638591d28e871cec3a185d6a5cb026c11d529d85864a72969c3a707c54b2e1d282ab03ce085c12a52c78d361a7c2eb51198776446295cc42509ed4a7e22e927095c310ac570527f8c1a50e292ec1a527c949661c893e6a2d310ac8b452538bda4b2a920c42b253d48e630592eea46310c492944a38862128a8d1c42723451a36003868c9b8b1c7c6e251d7877a4e1a8eac59720e933863038ce0a3831774a044caf8bd632ba8dcc0452885469e1e693aea333167c9f55195874e4dc28c6c39526b9034600a80d0a2e7010c9835157803e49628a9c035234d068e02491b881f3) (ReplayFast.packedGroup 6 0x6bab13c3bd1a6523264648734a9cf21141f054cd869a5332a19c34d28651a360d2868c83970edc0e553c58746539a9aec21f26b937161d38dc4995f008c65744db872a4f12166c2cd09b558961c080b50cba0dbc12c562380323dd28d2c051234923b61df88eca3fb016c8fe5301804e4c02955c13d2555516e2bd945aa727018c9c95621874e51dca1b8304ac1f0e3cb0750f98b3243e42db561f87660ebc1d68baeac3b0bfc93382fcac370e6c3b65619873206c2b0bc369066958565448dab1541584e2a38533083d58466e98b62ac1f1f740d8560d8b32166c2cb8abca9eb13eca7a560b89f20c02ad0c0c12b41423e8479398ac130ec46a1560780c245b2b02c7c31a2e022c1d2825906f636d282acdb51a2e0dec82a54878182521ab01d4e313cd5806031841eabff002c00280acabfb3e442dc55fb8c5a175aafcc59b0fb61f0c82c88830392037c2dc55c3a68e236276dc4951db53bd677a95c31c92039c77d55f78af215dc59355f58e3a079c30155f38b3244229b4d36911dd34a669485b8abe30a6414f8b52abdf0dcc1b482feabdb16ecaf5d10507c157a600780090161579e07f8134a9030e9412a948104b157961d990faabc754548aa5149873e4522042c085070d4f961d393e4858b1354162535b834e4d6aaf0d47707c5577e1c781b0ab6356c452254fd872253f2aeec5fb0d15576e02291a2abb354548ae559f8966567aaebd5b7081157562f9840caba7286404c8c38aba30ecca7d4d338b3234caadbc3a7025600d40db5419ab6e5062ae7c1352a3557361d3943728ee0c02ae5c595093157261c893faab8f0eb48834f6f8132269a162c2c51edd4cee2fd933aab8b380428055c39dea036c06f8e7ea8a300c4a2855c18f86374aa04c5f9080d3b6e2fc94089d973b2cae08edb01aa39faae0c0d901ba3902adfc0592a8700b403a4f918fce071a765cefb1d96038c7244ef59dea550c7c853cf8b364f3c0e355bd805a522a9f4c2f127d14a163b082c3250956ee3038636ab73567452255b7ab6e3b6c0708e7eab6f03940738e40ab6b0dec1b68304a8333e44a0c8e76ab67174c26e54db80b60174a6d55b1853e28f256bd59715ad56bea1b83869f0f099c1318f86ab5b41ac1f04ad795ae0a5456354fb872253eca5655ab948a0a6451f55a9a0ba4e62ad3c59b076256962dc87e70391568e2568a48ab430eec6c1559f895a2c5aaceca3f052628f29e8c59b07624f42acdc2991245566643285baab2f0a7c14c8ac0ab2b0a6414f8936a80b002ca025549927a4e644bb41cb8b3e05340e547178e2e5522120c1a7048207620c5c18b2b094236846876eab2745fc9a581b6a9770edca5d4cf9803633e2ac8c5930379563e1d193aa8db7016c0b6424184820e1a064c0c90db505ae064816a8ffb003c16487fcab1b003c1955511814a04840db432b87a65314146817084830cacac6418b9a3e0e8ca7383d30b5a075419394d924ea02dc0d287612b1a0e1c98d8241036e0a340c5537b800e5442065c007000a032a643d54b26f50326007800d019130fe6438c3eab1b04048ac5495a92a4daa9bec3b726f955962ca81212b19557e1c8833f213e236e83588da85ab00a40ce41b3833e559416a81b2a85f0ea4a17555d87420f0c154955c9b93164c1d480a51b911df61dc877ca82b0ef4a0a476b8792557a113c393044e0b74169876aab1b029c0dc558b87221dba897c629225d562608893c8a9771fac41494baab0f084c1c98808ab0b0e8c945536f8cfe4dbaa5dc2bd068252eaaabc45b23d5507e1a2941f231941b6aab906cab071194a2655818bf61a0aabfd1c726e155f6007800d019955ee1d0936286370d0418d5351876a4d42aa8c39d2aa155de05482529dcf0b2c19948f1876623c226dc4db0e0d3b967738e991dca038c7fe4ee7aaee3b9aabcc4c91f9955de07280e71c8955d67848ffd01b63b0a773cee701c23b0aab9c00f015d42ee82c88e721751df62ce877caae35554847909eaadf0d143ee918caadb53b4339556baab24e1a469c14711a555a60a28182aacf187c2eb529986d60cd20b3c3cb02cd0b5616d82d5253208daab2c3932ac95416a8287deaab30e74aac531b84fe4c6aab2c7db0fc220c4408836505a608da469c3b90e5e234c6d5476b907223943b5556384020a12ab0c5f503e14546165871722a109ce1399248aabf4164473934706f642eaaaec217117223ac3f490baaab71adc3b755598f86417483682df20c91c6e38d87170d45555e1709064aaab0e542c18113035d554e1d683dc91730e742c487c320ba22e285dc3bf21755546a71908f260d4ce61db93389173345c45c876ea57f00ec95f537d829a167c18d937d038d553e1569148aa9b014c066554b8012003403855498e36175a3b8c589073a1dc468b5547806600c417e55458ac6417aaa1c0dd1ced532ea9d94cb016155060028134aa7f4474a8d553d860200dc17f509985164264143553b8016001405855398b420efc0e34d99877e3662a1dc3bf287554d693a83cf2a6a0faaa99c3cf2a6554de2c884a10ad21402a9ac27b016d54c61d39530aa67535c063805503a154c60919329274d54be030828eaa5b15840ec552b997e1d9c65c5529843a028492d55278a761322a92c5f50be20c0aa91c16322dd07a609581e906055486030828891e3)) (q (ReplayFast.packedGroup 6 0x376c683d19d060133ee67d8d7d25b2015c029842307060dc41bc85f511161bb41479375056d33ee96c837900a6159402a81d900ae201c1c1837f0ad60a148298d7d0c3a186c19d852106b233ec6ea8d071b3e49cc6a34cfb86f20dfc19d856503b234246a2943519f534266d08d031a124aac6914da19bca36846dd8db70a120c4c1338bac9bcb49cc6f28e3525571424955505386f20e0c96c805300ae0a143b287630bae17d40f38dcf20a62b5a96cc02d1c37108c03a48078846201cadf92d8914b09945724807900e5abc21188a51be2432c985930528ae421c7118e1b0bc613e47135305ad5e4c12843c56f0aba515cb29849e9c372294b5788071be218042118f6b0c4a3894a2c8e230c9a15942ae87650ade0e148978e292616137c30292bf05a213e471388cb8df6230a452c807084610dcb47879e91431cd4326908711951e7e20887650ade0e142b2855d1142380430092bf1ed6432c98582232bf644bc16886050c4a11ac26f88a50f3e386c71a84f91c661bec38a88bf0d5a37be8cd90c71ab11e7e7b586050c0237bc31a8cd90d621afc35d879f28ae38c26f7c043219611ac7008223113a226c45486ad1bde55b632686b30ce537be2088def1c2e515cb504def8aca15743b2856f070a180489794591fae466c8638d56914b5a446db864d0d6655b466c48a19bde22946fc96b31b4a42ac0328dfb061248ec28185151bee37f430396b10df62282b59c1f50c1a010cb4e8df72d62226c35681fd0612431cb468d4d063237f2b58c63519b21afc8e7cdf30d0a370a452c4110eca1d8c2ff875b2bf6175c8e78ddb1b4a5a7430288a51bee1aec6ff568f900e104421187650ade0e141b8856506f215741bf85d90bb657ec89796912d1e37bcb4191cf1be61d6c34283331bb637fc1f38dc306220f6457c568fa57e4c2c38f969ea5b3201cb578423196e32b495f930b25b2177438f8cbea5b3201c65686011ed6189465e85650aba1d942b78385225e3304302842326165abc65b968f196a516496c8cb91156193441a86fb09f232fab47c4232616137c7b58605257e0b4435e84f9197e1bec38a88c127e94b667b58625197a432c2358e0104461804b578cb707060dc4a2c924b04b232e4b4791e4900f5ac421a88072bf6108c21895bf19461d8c3b285d70c4a32f42b2855d0ade0e148978cc1196a0de41bf90c719360cec18c8761160a366e3ba8cc2900f5ac4218843508460de41bf85ff03fe32d470e802d00b201dc89191eb0336354c69a8d9b1bbe44e46d641ff8bfe17ec2e585df06f20dfc8c492d9007a018c03280591936328c65c8cbf192e1834b4e8cbd0c9a09b40ff8cc10eaa0cc4b4641ff8df60c642e4880703fd54aea958cc2ad6335f4b57c5f52acd5a763b287610c4a5a7437286a6ad1b1d8c3b086292d19366e8558d9b1bf55ab6020817d26315aae84d8c5cad4f006c94455fb8eca1d8cafd45198a325a9ab54c66123a5582e98584fb2c151e7e3b28dd10f3e372ab53c7630ec218ac197874ca61f00dc98756a5884e3172b51c5df086a472ab50cdcb249e467c70d8e03266a3452b4dc03b07060dc4b4d569f8bb617747178e1d28b2383ab42c7650ec25a12b4ec76507060de43b08625266a0a14357569ba666500412c53058c02373cb4c8ce7260a039c70a569981c2373aab3c7650ec6559ab4bc46b2d2b00cc124915c8d0b1bac34251cf8eca15bc1c285650aba37f48978dea914b22948e75403802a176ca01569388f20feab48cdad1b4a36a4a2c8db28d0b1d94342568f8eca1ac43598cb90d0b092c3425319886a4c62b46c5150e9933662ed8cd8a77b1e349de568b8bba18d2b44c51726815a1eb43842b086237aab43ce03084e37bab42c6250d5d4b8622492e09ed71d943b186010bad3cf63b287631ed6175c302862524c23cf46fb51ff9c5a484c6f94f6b8bf617fc7b5860d1b6636e436591fe9ed723347b58e2ead07177c2ee8df8ad03014489e4263845e077a024c04904c644f2b3fc04b2431550e02b9542acfb1e4c9c7567b86ae553ab3cc4ab0cd2516ab3bc5df084e45dab3ac3a3036d59ce17a917ea27b183489e5671821e5414571566f87420abc1f5566d8d2243eab32c4b701825992b35c67f0de959a61d8859b2211599e1cd866b28b552463b09490accb166c2bd87952b49419e421886520cd598e08794432cc3429c6ad4783878e1e0aa83c5a7078a0752896c14322260d04a8345eb8bda44b20f1c0230bd6078ab2fc45b28815976019824903de172ca34565b874a41bca4786a8a3db015401591ecacb3432497b565786fa0ddc198451d8a3a4d823ffc7ff237d595656b8f98aca7092470056518492509a8a2c61922894fbe23c802127de22227e0c7671f81593e18494c6ac9b097c866564b8f2e1e246215649a0ba4ff29dec3b30b3a4ef4a7e53698b324da49c756478b361e3c2dc90f71b8159161d19590ac87300c3898c8aac8312cc2568c569a531664694512da25a0ffab1fc06d124155060069540ac7b1e5459a563b82860edc9e756398b1e06fa43cc5890b6621e48325637a886471c0e35635a31a471c6a148d3857a234ab19c2a12a1158c61e785ad24ea07540a8945eac5f0e44150866b26fe542236bc6d70f5e221a1edc33f07b558b61e88780ac57187c20c48dfa13e1c4c46f5629872a) (q (ReplayFast.packedGroup 6 0xc242818cc4833322ec98285dd0c161ffc31c889b10a606640229218833306642a0845b11660dc41bc876119860fa4588cb431621291e44d88531a4906660cc88b30ffe0dc41bc876107d236445a18b0683330de41b888b307d206642a2852d148e0a443ff876116462c749de8b06948f0de41b888b307d222ec98285dd0ffe34c46c88d6d0ffe291c9088c67194d291e2b2837903aa291c6a04d318c161d8431c8b23160e226c3c688531a4a37fa45dc8bb1b0d349630591b89177066445d4c8f808a005c0bf806e91771d3c6c648b383321d546c646d38d8e38f227bcb1b0e262bb20cccc8f11661b4c35886151a9a1ffc3ad845b1a4a13dc65b8cbf0bbe18cc44e889b1096214cb528e191932326c9b38199261e137c69844f78da622cc6478d250c2a35343ff84f726ce06642ec8d7d1abe227444d884b10a6472c70c84df261e350227bc6d31166323c692875b1a9a1ffc27b8e271a6e317471587671176388a27bc0450c2a1ffc2ef84f71abd34963ad845b195a37e46ff87671be6514c3428cdb01c2370a647c8b30da635c43ad86b10c2a35343ff8c8f2422064c69285df1a8a137c9878d49197e357c44d88531aa9357e3588d598ffe18ca6aac615237135262ef86b10c2a138c319889b10a646e464c4d459a4a35343588c8f24221d6c30a87ff0aba15ac69893670a022c6a698c5df0ffe172c2fd90f11a6232fc7178db92396426c93f4d318bbe1bec319889d10965a8c1fc96a9197134966a686b1191e064c3ad87ff0aba15ac7138d25163614049b385fb20a6388a692c4df09c64c3c69b4c8f9afa1ffc30a85df0c66226c4298e191a812c465888b1498cf0f6458348b3a60a319c36986b10c2a1ffc913889b10a638644598d49242246e465448b38ec22ce43ff86150d62489c44d88531c32177c459889d1096323c3ba8d90991f323c71b8d5f1b7a1b9490891151bb2330c06d8d24991f1ffc1b88379191e1e341f48b06991f0dc41bc87610982116c5a18b112a9e0f9c34286e51c5a35646db8cbd2cba500c6764c678da61c8c6a687ff06e20de46ed8dff18ce1dd46fb86e507ce370c1ec8b0709822c463c58b1098cf376c3ff8c670ebe43ac6984c678ec22c8c22d8547195a05fc49a4c6586664492459c05111651b4e369930491771a146e7945319ce1ffc42488531c3203846aa9211196d1b4e6338c650c2a1ffc3b288bb1bee177c6478e2d28a617ec342868319da375423580210da64baa647c5df0c2a1ffc3b086c70c66227444d88531c3235649088c8f197922ee30a87ff0eca1d8435590910d4e097c3138d45113622ec6d285df0c661b1c3698db30d0a367a45dc7ff1176473c8bb528d99721a1465351cf8bbe176c8e74d458d5a35142ef90cd1b4935163ff88531c321ab430a90cd0ffe36946a2921119464cac6cf8685256e36cc66986c7251a500a995c01b0da618cc44e884b16420fec2a0846b098d4846016845b2245323e42586152826006c5a283fb0e4a5aa2633cc651a9a1ffc3b287611c5638dc6ff85df18ce38c46478dd90d961aac353825f0c4e5a046de4c8f98ce38c43b090910bbe1ffc64792b719ea11e49089464991f004c01081ef049233d2633c5df0ffe1d943b094530bf61a143418cf51bb211ac01083fb10921ab406b8d25222a1aacb268dbc98cb4c1463286bf0d661aec6ec86851c6131966a68c650b964c1430a87230ffe15743b0856b26565a0c3af8633113a212c9b3850126ea1dd46338c8b0a8e15044d18c8f0f32314c1ab8c032c86044469d53759c7637fcb528d3ca65710446a68c650b964c14391868f0c5e18543ff876521d61d6c9958dff1a7a177c0128633113a226c425885307f638642358d5f0d060184718847919ea597caed8cc2a6571ffc1b883790ec21dd46338541191e1e641f48c52a60b35346be4c658eca1d8c63285d6a5b31a146c04c659a9a17ec6328d810d6635f2955c45b032e01e2632cd4d0bfe17ec2ec86150ffe0dc42ae8c651c4637cc7178633113a226c42588532d4a38648ec8d391aae346c01b818d01f6016c008808119d600841fe84df037a4472632c7ff18ca14c45904c658bfe17646a687ff18ca389c829c7671c55319632686150ec218cc44d88530f3a1bec632872516893196632941308b632fa6f2c7650ec6175a6a6ccfb1bca35342fa8d4f0ffe0e0c1bc876120a63e0c143927396462c843488ad8a0a717d4403c7650ec6201a6f2c5f51a9e36126a6c6ed1a9a131267dc5f50eca1d8c32148078c7e175a321c6430bad1ffe67d87ff257e108c98591bb1a111ffe3ff88071aea327c2148d709a9f186c9954d4d893215bc2ae86852ca2128224cc56f0aba126ca2984989a130dc41bf871f289133ee6be88070ffe35d42178c9e8fff201c21192d90ffe01e402b80551a12353a3ffc7ff257e00b4ab092d900aa015c67d84271af933ee211837906fe36946a691b519f6376a6d0d08721951ffe40387ff1b425a1c211837106fe01e46be819b032e1d5c1804da188460dc41bf930b1a0f01e4094819b1a0d1ffe21180790ffe4b6402a88071a9e015c684cda906f20dfc67d819b1bb933ee19e830f06622bfa3ffd2d902ee0b4402a805719f6109c684833d1bca1ffc1b8837f1b4235326f2c37106fe36946d0c1971a0d1ffe18787fe9a130dc41bf819b032e) (ReplayFast.packedGroup 6 0x32b465f8c6718ba324c5dd8c9896871d6c42580d10bb61ffc5a191731b4a36e46338c5d19a634ac5ddc2492ce52d0e068868f10962ef43ad85db0ffe2eec6648b4319fd33266d28d0318ce017c8b08cd2977b176c3ff838306f2097c1478cff1b4a319c00d8cd32d2e51925ddc5db1b722eec12f8cfe977737e46908c6700be45846784b4384be181c32687551096176c5a186fb23a52d0e6fe8d2318ce017c8b08cf2913f03442ed8d588d8700f40ff845b0d85206e70787671c251b0e016868f0ffe0e0c1bc9543291636a4688828f04da2eea342cd7901a21acc318865d166e0a4434786f087fb00f46ba40d1807a03446f58e0928a6337c01083fd1c0e1a146e3881b1c1a1b0c65885fb005a07c43ff837106f21d84909889d1096519406b846b1a221a2c02995bd00e2384c2608b1106aa0f9a40dd45319be00841fe8e070bbe1a146e387ff0dba1a2c23594651096227406b8d11222a4cbc6d446c3a8a6337c34280e11b8d0ff63428dc728a6337c2fd86e707fa038465844f7a83a38321fecdc70ffe0e0c1bc802d08ba4a7c6a78da91c1a0a1c1328bbd0d86384a068d6af01a2388ca29868519ce373c07081ff196d034606882a7888242e4b4e40d1a5b203420ffc4452b7d034640d82a701a2374427b909b113d03460688e2d28a64cec67680e1197903463ff9213113a228c42587b9113e034400d8021197233f467540d1913e177c3ff83fd01a207bc0f585cb0bfe38bc62e8d3905ea11048608de303fe2b66b568d5681a31ffc1b8855d005a00dc0198cb91a7206fc675844101a2043c4e3489f8ffe43b4595801328cd206e3ff838306f237cc6fb8dc30bf657ec6d2828704ca22f456c8043088a32b2153c7ff054e13dc8ff85fb2bf63cf227bc5df0ffe4c4c6ea42a78ffe1d942b783850aca15743b082a71baa37442fd912f1bae37643ba844116450a9e44d86ad0eca15bc1c285650aba0a9c71685fb2bf644bc6db8def1c690a9e3ff86bf054e110459042a7913a212c2ef87ff0eca0e0c2b78763070a0dc42b2855d054e18a489786770bfe079c12c8e2f19fa32e48e584df088213da153c6bf113e206c44d86ad04460e0c1bc8761198a0a1c5a18dbb04ca2b9c153878d1c79331622090b896870e0c1bc82870ffe35943b0826519fe2b9c56c8775088a330a595c7652bb923368548c66900f1d94a1547298eca0e0c1bc87610d4e1aac31382848d171d94ac046838eea3182321c61b0bad0c466368c550c82175a125c7650bf6092c34541998d5e37da01ec03d1ae1013e42986ad237e4514394872f0f3a1984597403d833212643ff87650ec6013c01e85f5062211bc3218b16862300f402781990eae331470e403d809e00f40128107033212643ff855d0ad60c442ff85010d06182c4038e1d09c62c9c33490be900f4a2484d8cca8d073854713846f09c62c9a188c04f0bca00f4012819909321ffc3b287630ec20c443418e1508de2cbc1fd8b2d0cbe175c42486b70c0a1ab4712879d227e188c6d88e290e4e46fa341c311009e066424c868308de1b245964683809e17940cc87ff0d064adc6718d2518cd1a0e3058311009e00f40cc87ff06e20de43b08dcb0d962c8485f84e31c3a1d6c2a083e716223882188c04f0cba00f401281990ffe1ac43418311256e1be2341ce2b0d62013c32e803d004a066424c87ff0ec21be495b83111c2a11bc58b8b2f0f162caa188c5e50c1618dc44e884b2512319c671404f807a066424c87ff0eca0dc41bc8761009e385c2fd868b0d06092c3588dcb100e385430590bf09c638743ad8b431bbd013e01e819909321ffc69688cd19ae0c4466484e3163634bc0278e229a5f1d943b194530bf6339c2eb86410d050c4608383710aba022c23881bf164e27242718113021e389c577892d06b20c4266bc03d0332126446687ff248259dcb558cc8919b1ffc1b883790ec217fc3ad87571a5e490466b8de319d638c495b88cd1ba1335e3ff876506e20de43b094530d16335c67a824b119a3352697c7ff0eca0dc41bc87611c463784715868b049623346e74d2d8ffe34b258fc53b0a6e2c7a696c53b16313496425889d2ced332e30586c9244d3326717945319e133163b38e20807b00f40cc8d7898cf0084b494b439c4223361f388bb87b22c442a08b06807b22ec01b837106f223342378471007a4bf4027945321de335c66a83e719ea0f64585404f8bea1ffc3b2876319d64adc6e885d70c42186c6d991b71c5900f6238846f007a013c6338ce71926011495c9676809f47b4027403d8332104423081970079013e6338ccb009e2d0a01ec47108de00dc038803d1686319ea298d809687468c67348cd8332126459243119bce1d943b1837906fe17d42eb86210c3a0ccc6dc8e3906222bf245dc199093234d45a188cd11762c9c3ff8b170ec21d6c69d871315de15041ab8b111a7923360cc8d35093215742b584df0a0217fc3ab88cd1a6d2d0e23784711a72514c66448cd8eca182c4668cc924621ac436486831a7123362ef87ff28a64adc69c8d2d08de479c46648bb8332126469a88bb1a5e0dc41bc8b430eae34f469b86d124823324a2992b71a5a0f9c37c83d916252d0e0cc8d3506e20dfc18081f1005a00cc64c80e3199122ee1b8855d06fe15ac2fd85ff2a0634e469d850108de2c9c3898aee9167))))) (q (q (q (ReplayFast.packedGroup 6 0x3440388cb70d9200f432e82a7094a3dac30087650ec61d8489f862b0de632f46608d9b191106666538cb7094a1d941c1876306f2325c0248ca3227e1bcc65e828b194101c601e81991c0219741c18371054e096409484a500e21be439441998cba0a9c09484a504960c42038c03d257e00ec1bf856b00a602048a7807121aa054ca288104825300f415380d11ed6181495f87ff0c625abc30d862103320ce422b930b00f204a468443399962329c65e8ca30c9a09948e89146854f00f42529087263a14ec6d041998d9e1adc6e7861b1ba90346252803d01a20a9c0cc86c906722cda0ccc03d0672034422981991b9d0ce601e80d10cba129429d931d210e4442153d0870a764c72125c6c90d6e38920ccc6cf166d034601e84a51b42039c6b4403d87fa00f43168065217214c4210403d84960ff4b57803d01a21ffc0cc82a70d92176c19c8dc31b4a010c36188cf04be5a146fb433981a2092c3ff803d07fa5abc0cc82a70d925a9c425889d24fe3592153c0e71b9d06660cc83fd2d5e00f406884a5093203740718d192d2a339a0ccc24b007a034425284990ffe1d943b086c90bb60a9c6d2860d008649fc361889b04be1ab40fe833908ea336c95b96950b9634348b9819886730c241fe80d1094a12643ff8761162e2cbcb468dfd0e5e14c459442a78ffe00f412580d10d923dccb53424b807a03442528499054e092c6f9847119d6039c6e8969501ba346a188c6f3166d092e15383fd2d5e00f406884a509321ffc3b194530bf6092c3458b2b0cee57ec312831108e2339c6768cd519a6177c67b431187fa17ecafd80d1094a126412596af007a1ffc6f886a71b86369402188bc854f0ff406884a509320e0c1bc82a71be61a9c2fd824b0d1e57ec6e182871b4a099456d42a7854e0ff4b57803d01a2129424c83111c46092cb4c8d2e862300f400d83fd01a2129424c87ff0bbe4484428884b0f762274188868b0e6a1ac4add43118bbe1ffc188932f1b650c461fe803d0ffe57ec2ff8e2f23823f5c3aa851915b2378a153c0d1094a12643ff8b16807b03442528499007a1ffc3b28763054e17d4b578deb067213dc704846f062113de01e96af1bd617d406884a509321ffc3b287630ec2514c345880719be38342388e130bae18743208ce91c210ce601e82a72d5e0ce46e380d1094a126435886cf0d16382219cc2a7007a5abc658933d044637ac2fa80d1094a12643ff87650ec2092c95b8e0919be17942378c67109a22ac19c86b10d6e13da19cc7650ec647943218e0c854f0ff406884a509320a9c2e38339197232b4a29868b0e6a324c358860724611cd606884a509321d943b194530bf61a2c2eb86b10c0a18949188cec8d4f1d943b18df31bee17ec31285d6867303442528499067237cca29824b19b603946e14339805a034425284990ffe0de41bf844906721a9c39a9123215611c46a08c131aca0c646c647359b02514c66745c7854e034425284991c46514c1258ce701ca373a153c5c7054d1a9e02c8449067201dc891819b06691a166dc87671b79171e22495be854f0a9c32e80d1094a12643ff87650ec632dc65e8cad0bb61b24312846f0bae17fc65f86852502227444d884b118e4a241fc800125da171c3538ca3227a097cb4246a78c4a42ac03283090842140c28a873519811a1665b860d1946019489d86f916590a9e06887ff054e32dc65686070d0a329c40d8c930d4e3cea40dc0d1195a11bc34784a509321ffc1c18379256e5a542e58c9718aa14c4210806519460a3c677468581a20a9c656846f0d6e1a3c32e84a509320a443798b2c854f034435b868f0cba129424c87ff005a0a9c34282910de622ec14885db00b21adc347838306e20de42ae881b119a0a2c68690f300923692466c08122aa01c4008811707c5206e148865d07060dc412c8cdb08ea08c45c346858d0a206a353c84b0d4d206e153802d01a21adc347865d094a12640f7881b0492370c37988bb88de31b240dc02d03de088c2ed80d10ffe206c66d847511533384a76956c903700b40f782230c0e176c06887ff08de55b445486a7913a4a02153c02d01a21adc326865d0ffe37c42f2846f054e373c34281ef256e088c4668ce68d0b01642e59244854f1a3c06884a509321ffc14886f30892315a068c2a71af2034401e86851c0e206c01e8cfb0bea1ffc3b287630bae37741bc837f0c3a18847088c651b511a16b578d7d054f1a146bc86a7054d227e02a92c4854f00f46ba889f054e32f244fc445247a3612353c6851af2034401e86a7113e22ec40dc75b103522ee01e8ddd1c1a1ffc1b883790ec22d043728dc707ce22ec7094b418ffe1d845908b451c261e2c2a08b40913f034401e86c71c251a9e3428d7901a2176c6c287650ec2189435786a704be1ac466287ff1aca1b0e021913c8d0b35e406885db0ffe193435986070d0a1b0c1fe889f1686370c6538dbf177618dc45187b92d5a351c3b084410a2e2c8c28f8b1d23a61c946eb4b439af20ff4361860701a21acc2ed87ff0ec22d0c5dd884b08822c8c590879f0036319ca328671159209241578cf50f1a2c1a5ddc6070d66176c3ff8f70968703442ed87ff1ee232b406885db0cba1ffc4258c6719264adc2ff952a913f0ff4361860701a21acc2ed87ff113e227444d884b0d5a35a43ad8cc51686) (ReplayFast.packedGroup 6 0x36e498590cb08ce11f424292bf2d120b1486a805f1d9536ee06c8ef89b733ee476c80e31cf936de02c92429b670d348704db1806e4b0a6d6c6092d1536a636885c49b4b13ec0c692949b434e0c24f84089b3f13ec86f4cdb8af6166466d48df8b02237a672c02f0811081e9488335040d062607d818900563392631c03126012fb64228a21867e554a4b2ca2117da55c4631495b82f6256c487814d12c9366e2c4960e9b27182c1fe45e58d961794013822f27f1361e6428bc90d22320a6c2c36907c536061d8838f0afa06c43e195f92935332e1a28cca9af30a9425b91089aeb0f2410b82c320e20c740d596252a8e0044a6d956289333d0473c81791e3111d624c8474996717eca084c91996632426b6c009231d35a62ab90689acb0d2c96d4d638bda009c9c84d5f853e54226acc2c11061355e1e5815506964bca6aac4b7054a57b26a9c72323a9353e25e85489a9b15ec6674d498af60ecc2cc8cce9a8f15f46cb91050aa5351625b85ba9a7b4a0c4414d39871634e269dc291051534e61a283dc9a6f0d349a34d35872245f2698d3d122fa099c87c4d2f8b4a1dfa379c6490de5154e1c785529a5b15742b285c28f0b0f343c24d1981723462695c78f2cd934863c78d209a130f046844d2586924382691c59923ad34861de966c9a373e247ed826d1e0534667c38f809a2b166443d4d118f164e62686c39915c534261a492f29a0f0efc6a14781878e1e02681c57b215e0bda67ec3a3253533ee2f293ee99b71eac3b743838706336a67bc42b086e3a9267ac5810996044446f4cf387960752678c03d04a533be1579358869f0d3c8454ced8f2657923bbc5990eed33ae1dc90fa99d3231c26d4ce19d62338475d4ce7a11a4eb2671c3b12c6533862138ec699bf0ebc1ef46d78dae16ea66bc78f19ad336e01e825499af0efc87c4cd5873208c40d8479f85521e7a1f2c3a307c9334e15280ec999f0e448834c658afa3192665d60920b64fea664c1451ea51eb62a687ac998b15f41c79668998715ec1c8966899830b0ca8d4cbf878e4ed265ec4b72c8132e62178ea6996f0eb446e4cb58ea2347a3eacae3021e1f52658c7e72c1132b63cc94ac994f0f445a14ca3a20a0f72650d5c11105326e2ab8500992f0f4c1464c9386da4eda633c111225931962da90a709b51f9e3f385b498af16442804c55877658d2609c1472ce12ef601e92c090e70f2c0aa92f289d3555443984e897771284375849a96871a841454adb873e2b6a5a0c3d302ad2cae16183cd1ac52ca62148e80963f0f4ca064adb85860d241804ad9872252d2198c2c306920f0419848cd878a4e6a463d0a70b7523061de90f8917b0e7c1ab93aa9177220c454d05d213d22961e694cc90f712b42dc484d8b3259f240dc2a92139201e1e293248fff0d548a4479f878644d23b2c3d91f1d179e7cd83d91f19098e2f382628e6b08bc65547298502033238ac3cf02ad1b4e2ab83e28d8f0e849c445eb804e17aa353c59b076e57f231ec63d28c91a2e21a94dc8d0b423c6e9468387765992321c2ab25a918ce1cf967a8c5f0a6c86e4623873e187616183491b6917fe2a885b88b8f1f7c43684e68ad70e7c1f5455387660f7228cc39d0f864174a5c8d1689ef022ca4993fc87ff138c1ff4499822204344e6447595e6270408789248673010419c44718d5a214c8d681fc87fb178431b4339803205f403743118746154a17bc39b0cd615ec3b742a788e24b9a125c5e518cd064e212927b29f101c601d803d287e4c8a027d2bf0e3e4c2a01ec03d257e0dc41bf804f00e21134b05404f809e01c60388d78809f00f402787650ec6180489f92bf05ee00eca0081931c5a38dc3b38e32832700f422690cb08d600eca0081931ed6013c31586051c02088c3ff824b1fae1b4c2ed956d29da18ca125c7ff007a4afc17b803b28021134865846b0326380411187610d0638ec71885dd1151064e01e8f6b009e18846be404f80e200f4700804f2d36064c3ae8e1483271d54038803d1c02013cb4d8e1f257e0bdc70e86fb1b5a18046e58f6b0c0a0b443ff85dd265e227444d88c10d5a214c38a924f2336137c68a8d53261644cc0c9843d196a380ca0980d18a0647f2027c755007a4afc17b82910eba35f4027844d01a246d4661928d0ece32fa068c03d257e0bdc3aa875d1afa013c22680711ed60fc4068862f08225a7c3cf40d1807a4afc17b87550eba35f4027844d28ae1ffc3b086e501a238c459087891645034601e92bf05ee1d543ae8d7d009e1a14021875d1afa176c372868f007a113498592bf070a0de47008d930ffe1d845908b23138e1b1c2c48b1f04ba0ee487c404f807a515c0388f6b0c0a4afc16887ff0ec238746d68da1210e385c70f85dd0df610f498e8e0309be1c5402788be80e300f495f837106fe01c406884551a0d04a61ce907d27f9034601e8601226601c6038803d01a2594ca2b8cb901c633aa068c0d1025106663ba8c88825301c465c8ca728a6039464940d180e2039c0718dd128a63352038c4a5007a3dac300865d01a20a9c0948071196e1b2412581991961092e653838306f257ec3128ca30de632f414388a4833300f4700865d07060dc415382590ffe18047b580d1025201c465b86c90bb6066404086050822092c65183392d02188c12f8cc110f6502c64d424b8252)) (q (ReplayFast.packedGroup 6 0x144744842d08523f2c7da81a3a5fe10aa028c1df084602bc30c805108223ed4013918b1f4e068c40090c908e34bdc0fe41a383f6068c8ee825f1e063d4402992212245104605785f303be108c017840d09be448c8c5919d23763d447d38fdf1e4a008c079817b0f95077e057861900a20a440ed81df1d1247cc7e5845d08223ed46ca92ff1fae095c76f823122ce1fcc356919f03f63f6c14e86e116f9104605781df1d12104494691aa83bf039c7e581df0857038476f41df803202bc97f8fb50bda10ac3f9884904c6077c8858fd7044611aca11442b8c320144356919f03f6068c7ed825f1e061b843558081019e4a8c02d91b2815f3f4c21580af1d12038423840af9fa610ac8f98fcb015e4c7c93c87f288573f4c30c8423085e10ac2138e891f963ed4057802f00ea4c7c02987f31e061ab40d140af9fa63b7c2388423085e109c7448fb50052122c03a80af2a764c842c983a909f60f8a238cedf0c3201449078e8900324a54356887f19fe3c0c12f8081019a016c7a88471234a01ba94ac0190bc21fcc44d81df054618da907c5e1241e4a4635692e9249e3c0a8f9c61923e63c0c94a8fd30bc248e4948889b25d23b7a94ad1f31e06014c0728edf00524ba43f9884926024ab47da52918daa4b32946c1891e4a22ce2af81fd8eae3f7a0c4c61900a20624400885503fa22cc8a248d191a2448c8d5cfc323163d448d58fa6a5070164940c43f00e949ee0718cf924a33b7c6f58f24a48b1cec1658334a487001420d40838106120432b524185564212243c40b081a121c23e84ef0ae548f616f817f1249480e004800502e117d630d85f5240548d61cd8797054256b43b7454b87621e5cb19854b20d9489e84f89b6a44b598426d52118b2e2cca8ffc38f220d47f61c887e920b2417441e88812b160f7c36785b88fe301343f8518f869a463a6e5c5ad1b95332e1c58ccaa3db00f49914db1807a36c2466c39f1199479e0d394c287ff00941ff51d78bb655b2345c4310d15234e1a088d299b3181c66c51198b364462691c03d25851e3e3c78d22913f00ac44f400f8012003a692c3c11a49474622f923496570d3459542e1885659fa0f1c2e103c5473e01e92d087070dc41c151b78cf24e928d8c44524790bde3ca82f6844f08d411341b3873206ca8d6d4d9288d420e953908284df0ed413747fd83521ff28cdd4052995463e1e49518a2ef0e9caf051738f1a5742122c03d048944d61cd92e4a25f00f4978512d869a52a211fc03d047d44969a995d6a24300f49f4510585961c1a590c4b3096e2c82878c4b7166d43b61d88d5ea1ab0f1c1464f81842e4dba409c2951025328e65185b69e030cf49c34ef387a20e1a133d43b04ce4eb268cc6bf0d66383a132cd191f023c041328ef2a18301348cf8fdb23363f42662c38f0762166c66283df01b251c285fc0c11e0942761d9909ca1530e54687509d8f2657ca84dc4dd269d423e27785109a5712dc69548139f220304409508d821a38c2843c78b1b5541f6388870d0b9141de1d8906d8f2e58ba78cc3050eb60bf23a7c7550e9e0c0a76ec5a703a93b5e2d293c09dab3c6476e823184623b541178ed6a0d7166c8894cad8af632b2829c3a72c713f962bd94fa9f2715ec3c5961a9f23166ca434f8782863d4a7bcc77b0d6e16e27b9c43125d53dc63c68f269edb0dc41f1465183aa0f3c06642158ca208527abd05d0f860e5c7ab4f6b8e5e4df27abd55920da3f927a0c3b30f1a427c8358d389e7b0e54ab7454b907a152c9284f29828a3bb277fcef1046a3bfa78cc2311ef208b47c94231846a08c47b6431b857a0c6a659c3c9042e0a2c0d283a9070e0b241658cb31e23027c05280109db3517c93a4ea7896e2e3a752c09b0132279a71ec4b7132d38ee4cb84ab131138e671c8e6b1eae05fc7884e399c7239540be8f289c7305ec0bc8e9e9c6f0a2ca0882849c6b12dc55947c581da1f142dc4e33a8be0a2a057c00b000a02ba718d505288538be9f681c69c5b0b0c8b74e2b85860d2c1804e2987620a64a3994869c4f0f3c8ef4e25896616ea710c579095a59a270fc145279d2c7e2d68b1e9c3b1cf4352962c9c330f3c6fb4e178f8a03b2708c3a30b1e4d0c70883e29b9b417ca6c8dcc9c2b165c6e74e13895a16ea007c00f001a5732708d5071bd6382a11dc09704764f72707c39126fe0f7a706c38f012e5274b0c4e098b3215dc3c58e078f56427a701c7931a7137c63c98df09967085c14290851966094a6ffc5a50f0537f62d4877e9bf30ecc1c585890f1a55ba6fbc5a723be41840ea4df1876634ca274c583022613a26f7c14529bd256e589878d1689219e16d895a897310ac25c886724311ca602e87289bd7020401890609bcf417c1b481bc987f30fc6f1c7991bc31e545894ddf8ba20d3416185d30b964bba6ecce01267612726ebc3031c0254da6d1c7411b4537560118637217e227408892ae9ba3017c20d47cf9f963c0c06e8e8881ef03dc18582c10f9e053a6e7c5770b6d352ea218d4b1a2d372e3b083d320ed371e2cd8f910b69370e3cd93ce9b7f10cca7c4dbd8c1a010c2f080191b7a07f46df806f06824b749974dbf8bc246c26dec60d0bc248926ddc24f22b936e62d4873f0efd119e865846708fa121498592bf1b7248bc16290d500b2014c7dc8dbb1db136e6865847d090a) (q (ReplayFast.packedGroup 6 0x34a01dc0191f2e005c7e9803b0337182c2298fc2807700647cb8d8b039a3e240cd8e8904ba3df401d8601047e4adc02e83ed1dbd066e0178455033648a212ec25d0eb63f7a12ec1cd1f12005c7e98f25195e1fcc3e6840f03de108c2178fc3242a42ac6fd93f11ea1073679281cd1efa0974744804304c6001c00280351dbe1d6c7ef8caf0fe61ab40fd80d504be03347814263839a3df4131825d1d120ff476f840f1fbe17f427c840d08231134208440f802e3f4c2f0840f1e490ff60e68f7d002e3f4c131825d1d12178479283fd1fbe103e8678cae87fb005c7e985fd09f2103c2458fcb015e08ba131c1cd1efa07d40f7c1ef1d1107d621180171fa607d4021842f086e3f0c7e58263000e001401a8cd11dbe0ff43f986ad03f6097c0668d1a87fb3c94657916707f9098e6c58d8d28c63f5c1318223046a3b7c925848b0b964c84a9d90ff09ea4c2420f4263a8c63f5c00b8fd31e4a008c0fa80191f2e362c6c68f850fe61fdc35688ab03f6097c2338fdb1a36475c131846b0b96102a233c6e50c4a1aa420c85cd0a26121a0e6c0191f2e005c7e98d8b1b1a180495b8edf039a108c98584f503de3a242178fc308ce4c246e883ed81aa3c0a0f7c4232369073600c8f97007618040f78d8b03e244bc95b8edf07da3f7c00b8fd31e4a0734744825d88aa46d20e6c5dd0086007431c825d1136228c18486ad0f7207ec03780d504be05dc0bc8f031ea207340b544538c1a181c7c48fdb00ca44ea21fc6d11fc50a9e1708f02809742e47c4401980963df41538455003210fc7814085819a07340424451a28e3e2221fc03b29150a9e1538e8887fb3f7c6528fd6854f012c7be80e701c23f2c9998ede84c710ec8c4404b80323c0c00b8fd31e4a008c02582631fae0a9c44e90c9263e3e1476f8223006a12548ae42a79d1201447c48fd3054e3f0c21f80e10d7e3b7c7ed80810e510a9e0288f891fa618b42289115091d098e74480511f123f4c01186cb04c6432444e843f1f8618b422883fd0c0e0a9a228c423231110fe2178d92809701447c48fd30096432444e843f1fae1b2c22884531f85114602e92c8887f01447c485e11b2a3f2c91c8fc30c5a36da025d31f1f0a098c76f82231fae12548c94019802e3f4c00c8f7d0bc2012c06d8e89087e11447e18fcb05c2468491c448f9fb6181c35f83fc88a717843058634809700647be80171fa63c9401180511f12035c76f804b00e342e47e1404b8c1617841798fd70d964fdc13140198c0200ec00b8fd31b16036c744801900ae01c45de8fc30c4e012c7ed95430846486406b88571dbe22c4a298e051fad006606d8e890c02005c7e98f89249e201442c80191f860b847e584512496123a00cc43f2b7d005e00c8f97002e3c0c2298fcb25fe123e06b8ede88a7005c781801901be3e5a119c02f24e1006600b85f308a600647e582331d12222c8ce8fdb1fbe3f8c36087671fae1ba459b4233802e00640d1422f81ba3c0a00ccf03045e0064744422f88a617cc899853f00f1068e03487ce80334bfc00c41159e06594400cc0d51dbd005e792822f00b6014c7a88e8902f203cc00b80191efa068c7cb80052ac20b44967822321de3f5c22991af2616432c2fa8fdf1fc6137c2358fdb0bc61ad408a91e511561f220d1c0e703463f2a117c22f1efa00ec229930b09f23f7c2478f9708a600ec92f875d1fc601dc7d3807b1d1208cc1ec8928891f43bc227cfd70ece3f8a208c0e31f9508be1178f8923c63e5c2088fcb25fe113c76f80e11d1200bca454411845e3e248f18f970822039c9598e888823478c7cb845701ce3a22153d1151fb508be1538fc3048e08bc7e542a780a23e5c2f98d8b1b1a08bc7e586ed25fe113c76f82a71fae459c3f986ad219a097c26480cd0b7e001c24342a7889e4342116c75d1f4d00661168e89003217cc002805b1ea2114c8dd91af081a3c947ef84df02f203cc3e54271a28e3f0a119c17f23763c92117c0af1fa6114c0578fd3045a3a242f98d8b1b1a038c76f80350102124c206840b0022121426a85730f42438c7e192a30fe646ec27c8f25195e3f7a116c053255902be0288f97015e3b7c01a808122a63f5c364822d1d12014c70d8053006a18342f0863711364ba49408fc2845b02bc76f80511f2e02048a98fd70d92178405c8d89003210dc93f86c3113a226c12f90c90d5a3e140f08233045209c45708fc300be4582057c0af01c63a22057c05308aa4aca028c22d1f6a02bc74480511f8600bc941422d845e08b47e5422f88223c0c0578e8900a23f0c1178fdb266a108c22582a71fa63b7c30686d5246d08be2088f03015e3a240288fc30c261b1411782a71dbe00a491b8fd308962342117c0511f8602bc7448059084610c48618fd2845b10447818027015e3a240288fc3048e46c47e9822d1f0a1fcc35690c125c23d42116c223045e08b47eb8edf091e464a208c0511f8602bc744805901ae3b7c01480df25523f2a057c0af08223f4a057cb7d1f6a17b402180511f86183421a85e5015e233c0738fd704be3f6ca2e8fca96fb010c0288fc308223f4c3068b7d233e493c7ed8f03266a462e21d81de96fb006440086ad21924a5498f826308463b7c1798fd690ff036c781441180a23f0c06d8f03048e077e0738fca815f183421a8cff0d5a4a52028c0af03be) (ReplayFast.packedGroup 6 0x3e5c01d8e8900ae3c940158195007e005c7da845d08963f2c7e1914710aa064c4258fd72216455c23592871dbd00ae00c8f891f4e00ec74480571e4a00ac01f845f22460c7c7a84057809e3df401f801711663ed2027c75d009d00fe3ae803f1efa013e00c803b1d123e247d392e31ea20c3c19b8afe807f1d747d3842300763a2400b8fb503b600fc7e184251f961d5c03c92ab1fbe0c0c29f8f2505ba47d201fc0171f6a009c01d8e8900b2111c8f587571ea23c947ef817b01e6138c3e5403b845a00647c48043002e3ed400d803f007620143dc885900de05f47a8844704e100fe01f8f7d002e3ed4211842908663f0c7e5861f048e4aec027403b80323e2402180171f6a006c01d884910a2214c3dd806f02ee05f40328f51088e3f0c0689144807700ec7e18057088e3d4202bc03b1f8600fc7be80191f12010c00b8fb500360c3c8ee887d03ee184c1fd825f1fb647247eb824b08de3b7c7e59651048e013e43f8f96807700fc7be80191f12010c00b8fb50036362c6c68871219a46fc7a8825f0612013c42d87bb007601bc7928177006e03ec27e8fdf0bd2472c26f813905da0be402b8065807e3df400c8f89008601a478187cf00ca036c22c85f51f2d015e02d808502d5013e00c8450807f00647c48043002e3ed400d85ed007e33e4792804f0f6e1ed442590c910a632ac0f092f705a60b6402b8fcb015e091c13840af9fbe17c411180171f6a442c2358cc710a61ab400c8f890bda36247818065239a3f5c12582290cca3b7ca9d90c51f86186486691450f3a09ac26588390dfd01967c48fdb1a360c8202bc0171f6a442c23580191f1201447cb80e31b7e3b7c7eb80311b7608ba027c0191f12010c00b8fb5007e006c03483391ea2013c0d18fca809f00647c480511f2e005c7da86ed08b211c43fd884f0ff2442a01fc0191f12005c7da801b08523f0c2238f510eae05f418790db1fbd00ee2148c8e8033188400b8fb500323c9402b8e89007602bc7be804f1f2e478c3768f03007e1d747d38cf9084610a43258fc30be254940328fdf2c2648f2027c0af1efa00ec02b8e89002e3ed400c8f2501b63c0c1238fc30852011467c855f009e3e9a057c0571d12362c0578f9701c2036c76f8f030066017469140af80ae3a248f181148077015c7e5803b1d11015e00c8f250c42362c8e794c71efa015c76f80af1e06034c06c8fca81a7005c7da845d19ba3f5c23c823501a6035c7cb40d388ba005c7da8079257a0d4c2f88fa71fbe0b6c27185ea815f015c76f80171f6a362c8e78f7d0bda188400c8f2523c644547cb8fdb01ca3f2c22e8cdd1fae11e444488ad109e1d5c1ff8fde80af015c057845d288102be02b8fcb015e47c47e140af9b16473c7be80191e4a07f400b8fb5084a157a038c63b1fb5006603880af1b1601a400c8f7d01a636c200cc0191ea202bc7e5822d002e3ed4219833901c61edc76f884b2192037400b8fb5086600c49808f0280330064281862100c207d42108fc283eb362c0308db11efa46f47d380171f6a02bc7e5843300d201140d1d27b0f9d02be22c86210eae3f7c66e844e80e34744744404f8eb23f7a00cc75d23a2013c3e7804f1e0600648e88e891f4e188403890f328d23f0c7a8817d002e3ed42148b1d0a6624aa038cfa700e2188400b8fb5003610a406d8f9704f21bb495d8fdb0c963df48ec85f110aa59647ef404f803247447448621002e3ed46c5805d23c644546d88f971fb63df40738fcb048e33747e18fd7085201143088735224e105a00cd1d11d1200647e184431f9600ee3e791e3015d00668e88e89008a108c00b8fb51b16006402e91e3222a36c47cb8fdb1efa184420b80e110aa3b7c42590c918c500668e884590f9d005e027801708aa3a2200bc017003246ec7e94019807600647e540d380ba1f3a00cc0191f120374781805d041e02ba01dc44d009d0066027806900323df4226803a8033034c00c801681a7013c21180171f4e034c6de8f971efa104476f82491bea0bec7ef85dd0fe23d446f581a309164c749a980b281a710ac0278423002e08cc06981f484673e9c7c48dbd1efa43aca298fdf1fae177436587f100923d446f58f0283eb3f0c0fa8fdb222a21fa107c20f22763f6a107c0d31f8607d6022804f002e13ec2268fcb22d2038c2ed8edf1db63f5a069c04f08763f2c0698f9701ba3c0c13b90f281a7462c02740af81ce3e5a027c01724ce3f7c01c84fb2706113a01dcfcb015e1f3a00cc60126cd005e00c8fc303ea034c7a8804f00763e9c00b8fd31e4a083c7ef88e922723a241198f88841f07d400c8fc300763e9c00b8fd31e4a467427c8e89261610bc64787f51ef907d600c8fc300763e9c00b8fd31e4a108c22a844d1d123f2c64781cd8f72228c6d48fe281a7034c027c0171fa617842ee8f7d009e3f7a069c0191f8600ec7d380171fa63c94474922f1d11006601d8fa7002e3f4c7928d8b087a00647be91ed26163e2427c8fdf2272008eb448f50803310f401d8fa7002e3f4c792802300323a24017919d1fbe448c7a8913902f63e2486d862d2c9d006600c803b1f4e005c7e980d31f1207d46de40d3887a42e200cc03b1f4e00647cb80171fa63c946c5860b0c1a181c7e18f891fb610f48f690791bf618ec13c8f7d1ea2140c744820f105a01040bc80f30612)))) (q (q (ReplayFast.packedGroup 6 0x1e641d885b907be037c0e44443a14637ac93b443f853e441a21ecdeb03a910ee1d68ca288570f4c3a594bc882f51fc8514415855e5612208d3990526236a207c4d902be046c935440b8d3a36e21ffc79b1a890ff61e7945f03a10fee2bd85b687f315ec3cc85b687db0e8c1e28dcc86731e4c1ee432d919a062a190c3d30b5a51fcb3a431f8b7e163c93b90a1034a1d84881808309e10bee01a888e85db106420d85cb000a102a170c8450aa50b661d4904b013e0f8c0528e18854f46cc8d694050cad0a06921840884fb160c08785c729d509e616194be84e30b0c1a591a684d7171c6d742678f86538a01fc58d007d098e2d3858f0b85097632e881a84a313ac2a684ec84972f2c0608ab2848f517c0ec4243a7ca04bc1d3951d04860bf211fc21706d60b2412a8415248108d611a9023085240ba11ac435085e4062119d227135508be82c88e704cd08b63cb862e8453066c85390a8841f16143c58d14835b1f740d6420b873a516a0ffd09f11be238c2a788651b9d07f61c8938d295907de02f90e283eb17744744135806255cc09a41f38b4e545c0ea41ef891250220efc5990b362ae20e6c36304560894a3a81b080af1e6402b41a3918e36ba0cdc5791a29065e04d8213052a1ec489a4195871a4272099c011026604e404f959083270dcc84441899086219441e88e707661e442cc857b1ef2009a0b5c72f1be1045625b93d681fb03f408a89010226261208ac10d0222287a07ec9f712be043c5f440e3ac96256a026c04d238503662ab81d481a70e2c84e40d18e7e4f9a058d11320b64112057c83f20ba0bda042ce45046a3b22038c66b116d01be1de8d2a80d30ef42bd8d2a80cb1e6466140578b3638a2028c4b72ccd013e2bd90af213d012e1d29284809314442b9403f8b4e00ae25f85c2804f15ec3cc8e0e804b4164473953927023702011c6f70caa1be2010c1e5286d00661968329070d005e008821d229a4b5c105400180323f4c00b8fb5000210d474484311f96109c7e1802103fe3df2010c0211f4e000421180171f6a00647e984271f86012c21a8e8900b242e47c491eb1e4a20b43f986ad23ba008a010c0191fa6005c7da8001086a07ba000c0191fa600947e581cd0032005c0008b19004a11847e58e8901ba3c0c02f802100863e2431680268043006400b8001004a3a240108fa71f6a3f4cb568f5100363f2c06e8f0300de038c0bf92508043006458c8017000200942308fcb00423e5c7da8e8900363f4c02b802b113a228c42587b928ca5a9c79d846b1fae3b7c25780650f9d00ae00c801700423e5c02b8fb524c23f4a012c0011d1200947e18045009d00962208b188043000474481df00423e240008e89002e3ed400d802b01b63c0c02e80191fa62274425946508d643246c58d8d004a092c39a8edf1efa02048a78033019a0f3ca2f9155016209f41d48387020203f401dc6d303a900960008e89002e3ed401580191fa6226c4298b191fae00ec36e802480773f5c0108f8900023a2400b8fb50056036c78180191fa6226c4298b19007600967ed86072372009201dc62705024362015c0211f1200647e980171f6a484c7ed862700563f5c32a803b0d6200fc14086a8807f000443f8e88807700642e28fd2805700647e980171f6a00047448b190bbe1b2c31b860b1f8611040ef40278082108428b8f508043000474480e71f962c64010802588823f0a010c0011d1200647e980171f6a291c00c803b1fa5000658c806900023f5c0158f9700423e240288f7d005a00647e9860d002e3ed436a9231007e128c76f8fc31e0602040f9825100b2464c8b8849722ed000600c8fd300423e24306802b1f2e2c6400b8fb50bbe1b2c31b8049113a226c781884b00a6092c76f92e901023f0c2228fcb251200048f0913c80432c6400c8fd30042182c068402180563e5c00c8fd300421b540578fca8043008458c80171f6a00647e985df0c6e4bac44d846b10a602bc7e5846f24623f5c76f84491f860b847819237232609447be40219632005c7da8021004e3b7c7be94531fae00942378068804b005c7da80191fa6177c0158f9700423b7c0138f7d28a63f5c36586371136214c44e884b004a3c948758fdf16320fe4976864d0892116c7ed8fc31f964454153402b802e3ed400c8fd30bbe00ac7eb80af1f961b2423780710c6e3dcc918889b002600940138edf0d5a3c947be8249256a227c17a8f511f4e486c0cb92b11f1101c600c8fd30c1a181c0388f8880572c64034944f1efa02147ed863b1f1200ac00c8fd30c1a1b7c00b8fb51632034c7ef855f1e4a11247e182e103123c0c13d943d0d5616b488d40d38dbe195400b8fb5004e00647e985f7087e005c7da80191fa6177c975923108d63b7c1278686810b005c7da944f1efa2c6400c8fd30bbe181c04286371136214c0578fcb24623b7c91b8f0323b203462248fc2815f116c58c408580323f4c58c86bd00d3116c7e54065802e3ed400c8fd30bbe0194b4a8dbb26323df40188dd51e49012e00c8fd30c1a012a032c04300823e2490a8f5080af00640cd8fd2809f00647e9801723463ed201fc0191fa6183400b8fb50bbe48e436a889b24624a4476f403b802e3ed42ef932e8057005c7da80191fa6177c42c9330803300ec74480571e4a00ac0ca807900323e240278f7d00a2) (ReplayFast.packedGroup 6 0x12042468fb72612109c7e2496581822eca3a5c5271a561d2c474c4b3143a2f9cab88c5a8e9736dc6dd8d2b11d22834299874b12f123a69f085330b5e130c33f8c970b5623a410b83cf055622dc82f80a916fa01e412b930b12ca2ca431f86e12849259609b857b01fa25947918f171e363b4467d8cec91d316ec446884527c214cc64b88e919f23522458d05d116136ee69585331b2536de5908db18b5e55e26d4cffd1e0e037474c4d93826e3f346c98f26985f12b43d94bd9910622344228850941b30bc506957117b1365655c8a8703fe247a6c9c4b301f91ace81a86b3206d29c62d78a709653364c6ca8427165136567dd84351cf9364e7d58faf085e39ea6c6c1a92a192fa65f480a30021362e3b082171de5362612c8257006e45326c0c59b2b4935162638ca51f9934ae29885af209a567c2618fcc9a370a6415289569a2b0a9414c8a7299f30a64acd8adf03fe2b4a670d1150675334625b84ad186d331e1d98881111a3664422833884f30d3413c4cc58b32182a661c1e728c251f219dc2c3067519e634086790bad2fa65f4801080cf01e40334cbd8d5e1bc265cc3b31c0532ae70b85ba994b12dc2568c6c99431aac9399038991f00f4a674c639d7a1a2c65c901098b3427c4ce48e9ac3e23a469c93af1749259e25984ad18b123a64748966848f0f3c12341ff822207fa5f6c4b7191108d611a8ce08e43172c3904be9a29a496a5bed0b9266a4252458c8b117b9135e26b870682b7056c6b2444591b2238c472905910ca21142224a2187162882570c4b717e529c62618cbd1f9922863078391195a562c6bc86fb1141291e2bc8c30943f30248388bb293ef12b463749ab8b3657942dc89859102220c446905d108a239c6e08cad2b16572437d85e31b32482a4afcc33213e2f6a4adc4ad13112406385920691d325644ce89750532557a470c3912139236e1a28ca291a3085c1558252919f01cc891805303a5231e1ba94d9229922de2d583cf20be07540af945e916712b461848b1a13e30ea456c33f0e2607f2455c78b1541228e35090f4912345341c3488b8f161e544d14133878a53641d480cd28fe001c09996748f67166c3d98f909113033c77d487f86261a9a43ec00d000a04e2438cd050d3a1e02431c1791e55217e96386f490b7040414248599a0a58b242bcfcd0dd63e623d8c0b30f623b82001c14f0fa2000a381c21d2a465732081c703020521561a692da90a70e2c5f64851872255649fd44a3842e1d841e884a3070d212e2f187f685c3220c446955905c1083ea7190a7041d02261e7821707521fe401d83fd28be054c044905e8077054408b803a90930e540d8482d8b9e493239ac73518961e246264805909a1dec37d860f24191ffe1fe8561022e49ba332c3af0cc91fe61d495108fef41448f247f586b64f123f8c2ad26d51f761ad954e8f9f0aa43ff47cd903a217a3e5c5952146559493b80a1022e054c1fe47c986b6422a3ddc6a107a20aac10b90990c851ee63e190548f6f166c55847b5a38e4f723d8c7b1013602644f247b1970a025c51347a18d524f9a3cec6690cd62e123c8c5e311851d663b190e48e9701b4a5542d98b1e0b6239ac78d0f2e3232394c2192a2d1c5e1d883af14e11c161d481f28dff48fc0b646d583ee1bda2efc2af0bbd11be1d0846e8da71bec90346d1855e4eda365c3cf034e19fc1d2821705564b2c3219417070602a4963831d1c651b0e1db8143021e58da360d3212202465a35fc3a703e51a1e1558f808ccb0eb45d6465785ee238c43283fe8bff0a940c4447b8ce2026c47088e310c621942ff847a8cab0ed418d462f8556085c1d483cf034e4b2ca0b94c1258e0a2c71980c7018a18bc18e4647a7a60e9c161834d270a548c00794770c73517ca944637815652920cac29f032918be2ae91768c5b220c446955929cd18a618e907102e118661e985ad29b246cc9e0958d281918461d98e0c8c1b0ab4ac242cfa14621a462880a12a2e0ff2120d48f048255f4167460b872e59e2300c343281d17de35090e9184517d61cd83bf0af616e487d88811106239c82e8dc12c361dbc37d860f0bc6198c44840578722015a2f8cd81198a17b606b80e52b4d17ae3c5879918990c961e186a1055a58b48fc807b06da329c19282868bd322e444145e58156206a2efc67f2221176e1d193648abf54a4008431fa6aa42842c781a50ec216948818dff23f6020c18f93a30ae5153e39185139a12581c69241f38b1e4d0c1f1803101030f2c0f9808123bd13f633b823e89f352ec88944f586b24ea2275d59911c50ca61948101820213aa190c3a324ea16b41e98761034e1b1c62793c5031654d498d82e9064113b614d83af221113ae030817089b31ae467644af8c8a1bba251c21707a21a841558d0b212a4264382862b0cee490224bc0cf1e090c5e1df81a120b2239c18b8830892b16243ed88d919aa4ff2249c70d091f1c449064189831253f2244cca11bd111e61548357229111c63f488eb1b8254e4391813d1a1111be1579364884318a421044678bfa101a22fc7451a11117632386f888ab1c7c56d4421884242c402f849088a71d7c32291050bad114638b875f0c8a45442eb443da2d6127a0ecc3c50b5610f440341658b5605940ec444f8e461e0a225c0a1014e0042223c66b246911162cd857b0722)) (q (ReplayFast.packedGroup 6 0xb5c07b4e339c2636ec48b91170b7638a6446884515b2290a70dc13d1655385e2cd857b0b72220482c8e1711064174702911327322d8a70bc9772226301a709d117186236ec70789790af216e444090591812444c54c4e0f8b362a62706cbc5112e2d4a2a8d10d273219c42a8934c9c0b25dc886893c9c070a4c4a34dd5ac2228026ddcdbb0f322c946dd801b192e37545a68bcd0b3244326eac5790efe16e42cc8d2a92ab0e34a5a48ad92aa252c456894c9b9b2b646124dbf85221ee26dec3af052654226ddcc31192e310c2cc878b221a006c5b94bdf821e2f7a6d8c96d067e258a208c39108210b963898341057a044417248e18af623825dbcb73052a0a8c5db4da98d2231026cac57b0b7134ae5c8889718dd2d461528299053e2d42659c39d036132861c88ca28597085c16544fd816a13f4b1247b9a0ba1ee2378d3b10de132461ce96788e431c843af47b9a6e61ee2378c16729ca1bc2460c691118122468ac889090c7218c7ac4b2daaea36a407380df1c951e9605e80bb0f490b2e10082cb19220e1a3cfc2a90f3e080465944fd8cba5112165c2cb040613f258bc557235124c64c88aad2c76307a492c9d129c62cb2378c167296e059230bc4b31631082649a88f5041e24b2099c4ad17dd008e00d93570a6214cc00d90d50742140c2d780230eba1d5c3a8807b055e01e426481330c424d8c10441339b262c848068ec31fd640f430b903a804714c429985270266006c86a83a10b5e3284157807b06ae1d6c01180790b5e24943788b17098619fc09b893108ea01b472e87671cb12c5e03c86f70df2189433f94092b3e318c58b46f1826e1bc2650c5310a66006c86a8b210b5e132403c8d93194234ac76146f1926211d40368e6083e32ad40608bcc8047008c261867f0de21abc2e6821b04b2095405481f09b271e543c58b449b1b05f47274d2b80da24ba689d3fd0ede0e5c4fe4cfb8b9e33e62e9864a962f271c58b820f164504ce298813299bf1e2c59c4cbd8f162942011c6f700461aba31bc9530182245a099c01b02660abc03d801b02660abc9b5841521aa4d5c00d82af19be19fca17936f0c6e4d9c10d92fd0b9632f266fc0cf00f2006c15785af09863bd2662cadf213e2b4a3f3c59b0fce3e42602c78b16452bb63c5893492632bb45918e091635249649289311c1224d2099d04d180a006c0998357278a11e42d78ca5098e033c6624133a09a301400d85af194a131c9ab8cc5019e55f42d58ded026533164038efb0f2a092a22fc13d08bd30168268a758b5e35122fdc2590bf6094a0b4c20102d247ba533ca7514ce29cc6628a6a96fb444c5d4448d98622f748548a1081c31e2c61c401b80362df407080598f16310a00dcb7d003616a49e08c97051a36e42ac80cf180a016422085310c29016633f837506d216a43b084bd0dca1b8468982591dfa02a4246848b09023bdc6c68427086a2fa477c80591c91301600d85a92782325c0678b7d0ab216bc4598efb0a62130a5bec79901c1006e070801b11131e645be401b8e7e16bc0708c97111200049e185030f3215642f880cf08d6301400d84c8911303844448ca50b5e131c5be8c05992e4f0c220488981c21e4c3cd8c8901c21e6c2d784c7194a325c9e1824b11112df63c5879518a5283650c95d31a2d25962d793fe8e9717c42dc40e181c22c2a321c0cf0c7b15647824615896630b222dcdcf214e36ba220c0cf0ab23bea022cc0b180e0fcc602401b8846116c220844d08b2392477c8ef71dfa011430a801b0c7917c625b8c408ab3259454c43ff85861d141e4834d02b64bcc180953d223909c62ac930c835b0b0c1a68db481c3149c0d683ff0e9615f407083a50e7209c496582ab258e17c433f91b70c86175c045863f2bbe4a843e184a5110616ea2f8c5e90afa17c47098aa684e306b41ff874b0afa17c41c780e104e24f0c6c7912d060a0f7c1528a4e860b0ecc1d68a9284e315f442188650be22df20d6c3ff0e9615f42f8838f035a1b7453641ad81c21d2c13881ad07fe15f42f88a0d156906b639c838f074a1cfc1468dfd08160dcc1ba83ab0d32175c0f3871d28fa2054182808b067a041c0d6427187fe1d2c2be85f1071e038468a8cdf0dba0f7c5378a7307660eb425b8a7514d209c40d1890c99bf1d2c2be884310ca17c41ff8b7d9c6a16ea2ffc3ad12990ffe3a580e11a560ffc2ff83cf042e0e940d3941725964b1c15586cb0516520432e88b703ca13dc46845ff8e960e3c0708279192e587c2ff83df05322b722ffcc970afa210c4328d9716710ffe3a5838f0afa325c2ff83ff11061f0ca758b37096e0a94299909d133117fe64085ff18fd0ffe1ff8d97191128362cc906691d30eb41d78ba890a30a645e5477f911a21149d7474b9a56272a36ec29919bd038629880e08bdb51ec50240fd8afa17c2070c5271a5623a4695874b1b6214cc2dd88830f8603f47e680e118762844aaa8bdc81c316ec4468845110641743e1857b0dba0ecc6768d490d1e03842f695df120634e44fd40e185320a442d784c30cfe15ec11995df2092022c07082570efe49041b490952a863a2a3bfca67021a243236ec5bb111a21144418d9517f6166c428804f145903f66958533026e16bc6c885a90e7e0a346c78d930efe3c9c1b4837509861b9436e86e101fa095412c8fd52616) (q (ReplayFast.packedGroup 6 0x228219cc8a10af206544508211004625940cd888d108a0e44011833906862b124b2cd2b0af2066c4468845032a32e413c8ac29143259465283ed12ca008c34485af098e22824b2c4ad0422006c4b283ed004618345b943ed81360fb24b2c0231c0a15e479589652b52220c7a885b892cb006c01189650c660ab401185790b5e16642dc88830f864174a7189d913ae33ac1cb868f0ede19747c0c6f5027619242614f518b322592710c599188538169f082109bab2da4a7589d892cb2e443428a3287eb0e44b3c421184220fd448b42119baa0fd44cc878b095a08444b24985853e0e34710421187ea084401189851302225c4a44985804615e428184ad077e166c2dc90fb130a3812108c3f500360f0c15686332692008c2cd8f510046166c00d8e89127224ec0cd8397042222027a8c9491d1312b488643f580364f0c7448cbd07e93a2600d93c31d123df41fa4ef38f323d4275ec78b0f322dea744ce891d793b8e3ca8c249d7b364c1fa48078b5e1e2c4034e8987ea006c156831126920f0c2b5859b0f162c1477189d29c8b471c9e64e178f1627da450c8a11f910fd61fa8dd5a786006a1fac3f5194a0fd44b248a18cd22e3a1fac57907ea22842568ef291430fd4011888320ba12369cc8a3c87eb15e42cd887b0b360fd401185790036097c28188811106223482c88e720ba21148898dd5095a391470b8305091a21344508cec9c8b39149cc8ad09c8b1d14a9c813d10aa391472ed39916e53756441905d00460ab41d193651d1128368868a3c8d3f0f248a1448da21a2dba1fac023016609b42bc859b10f6006c011869f1102223442288830f860fd450688972c050fd62cd90592226239c01183bf1b8254e4391848d07220fd49fd83df067a0a443b5829f13b11236a9c813d0b36444c0118dd510aa123234fc59b0af20ab43198ebd1cb9190634f86409efb1e6402c4e45876234e47224f799882182c5ee4f73807a0b2a7b7c1ff187522ae3cc88aa9ea31e2c50c4f3ba732269a795cb730d0a2842792d39913b126ae1a689aa9e0f26d43428a5c98cf166c6334ebd9106570475e4f03a226309277dd18d1ba62952771cbfb0187050c1db80c29cbb43542bc859b0b6e2204441905920ba444c9cc89d91cba279a75ec881110641643e19113231a2d8472e8b549b770d246dd419789562aca075c4ab2219006e00d90d501d62f3400d90d501d6065c637423b842619c411d4807ac7a2e6a0cbc0eb1d7a3b8c07589f70036065c05c880715693b8e0118ad09d7b03ac01191191721344688c89e6977f12ac5184b9fa1aa2ad23f1c19f0fc64f325acc4a71b8d059e684813681d71e2c0758167177d13ae25b84eb05ed11ee8c68b5882cf03ac00d847b01d62e7c55380230036059c2cc8b8127b2288a5cfc1c10de3033c85f4551973e46344f5447ba1aa31ba075c4ad01d50fb62bc855081d7008c2bc801b01d643541f68ebd08f62d4a1f6c02301d6066c441905d1a222d320b3c3a3078a16ac0b340eb81d6006c86a802327722e42136cef91dc103ae2bc83bd21f6006c0cd80231dee0f142d580eb0746059e1f694f726f6457446681d522ca06da075c3c5016603ac6fe80b904da059c3788ee29df3026c7b74ef78af21ecc9dc8a5c81d7221c3e088830f8637f4075829529c62782779c5b91dbf166455a4ec9a732298a75ed39916a52df65be89529d1315e49cc8b672c76250272ec3c106a24d941b593469cb30cd41b583e89c974e645c74e45a7322b0a719d399128d190632086f69c5f298c6e989b89c2737f477049d58132026c4ea4dfd8132026c4f04ddf9a4250545594ce997f233a45184d3d82f634f26aac79326d10ce61d98338991f1e6c6aa4bb78f323f92205c79708152d465a88bb685f30be464748718ba221c2121c37b0485351e3c98d4687df22241f7430587620c126e1c023166536ee15491489aeb0f246ef4d678bc64bb26a4c3b11c5d08ee1cc823a99b70ec46e14cb18f16336a523c7991a9111d60bb847493570e946ba49518b3e32c2480c57d0b6922b60d290828dfb0ebc1d68ba68037006c59246d38af63282336d63b184919861d783b317890fde2be838f1945006e256801a8027004c3d340c3821a58da00dc01b0f32006c0618058845f1e2c62440c38af636ec4bc8a99051a0eac88b8c090286371a00dcdbb0a06030c00d822f0af60fdc51f8ae70af64da4676860f0b3616e444090592226220c82e85030a4e19845e0958b295a193438789008cc315ec9b48ced0c1e166c2dc888120b2444c441905d0a06562ca5686610cda1b4a205c6692b150fde4ac89ab121908be5d9801b8af6006a07bc57d1445006e07b8dbb07ee16642dc8881111a21146de801b045e238200dc01b14b90fde0618b3887eb0e3c824817b27f503de52387b301ed071e1fb83f5272103de6dd8a988187384c719859b018615ec2dc888120b203dc6b3911715a903de2cd857b0b722234422888320ba25441c8876d2b924c1c384833d12ae1cfc293840b222e37f43af88ad0d32191439c85d6818738cc709850301ee030c2bd859b0b72220482c8d67222e305a061c57b018503de7098e330b3615e42dc888120b203dc6b3911715fd03de2bc850301870ec42cd85b9110241640e3888d108a220c82e95a70186068403283910eda572413088390dfa) (ReplayFast.packedGroup 6 0x124402587c3294226e2248c597072259e451885790b2e16dc44183912cf21464674404b8e52069c025834d092251823d8c8a11666003c30c85790b2e0e0c2db888d108a003ca36888120b2582453982910f6129ce1ea95ab1f31287e1d78ca28f63437451f46a9a89a1aa43138d248707003c1c184ad0b5e18649ff4655828e1952220c34925250e0e22087b10af228bc2568597070616d2220c7b1145e003c3b08a73095a16bc26384411aee097c54c8579095a165c2da888120b24ce450f8f78968701b47454a738af212b42cb85b511061f0c440905914e6538c4d781a50752128c3214a739c3e46641d580b90ab2085c1558b42945f228459947b1945e1ec4344857911422ccc25685970b6a220c82e85af098e29cc76486691f9129ce2bc84ad0b2e16d4441905d1c3e0d7cb3c8e4a8f6322845998a2f001e29cc1d187b11583342c3aa954e8f6312b42cb8ac11dee1ec2560c579095a165c2da888120b24dc48868b4c94e702cc7094a67a6e22df2517c00f095a16bc36393fe92a359e45184769971a1a1451747499922332454447479b9e31ea2edd05d0f861d22248c761074a4d6c10c83cd0586069ca4781e703ca1d1ca8b93e719c2124211fc9b9231a2a12007c23f11422ccc2568597001e1da222cc21d0d3d0e1614f8ad084db0a7c1f0423f84da228459984ad0b762234422857912a21164007823f0bb6299c53983850c5e323c5a24a7395b22a4a533c4ad0b7622344228a6715b22f5a533ca21184d176e5998579070a587c2ed423f84da228459984ad0b76220c82e857912a211640d2800f14ce44b42bc8ab515ee08fc538c345191d08fe5a2823f0cba562a533c26d095a16ec4468845001e4ebc573495594ca2554549477f871a0e2c5b045db8b2e328222cc00f0bb50e161a18b0482c70e9410b8cf123cd003e13685791142299c2568b331aaa06543978385001e2d9c450826d14ce0e140078b330af212b40ca877f05860e9c0d285791aaa1c8c4a8834d147a0f2c94e90e102ba058c5398ac0801f15e42568b331aaa1cbc57f8b330af212b44a8819b111a21143bf81a51aaa1c8c1a6912d147e4a740ae81631e22003a1c2c26d070a066c44187c3294215e4256819513c10e16136819b11061f0ca5088a1166615e42568d550e5e2814136819b11061f0ca508579095a299c3bf8ced07660e145388d911f9a363c22c90711faa34644f84385937e44b415583848eff1dfc0cd4a73a38a463c17f93852a7a005c17c47c78f8e20da394c3912cf237321bac7292539003e6cb888320ba37c439183b30b3253f414883a5072232b43b78ca30e12197419e9385001e09646c48375249201849794a6784da066c446884519722bc21c1c88320ba3972136c26d16150b2e11f87590cfa19dc96394c8847f0aac10b83cb0752069492082550706027c1658387050a031c11f4a0d874a06b2136c26d16711da68868ad08bb722842ed8ea513a62ccc6ad86eb91061f0c68b45db895a15e46e185970b6a220c3e194e3146509b62ed826c8c0f1cbc9c545db91422ccc2d784ad0bb61da49ff84ad0d620e8c4669585278a3f34ac9875d0dca1bac3aa8f7f1faa3f747ec80010bc2181c326872523a64fd23d8d10d14a51da62bc88a116663d442cc84ad141a176e9ab85db095a228459985790b3216dc44088e71b56105441d8c251a422ea22edc8a1166615e42cc85b71102239c6d58f510f621da423c85db184a182c53b45db8552176a3b4c7b1095a228459985790b3216dc44088e71b563d443b48c251a4229a23b4c8a116661ec425685790b3216dc441905d1ea20e8c0d283c106a2377c5398a670cd20b0c3b4948f102a1c243a1800f1a123494030816c9bbf16642db888120b2377a3d8c8a1166615e42cc85b71102239c6d58f5108de2a32136c4ad0b3209b43d8910d13c13e0615693489a270ab47c047b18af216642db826784ce220a136c4ad0f6216642bc85b31102239c6d5826d1f0a3f0c2cc85790b6622044738dab1106083c612866908f2344a7e1c579041e309469089e89f0b0e847c28fa785524d92689d05d0b3215e47d38d129f0b09b42cc85790b66083c44187c3137e01bc492426d855e0e84945826c8f6322843d8426d8af222843d88f511f0a02cc1364f8591421ec42bc85990b6e22044738dab1ea23f0cabd8f852aa22a427e1c3a10af216642db888111ce0abc9b2820f1f091ec66e187b09f6b239c7c44fa78c1627ea648c1471ea5320e5178c9119053e5e9cc8b8c9f1336ac5024f859ea236ac4d64f51877e387a642c59719093cae1dd8e1e839b0ecc24a8391248e0c5c0e693fc892b20f424a9508935744b41c2c3851355359e1a18c8e92cb15ec83648c9868a2bba0f4c6fb1ace23220b4c34512c905863a283c9034a0e9c1a68d7505861ce442a8169238a175c0b0918f2a0607a400882ff1c0b087417c4d3d86862bf2695c38f0afa166c1d885b7194634f49e74ceba31a2f6a4b2c34317a51bce32e86f29143006c59248078b36014223dd3cd170d0ce64d9918d14f9084623d89de8037084400d8ca4842316bc10883390036201c1f7cc9707dd201e86a801b0b5e131c01183390d12201c3388fc88037006c45088a3167122863c58339895a0fb4011833912810c36186880886730ce464b8210867312b419c80231a56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1db43268790825331e42cc83b31bf2116c34c8c1b06862b640fe88f1025220f42f1864d11ce2134393872d11851a666fc8bf10b32116c638871f1a562aa41ba8b8501c30ecc2cc9107013b365c65888830f863352042c57b010a02740078699119a038234cc085145e003c34c85970f162fd44fb8c64810b02740078085119a30c20f6c3bd2c4e20e4392872b0f8d02165178519110641743e1888111ce003c2d786650da228ac4fc8dab1c120e5c5018a2519621db423783510cba1c2410880850e46589c3bb89eb0d1e344a042c0b30ebe14ec0f68a1b00f201b40428e8c8da346345fa8dab17a611bc97d82108ccb33ac507409d813a003c33246998f1628aa332c78b165d0276517800f0af6146402c88811106416447387c3231a02743328a97155a0e7c0d68dab1515199628c888120b2341c7958c390c662f1204ec3391a0e2fd202cca2b1ea226ca007c00f0f32003c3ca8059013a3102183c795142d08fe3ed887523a9027604e8059001e08fc1968d92847f003c3ca8059194a2284599859700b215e42da88830f86249204ec00f0f2a0164183809d1882003c3ca8ab3001e1e54450823f0d122ccc0a2883b02de2e3c3388f4a847f15e44508b33194a05142cd87610b6a371c44083b720b230948cc80b90f3e092a04ec30700b2003c04e8de0832f1e5454f409d847e228400786650b2e15e404e86990f86220c0cb85b48d331e54717409d8cca1a6445e809c8d3b43a4452946b1655027625581450af22efc34e8b8f17f20e643f0963510220d8c04e46998f2a22f42bc8597028a371c1af89510af216d444187c318ca374c5af423f9142003c33285970af255ec45e8699047e1f0c44185b5095626e4542804b152108fe3ca823e8d3315e40a286990b2e12ac78187e90f861a762558579177e46345fc46999b8e0edc77146658cca166c64146658f2a2aea183c059060d17f608695048bef0e7c9b143079b26003a02cc0590c320c1a2c9c3a10da10c1e45085fd1666165c2d780590af219943508d0b11661c8c2da888110ea43a418385931e8e47542fb84c28ccb22842fe8b3300b2199431d816f0b26033c2ac8eec8ccb1994599463b8b5e12322fec0590e8e2284599863b0622292c2bc85af091a17f231dc0590e8e0c4402c8a4b0e8e16bc4508b330af211442fec4ad0b2e16d4440905914cd11461d183c70ec21d04874835108de17f48c086990d3a1ff42288d6d02da04e4a9d81be8bfb0f1c3a090e922f60d449a486990d3a1b8c3728561066e4914228845321e618ec89f85490bfa11823a3c6c70166228459987470ee205bc76983251df2033c4ea80c11dd91dc61e3874121d24d8c1a887291a161a743b4c36b28d20cca3a3c13d028e05145468729878e1d049b183512531199654c81450af22ecc5ee83bb1a862d643f48c2d10d614142fbc53b1875164e0a38145151112363a090e928660d3434c869d08a21522133cca711ae324a11ec1470e5e41d202cc23d04ce123402c88a1074623349b18b330706164c25685970af216d4441886b167a141457b45938f16003a1c1c3a3078a164cb2294212336074202cc059001d099e007848d047a0164450800f166658343c58267095a15e41c185b484cf0e8c1a8954f095a15e42da888120b2099c04d8cbd10262b9a133ca6516a603048cc423d801e2284133409d813a19c43b8823d021a0b7471845058e265622165c2ab05951236450800f091a141402c42cb87960ea40d3821705950dd61d281a707960d3416193852a7a0bfca47881505f21d0c1ba4505882a099e599878b13a612b4133404b828e012a133c5970af2099c2da44918fde23bc3be448d801e1e2c02c88a1001e58342bc846f0706385c2da438394a2220482c91131609012e1a0908c801f228400783830096123459985790a32220c82e85790816392a246c57909221234a628d510af2141428c888320ba2b649cc8b668a0b19941c88ad907be2dac1498bac891b15e42468491907e210c82e88650a323e5a246c57909221464440888320b24174b04848c89232b642fb8ad907221edc38b8c2307ba0cf4248404b8af22284025884310ca091e28c8b32809722840078383009614143a385ad075206942bc8b330b2e16dc441905d0ed2362c1d481a50af21ca4205958b225a0b2432e8247210a0a441f0834515e9091e052809f2a2e091a3b4d3af0af2165c2db888320ba1ca4205876917460d1442883e08ed31d0459588a528d64f9a3a3c5791aa2531459985970b6e22344228ad9275e2ea2282ca750706003c2bc88a128da2ccc2cb85b711024164b048a3f0b2e16dc44090592c12223442283af0a0914662cb85b68a0b38a42cb85b7110641743a0917b21d2158434c869d072232b41ee8709067a114a248c5790e8245ec87485610d321a7422884530e1252b447188650e8d11b66478c248097012c1c1800f0af222841c8846d0ed2165c2db88811106223482c905d108a582479d94b5298a3c92236c04b0706003c450876908da356c44187c3072222344228dd3296a5314562446d87221da46ad888d108a52d42bc88830f86577c6e9905d0b2e34ac0cf8efb14ae562c2058741165611b45318001106650cc28293411f89012e1c1800f11422ccc3d885790b2e16dc44090592c122234422888320ba0e44b3c8cad0e12) (ReplayFast.packedGroup 6 0x1d840d2858f21420c7c8fd80830a1d10ee4bc8797132d03ce0798d4a854f02dc64b858f054d105620a89810f2e268a20ac7890f1a25fa19cc5850815099e094826701c20164007843b08a20ce4196841520d64164440859b0a1732942bd85b48877003c07083391076099a20ac79515550a9e2d683d30ec20a9a094c00f01c20ce4007805904ce0c844508b33025222f42bd8bef04e6305c55383b718ce371cacf853b164d04a62d788a100b2123413385af11420164190812884cf0384007826706731e64618426784ce016419c800f11422ccca62857b0876305a19cc059117a142c4508b33001e1054139857b0a9a0ce4511454d801e2fba285c00f15fa1056007805901c216bc4508b330b2e55ec3b88ca5098e1a2420a8c651f92277c3358a2888a31e5460e443b828e288c5f7833986820ce220ac79517e50ce62fe918c81c32284599800f01c205a457e857b0a3222344228ad9186105a60b48267917a01620b4c8a11666165c0708059001e1054133816917a62f6c2bd8391067105a6599859702d2051c1a08b0907160eb45108ca3107a153443a94890a1505a6603857b072e05a46478ca3183a354437e4415882a01641968266882b003c4508b3315de48944e4433982d210ea133c0e1114205bc00782671ea609ce0a381451515099e60d8f87155108462bd958a83630a7caf540e180b2531413381b101c2069402c8761001e2284108827315522a5c2bd8aab0a32220c446905d108a0bdc1168a5b20e229aa139c21104ce06c402c800f11422cac2bd813d04e6387c1d88c3084e730d466d8c7684cf01640d880e1074e0694942821104bb0d243a0936521d209cc32c86a8842308440d8c57b1142003c07081b118d620ec28c888120b209741338a7d14e22a5a133c519110241640079609186106c602c800f1142099c19c857b0b2e146444090590e82342c0d88a7d14d62a5c1cb8345143d0ce661a8aa917e215ec1c883b10b36236a133c0e100b222842d7812987460d44aa7845081c3016400788a101c231ac0948a0f0af6146444090592c1253144d9412980b253142bd88a1001e0384635851911061f0c8c6905d1102416409493fd0422097433581ad074a296cb048b7084bb2aacb048c3684230164450863a836358247958bb082532f6cb04833881ef1d049f388a50c4e0b0c0d383cd0ec2596a070c059298a15ec450800f18d61464441905d01c20d2416180f7025226cc17b8f2b13be36ec4f5412985860d241cf85191b6a220a07bc39f0af614644418db5145226ccaa78f2b13d503862bd88a1001e01646358519110641743e1888120b20ce470f8f2b23320d7c2a880b901ee038409481b101160bdc3b7825d042104a600782f72af6277a070c57b01c246345f940f7855a1a8413340e1a72e28a202cc00f00b231ba042c59907721cbc07b854d1a6501662bd8059001e02143c588a118d61464440888311ce41746d580e10252176c007878b0a32220c82e888d108a1054303800f161110563c58599186e0ecc1c891071be2328c6568cb90e460cf4384841517e504a6450800f010a31ac3c585191102239c6d5888320ba04a4612878f05ee2e9c9ab8b64825320ec070c8a1001e021402c8c6b0f16146444088e71b56220c82e812901c2176e60386071839038682e87c3034e1e2c070878f05ee181c507866517622dc41619071074a00f42ed40e18f1630dc51483911bf203846568bf3170e11ee384837482532284007808518d61e2c28c888111ce36ac441905d0f8604a45018c1d1a2e41cc9fe878f01162d9432e881b174d04a6007808511420164635800f0f161464441905d1102239c0d381290f1e0bdc1a8847b073e06b44ef912d13d511ee82e800f02520bdc3e1821121161542094c7c3145211ec8c683a10c3a2fca02cc57b001e02143c58059145e3d4428c8aab110641740948a970c0f0ecc0c4958b07071ae487c41299ea2003c28c888111ce1e3c535888320ba0bdc52d83a91b563e9c54540598af60214007812900b23d4428c8aab1102220c47387c320ba36ac19c90731516283452d41298af6003c4508a27155231dc695812918690b2e2cc87db0f861f94473888311ca4eb4aad85b882530e7466b8cb10d221e74aae8bc2810b15ec04240f79b56051c3034085801e2cbc3c58085034a003c45080f7025231e428c83911102220c446905920ba2114b048cad296a2ab43848c1f07960b2c1d3834d05860dd49c2953d05fe2e2417c8dbd0e062f12165c00f072252d460f808517ea0d1469c83e10cc20b2c14f8b88825303dc04288a102520e0c59985191be2220c446872f20ba21146f88723076616640078391148e32b46518709067a2bf420ac3a7034a0f2c161929d06ea4e14a9e82ff2a2e0be410e93af053e2d2a1c1c129001e22841c18f5114910e0e1d9859915520e443008c1b069a37146388dcf22fa34c444082910ed62f0a094c3b3001e28bc28c888d108a0e4446483dc81ef003c07b8c3907062fd44668128870722840078c7919ea31d404288a10252105441d8382825302141d188a1001e31e455689311e560d44aa78bc481ef021400788a11666146444088e71b562bf441d8c30810b003c07b80850f32021400788a113920e440948b2f0722146444187c3231a53ac82e83b31be243e4392872b1962)) (q (ReplayFast.packedGroup 6 0xe0e1c18cb090e705343534207840e0cc2431c57b1a69202e28480008ff3429c9ee47c582fa1f121c3cb5f27322fca0dbc1a70ff20ea401d906329b2544c4638891036e0e1c9f3880b0b9e34048fb42418b5e0902406c57d101921862568ae0848358f457a421b8ec2069c9f5821b048121464eb805113f921369ec8b5a909712dc5fc484190c605fc0be8f1287cb0f141f24027804e2bc241cc78b17f520de2598be6903339c4751817b1cc11086210927d27cd205668189e0902331045b9880d896e06ea402d4372a351ff650b8c4b2cc6311a3f7cdaf18751f865b18d0d18151ec6b3c893e88bb12f422e47af9d4e4f6430847a180a22dca3cfcac700a22c4a3a3c3bd0afa34cc87c87250e561a4c3a3479d93124e644a04027804e233458547938ebe4b3caf7456f914207662ca927703b206f2110c56f04411e46623852718951e1e82e87c3073a345ca21876f0116041c32e8dd68eef36ac4b440ef80da12cc07747478b3215f42db88830f864f64a718742899f20dc41a84cf08c64a5a3a1c5990afa16dc441905d21f20e74658884b0ed91cc65b9862316cd07b6b318b9681eb0ef410983990afa067c6ad90f92c4e32c44408883111a1a4c397866f10621f0c0f680f5035d1c9e14d89328db31664519467d8b2e26520aec15d0589086610c925a8c2312dc51845d58b322e42271c29126bd0f7679384e31f6d03968d9815124ea2d042d68761034e165429f8b1f010e15cc26e85cf0ba6175439b8d010f4102be64b8b32813f15f43c98610804f02bc013809f01ca370c25b82a507ba062446e8ba5075a51ec5ce43dd854a0f72072c027015e027c5d083af0af641b45ad409f86b20394381809f072215ec6e185970f361ac41ea84b71af2516c2dc84ed075a197444189e9056e5812093c3ad01ef1e6c2be838f1af1039635883d516a203da052cdab0e5e23ac6aa87c301ca577a013c127015e2e843cc867d0e060d6404f8dc3004e02945724027ac3e2b9c1ac802705221b62381c3a506b2069c1e582c310e62054a4787428db30e9456a89bf1b561ee4475467d8f3219f464b94c51666165cacb88e91a9919f62998b330b2e19f47068b53254e4f644f9467d8af60d641d98027053e19f45a488730e4634ca33ec3b30af617fe3978d32804f16642bd94fb004e53f42f1883d11ce2012215c8831b7e441a052c5ad06b2340438e95131985027e09193a725a6029404f855702a6074caa6819c853b165c1d78d4c83fb4a9caec93a6824f02bc3cc839105320ebc2998b330af61c0a07bc79b27e502be0fe86b107aa049c14e84b7015e252c0c48959085624dc6e180f70bfe2372215c6b107aa0a740c489590af641b40288447075a165c19e894d08562cca057c0af1b860f761d784b711b902be4a0879b015e36f2093c1fd0f3612dc1ee81271b861cb42dd888320ba32b43848ad306ea2b52093c3dd03fa0a942bd8391096e427432b8b53168e16b433e8b330e5a2d241a681268cfb09e46b38b4887bb07f4152857b072212dc84e86570f360ebc11694fb11ba21044218b331b861ebc4328e251722034434786d916661cfc33e8000848f15f48ff41fd83fa0f7412347038b2e441a123d4c5048e252c4ac87031106223482e8845195a53f438483752b291c0e2bd8d96848f1e649d7884310ca258c3cc857b04f2091a093c741024d0f761ee81fd298a2e843cc80e108d615ec13c8b330a32220c82e8211195a1c242f183750e060ecc57347038b2e0e443cc857b220e57c414f8d3321f21cac392864d0fed0f760fe87990af64ebc42188650a324f8459941fd966e18640fe896d2c3e07f438183910f3215ec07083dd067a1c9c5d785990e6214644408883220e32c44738291053e19745a49605209a3e22398cdc316920a7c52347278f320a649d78bb7004e20f442188e710ca1c9c61343dd8f32587c0fe83910af60f7442188651b2e309a0fec61903f91cb62cb83ad07221e642bd8343194507f63968953075a0e443cc857b06862b6492c81fd107a210c2f188e710ca2f342cc88f1109a373c307864d11951cb639689990532291a396c3ad0f3215ec1a18ad924b207f441e884311ce219459c87278bc61e642cc877b109a373c34a869311951c0e5ea87030e4e0d0c4b14727875a0e443cc857b24b2554c0fe883d1086239c432857b0f3214646e18ba1075a2d6c2f187990cc62fec2cc877b109a373c34a88ca8e0718645fc422787260eec11346fd9b4e1d7a368c6a10ded1996112880885a743642e5909684730ec42c4906c844f084c335823905a6089c3324239901a0b5c8bc82388d530dac082467d8c121bec33e91c08d3303ec8a0423d847a21dc3be467d90c21cc211ec59d0479199614b932c8217003400295ce8007042c0014661903245d20e1c213038519661bd82c71c6d0f361619530824f0f3487092f328d61e1a08cc119024e004231dc8f3029a23f2313c14d12d918761ce839b11ed181e1cb839d11f517f60f28010854f368c15345db8bb6380c4bf45db85360a5c49e45858c8a4b1a2a8c6a11a161cf4a12454da1aa2cca248c4912671143e322867d0df113a638984e885130a2420c4451857a3daa18fd339133d0a266e88288822723fc4bd811312b90a2631290b905110a7614e8d1b129d026e04d809911ed020e6ff85a52206) (q (ReplayFast.packedGroup 6 0x424c00049fd81b6233415c49f98eae0c0a186cae3125d036e16880691b2227e47cc830d074e4f4ca9988051d16036c78249f9879e069c10b83a520de0c744f580c5018e517c010957693d70f3c10681d0861b0b44034830d13d302e4406430d879e417c0e885ab041a0db418649df8b2e15ec2db888d108a165c3cf83e1054a210614f8ace900b0e9c06280c728ee201240cc841103118a61e781a7004618a20fac49903ea24660bd8d8c83eb3d3c7a48f451cc607d478648c9927636ac4a447778eee2602406c9cb166e2034565445d897a190433a845d10bd216e217849a8f3b220c82e879c8f2738546ad8a2c893724ac5838b1b29d6271a207c37b058e1a8c143430da40654fc1bd885a84ff0f3c0d386f70df209fca0b8674845b00bc24d4165879e103c9e9945f2a520592034c30d00d22bb445e822c80d30c34116801b15ba009c45e806906ae0e7c281807b26c60fa415788c906e61c7ca9e94390f261d362e785cb0e9923264608e15110241644738f91122236ac48f4069804e2b7400d822d061a01a2331c5971322198c4a448c3a67225ca034c8bd00d2165c7c890590af6220471e85b880d32474034891e9183232448c430d845a0e7c9b18027045a006c18688c1028a22f4281816f019e3bb43c581f0918322f465e4727ab8a0c0a1b3c56102621014280430d80362b74461822d073e4d8c1864019873e1d842468018861b08b40138add00360d5c1cf850302de22f44608cef061a1c9c1b389ad14ae03d454943678af614644328883076a02140a38a6513763574109839b1b6a0aec1b347278e3e0d5c1cf93e5025e458c1818373058e0f9c95b94270b961d343af430d8af61464441905d0a0605bc2d7830d14ae2a4cb0d96270e121c8c393430d8af6146444088751106165c1da8085028e2ae453290751aba3d64109839b061923063f7857b118229424eacab705ee297a4d9ca9105ee295a3f7ca91010a2afa116cadd0fde015c116898b804e24223f7c22d12f1176e4b494d1130108b6116801b15ba009c2ed879915320eec0a287ef0af6371c465c53b0c291fbe54c88cb0776350c3f487c313161fbc509498b9a861fa43e18daf1421232e54c83bb02524a940838b0d0af61f366a187eb0fae1fa44358def0e931c8c28185af2ad24f2419e87090e4f1d7c32485488bb7230c4c583af0b2e1c9c9a9857b0a32223442285db068e2692393c98b075e04a42cb857b0a32220c44687c3108a176c8268727068e26da393d4eb1349176e465898a87ef140c246829b82de1d22116c01b15ba009c2ed822d12f2259414d872710c50a6e1d785970af6247414d8cce845b378c4c587cd11860ebc2bd8519111a211411690dd13720a441fb498b8af63cac52247cda09a099a34ec913267225a22edc01b15ba009c3e685db0d3a222446145db8bb625963cc879512fd176e2ed87cd0b2e218c4ac495d933625944a1495992fe014449e469d8f9a1a740a2850302de0ad45a88f3e918715ec79547cd918615ec3e685191106223482e884521ba2a7c17b8a58923725aca688990919325bca68899c91232a240428aa08f73296454d8d0d135d08ee070899b1bd2262a00dcb33119222440138add003643544d9891b0046166ca4387e90f861e2c7528d171a21006e235801b0f72008c86a842b0f1626ec532829504751ee6011895d1366256410787b89367008c235842b00352576011846b00360d54ac78f0692b34ee44d349318a8e316a448c93111210b2e16581ae9263232456e893121aa15ec474878b0a623182498c0270de31bc456e48c7852a45d2448c8c915ba009c46388908dc718fc37186e925ea175a463caa721aa32f4953853f118e008c86a8355073e3b7c52e821307362ad41de85b7110224c415d8831033e26d2348c691156925462758a5c9123232456e80271121253e37a86f7126718fc33a4931910636d44da48918af60d5c1cf8b9f0b321e2c44883e906e616dc44185311b6a26c403c8b4311e522465cf878b114215ec2cc85b711064174b13872300464f4c1ab839f14ba586c3848890924b2afc4dd92f914c91a463488ab2923715e461747b994ca1a144dd46c58a66228200ec39d0b36360c9e785b7214e00721fbc3a50722220c4468f010f710d1e1fb833d068d0c5e2cd845b073a15ec2db83170d8a220a464c8c911df1e6458548e989661f9a46dc05715b923264648add11af15ecad048c9804e23243cc8a989193009c4648ab0919756e486e48c9804e2b7454c80232b3a437442188650b7612cc2988aa2918f15f42bb89b691871e640cb487381c2267a417c0e1123512c62588aa28f9b1f3414d829314c51f3654f829714b11b3e25b8ab68d8b1f0c00146638f2a03aa2b3c1ad08e1139625985b488570e7c1ac8123276a59d41b9932884bb12dc4394019965645ec452825d0ace00621ccc6c50d9e339a0e3c1c709c90d1e1c883a50af610ac1fc422587620e442cd81a10af638548be86d3279e2204441814d029641741a38cad042220bc38582251ab10c5e2cd857b196216dc4408883062e1f0c1158d1681e715ec2cd8e89077e06842658cb11a66360c94b866f0cc61c9439580bb0f9902462bd82f7096242ba00ec04701e606ba001c3992c3202440d7801d000522463c983e883d3198c0f4448da22e123243bc1ad1105) (ReplayFast.packedGroup 6 0x2802121c891153908d613388a1105e263443989450b3603aa116c3b1076e25a2106c5970f6d07ee6b6951a83cf44dc36d41cf949e0bdc51e412f8b2a1a348bb40e784ee08042af401f85a201a400f80e7025e3544365805915d904be073801f05a201a40f383cf08f222243b0831d034e085c1d2941702ca44b401181cf025e3b620f3c2d100d2039c23c801f03c7099c4b241cf879e069c10b83a5282e11e444487610b5a02dca488d1f063a1a040f3875109ba57d48ed825a831f18cc7be415d8ff2240208fc2c30d3e00f417f40e7803e039c7be86190b5e30fc00f40e785a201a407383cf0c660e7c1ab83e704f602dc08f40e781ce007c1688069119a0ae46a88f7c823f364c00f40e7803e0b4403483cf0ad616bc93a8b1081af35d438e8719231e3ddc33a92c725e9007e2d782d100d2007c06b815d01c2047c15580e6823f22840d3912d074a085c38f83cf031e0314063811f2242094c0e78dc92c41073e8aa8131240600d40ea85611935047e06380c5023e3724ae6411f874a085caf19407023d063e0d3912d04590576168806901ae007c365830e823f0e9410b83cf034e08b406280c728be56bc162803d2965035e06b88a11666165c070895b03f6248206bc01f08020b4403486331aa2035c08f833d069a149c211935305220baa08fc71f079e057408f82c31aea548c13f801128be074482f821d031e090c37486fc831f1bb437290b70ebd047e38f815d079e04bc293945f023d05762c882c6823f0f3c0e8871f0b5650141e7812f0b224d4c056905f0ac62eea06bc15d069a007c2c882d100d2100438f83cf034e035c097945f058a135408f853b039e14043ae8d910806121c24186f8825f1644202813109a214049018f9481af0b4403483cf03a20b44034801f0e3e10040ae834d03c6149c0c7853b05120f3c106821d1aa21d7406b812f2b6a380411a828e81af02b47cc80d71e09078e2c88405026213440f1415d88020b44034815d003d090e2b18b1729ea529a0aec71f079e090c6ba815d04fe517c82f856107fa0f3ca8b821d27c60a1434d832f08a509fe2c88405026209fc28084d30ce9090e2c8871f079e0c3409793d304862014181820d1c02126a186c5910e3e0f3c293830d058a07541b383fc861b16441e79203280a0c34056837b06da5184a8d94ff1c024184aa284a085d715ec2db82eb08b916ae70084fb0605126ea96850088bb2c3c59f8d47139d0a3e1478b1c884716646424401803e0c3e29d8db6861b27aca2f82c789aa047c393427f880a04c4a8a953682cb1c740b2419581c206544a442098f3a16da0cac0e1221a26420b2c6a3016d007e00f82d100d205946a880e112b606543178208845b085c4f5419585a201a431980e12bee248449a8195125107ee070910d1259078e1e7920303a1059600f80e10b5e039e71d93fe81b715ec3d5912880871c64a14401f85a201a406d86331aa2007c19e834d00860a44073816500f21b2c29881e281cf010c148801f069a0cf4168806901b618cc6a880e702cb05940fd40e7845a16bc16382d100d2036c3198e8b01ce08b60218291003e0d3419e82d100d2036c3198d510a6207ee1868b328087007c1a682d100d2036c365804300f2117439c822d03c5010e1688069008605940fd85af0a9107ee02182d100d205941d380db0c9212f4320827f0935010e06d85af1d16010c0fd82c78b5615220fdc2d100d2036c3198e8b0086039e00f83cf03aa185c7e685bb218e220c3ae8fc50f86216c7ea404381ce3e6200fc2d100d2036c36582c7003e0e9ca9982d100d2036c36582c7003e05942d7854905a201a406d86cb058e007c9e98805097a3c14a578e8a803f1ac402180792a1e108c32484bd1dc237647ea8f7f0bc2007c96f40438b5e3a2c02185490d62097c2118649097a3f547e685c511361ab467f8f8b04ee037478240439d160a441e7825f0b56417c13b827b1f163f74021861303f61ab444d85310c2e3f3442b86ed1fb233647ea42c785a201a406d86cb08020e9c1638079061e0b4403480db0d9610049e9880509350b1e22e91110e320b1ca7f449b8b5e353c596440181b60c3c16880690d960f3c7cc84011d1601e4a8781e3097a11746ec92450e32227c18144018b5e1524073c4bd01ce3f32187c2d100d2036c365863302ca14c403c8f991d16185c2dd88830f86126c036963f053e24a2186c5970af616dc175c88d108a0f8457c8b15010a24a2147cafb16460214495422d874e54ca0f1c3cf00f2552ca878c87097a07541fe85570ac608b206dc0db05a201a42d6876124ea46cc4568847017218a440640db85a201a406d827903c6484459889cb1b9e0e7444187c30619078e16183cf034e0e9c3238101a38a463a06dc0db067a233416880691b6e0404147816513be2cca080c4231b220b4403483cf034e097c111821720de0c74011912105d20bac7bf8f271fc2078c3f987fb0d5a213c62e8fb70802517c1fe8be900c604047e290cd1f150a3e1688069119a0f3c15c8f9913d2417c0e88f050b56501490180ad01af035c77040db919a036c147904d05710a3e06d82911f5236441688069079e069c2bd89fd042e370c83780230b2e0a3c05c80c704ee18a47c58f53061e249c87887c4851f0f3c0e88c87240644740808e8b1e4e3e2c147817f1132)))) (q (q (ReplayFast.packedGroup 6 0xe9c0d2857b0b3216dc44688451106417416880692c361c240c383b3148e1b4c6f88ad921f20a4419e87230d1e290c1e482c3023e438417f951f002d061e00f92a526a60e9c0d285990b6e220443a82d100d22a6c0c38a8907920b0c1a68161023e2a7410e947703db08048b78db3027a354a0c3c01f254a041c2cc85b7110a1f5c3b983090772090c699818700da14c454a41cd832a11ac00c86b1003e2a640d6c57b0b3216dc441905d0f86007c1d98a471be2084465690f90c1e193437d89a519aa1d0a0cac01905a218cc0344187aa16061a075c60f20ba419437d905d073a4ff483288310bc619343e340b193764f345324019803e0b4405882670032259411a80eb131e24744bf89471c661a1411288d9120a266c82c8dc526723092075c01f016200641338965046a165c2bd81ad12b20ec41c8906d0f610066058868904ce228400f85af01d6263c48e8947133e166c3388e3b221a222c00c816f184a131c0a68f6681d71e5445e819526a602c400f82350b2e06b4168806907860d5c133866329a203ac16193471102385411d40eb8b2e246c075893a835b099c48a80eb121506560588267117a222c0ca898f120a1a144a34195803e02c413388bd11162284b0681ad04ee06542558990835b2454479891d0912242a058c1ad1bc602c41d382d1273a01a20d6c1cd132e06b40e6859b1c7a599c4a041cd81624a9408d81ad27a60e9c0d282d100d215ecb1d81cd184a0f24161834d238a463c08f821d002208048b788a51b6604f43919187168907360d681ed01624d4c95281cd0af658ec08d93d3074e0694168806904f60f24161834d238a463c08f821d002208048b788a51b6604f4391918715a2152c58a427b8af6166c13d85191b9e30a213dc8811106416482e82f716d658245b14239872235e20f6c1ad016207b411c8b330af609ec4a3827f1336371429d8973130e053425986a684ff0e6c2d78e1501e622044d190590032230a13dc0b1035a07b411c8b3327a609ec168806907860d5c2cd83a7034a007c2d782c3003247148c78adb023e144c10e87232b9a45bc09e918700a2252213dc57b0b3609ec71e96670d4e24ea13dc59b029a014449d423983da06b42cd82d100d2097c86a8239128e268c71e85f4847315ec2cd8e3d0b72220c82e82f7128107b60d680b1003e16bc0e68b33028a08e42bd8f511c3e1464b1d835f1102220c612887520ba371400c876d19161c240f642398162073459981ad003e15ec7a88e1f0a3258ec1af8881110621d482e82f70eda1c2411c8dc516cd08e60a285af16ce006456d8b971aa6144a0f6d1d50a9e2b6a0e6c0b1035a0b440348161039a15ec33641cd8af607344038b66839b050c25b86a6835b007c527801f12a102c616880690162378c1cf939c8163007c1688069035a02c40f6857b123a251c482897f07360ec424a9059208e04f40e689a3165625cc18f859b0e7e0004833831327f507361d88495039a09fc4b941ed816206b411c827b0af607b451c8a170762387a0f6c57b1a561ff4625871f1ab658ec44181ed181d09ee00f81ad04720834058857b13722a7c55d845b0e5a356c55b8a910512220a11cc0b1035a08e44e8859b0a0634ac22d87908473007c55940b1816215ec0d6801f122e08e447f907711ed08e64a0823912f102c60d6801f01620834150857b04f60a3c4ed89e5076247f4b04427b8af6007c1068d2b08b609ec5bb8b751ab61c7cb1d888303da2d8a150c01f035a02c4106857b050a298452c89a71ab6598c396888314be295c144c71f03db0d343c340b1835a07b42cd857b01620a2414789db13ce0e441d8860123fa411c70d89d8851f0bdc472884519c62842144c59b1a56116c2938c3a816307b40d680b1137a15ec1df906d142102c62cd82d100d234ac22d852701622dd41e482c3069a570c17b427f87920b0c69b41ed803e149c4da8a5d05ee238c55787bd1a1906b60f6899703da007c45e839f04fe0a242bd828f147632346ad963b110606b4615428993722aec6ad88770fdd09fe0f6801f117a09fc2cd82891476116c2938c8a8513007c45e81ed04fe0efc2bd963b279e117c612427f93722afc2cc845b0a4e2ada13bc01f117a58341cf8051128a23dca688567127507b645e81ed1282007c403891683db0e7c13b828904fe07b41508b9913ce356c2bd963b110606b45b742a18af63d444f282a1020e1154b1d8b6a83db166c2bd82c51ea207b44f342c593ca116c5c9428f877e15ec70f8b32851309dc2cd827f0512279c22d8527172d0a262cd82d100d20f0c1ab839f051e0b0c1448471268e50e482e88810e121c7c6e7857b13c60e743b6428f8a4e0a3a150c57b073a0b2a147c57b051e58ec4ec428f8b36116c5b4814320d61a9c82b87e90d6e592213fc80704ef0e7c00f857b04fe09dc1478a61134e21dc28c428fac1a09ee2bd828484ef09fc1618357073e007c168806904f6166414482772872269c38f845b14bd0a261cf871d0a4e0ffa13fc01f0af609fcb06828514c2295c0428a64850b1eac17b427f803e09ec2cc827f134e116c2938a5e84ff166413bc01f04ee1494258966684f7007c4924277936a116c557425b8bb625f2058c59b04b6373c61d8d2b140e278c15080b084b72204441888d20b21f0c422906b04b6338c6ea425b8fc2) (ReplayFast.packedGroup 6 0x271200fc9c3138a26f44e983b92a11007600183cf2765006647390868007006400b800305a201a49ab896528da2bb200cc00305a201a4a4b801f05a201a400184791b86005c00e946d00324d4c2bd88c11c2a220482c869d013a01fe99c89268033000c00e82d100d251b415584790046370c00b83a5003e01fc05280eb003223f2075c01700060074168806928da008c00f8dc3074a11e4155807f014a534400c8906814b15ec48f891111e60294523401d85a201a400184791b86165c00b801f003a38ec2bd85b91102220c82c905d0d3a035c99c896b081625ca06bc9150816247204ec91f02d6244200ec2d100d2000c23c8dc30b2e005c00f904d0af60074116809d12d209744bf409d8af6165c07e8239120901fe34e88ff11721fa200ec91d1226244409388f2803303f412d4017803216bc001801705a201a400e946d1621007600b8de30033000c168935700d1005e00182d100d2005c3b080191b1e41c200cc00301c2413400f82d100d2000c23c8dc3004605bc00c8291199215ec28c888d108a29148228a428033007c001802302de370c168806908f2005c07083a5003a022c664857b0a32220c3e180192bbe1cb44d6401d87a20e9410b962504b217ec1298d8b282e19e41228659081e079417782f9217a224c1028d2303e9006645c89ae802f000c1688069003e005c15589ab1b86008c0b78cc900060b4403480e1002e370c15589ab0d0e1ac423c846b003e224439681ad1525005e00182d100d2525c00f8019002e140c0a2816f1ea5006600182d100d211e400f80170b2e1fbc44883050e5a15ec1c88a930706441a00bcdc30007005c3cc8003003204a416880690c6625e200bc003003204a42bd88a10cfa0822001c01905a201a400b85af00062bb41e886a11b7243f4685873d0cea4d7468286450dde12f42a493530261000e00c82d100d2000c9a9813105a201a400f80190c66035c106801700064d4c2bd84df08d6027403f801c81af149c001c01905a201a42d78003039a0b44034801f003218cc001820d002e15ec235890900fe26744c089a1044a252203fc5b711064174440905905a201a41df8d332a721c8c09e885504b60e441088cad198e178c4b88047834216dc4409059077e43e4699943b2a72193430787250a0e20d494b807f08c5000e00b80190af60b440348633003e140c451800302c224240d0859b045a16dc9e7888320ba011c4c0894912ea0e4443180d70da5011e2cd85b711064174116850312f20e441088cad198e047a001c57b0c3a02742cd85b711061f0c82e876f0006241c4c089490762335488340038af6166c2db888120b2000ca9c943b127a25ec47f8047062d027630e890b123e244c479809d148d00762bd8981120e0ec400e40d784220c2c33240038af6166c2db888120b254e4a1d8047077e220c3e183911a9a328c6638291067a1dac47e896f000624ea00bc019002e035c16880690b5e063c9a9823481af0064168806901ae03ac098c71f0b220f4435093c11a16347487e85610ac61cf433a935d1a0a191420185010942180c0988e05015903ae00c82d100d218cc7be801681af005c3cc82d100d2006400b818701ae16bc31980eb032a07361e886a1039906560a2857b0b363bcc75e822f021e34343ed87df10ea1f5c436874920e903ae2cd82d100d218cc2d78c45142a17ac361848d1819035e31988a31d7a1e6431988a31de61ce4281857b0b3608bc68687db0f864164441906b0b6a1294075834d1aea035c3a2867507fe1d7c1b686450dc6217a075c78b01d5061e00f801905a201a43198017115615ec1e886a121ea4f0468590fd041a15842ab873d0cea4d7442c86450e3a1bbc25284bd0a3a01e42da88830f86061c20185011652041c54a90491361061e3cc87b881d730444518c0c802f00641688069002e166c0758d2b076215ec1fc86d32c764f4470f93cf1106223419e80b9027a41744228211195a047c0c392a52a5251dc71681950d4243d45814195a1da2dba0c3c187272e274a0c3ca0b1146282208fc5e31be243e430786fb241103ae00b859b032a006400f82d100d216bc2bd963b0b6e220443a80eb030e4d4c952811f272e1a8487a83f71819047e1d381a5182231241a6816101ae0f2408f8c4d043a0514a3b91d504021c8c6d9418781d6005c2cd857b2c76065400c82d100d2310c9cb81ec81d7005c2cd857b0b6e220c82e888120b258ec0d0819505a201a41df8f5121f234cca9c943b0e46183c09e813f017203ac9a992a52a5251dc0c38b6318160e6c7c981e9196103ae39182d110aa03aa0f6cb6327b22802075d05d0f862d8c50080eb1a2e08ac9fe41878792080419d4017832a006400f82d100d216bc2bd80170476061c451848d041a38a42db41878b5e0b44034801f0032065400b823b030e4a9408d935327a615ec55c81ed1dbe16da0f6c01f14ca0e9c0d2857b05a201a44408883111a21d482e88452c36255438483c905860d340b0811f157a08740f68010830f005c2bd81950032007c16880690b5e061c11d8ab511461c7c246820d1a1616dc3aa88831f520d0c3c389c284772a84451848d05362a720c3c5af003e0b440348187046b0f4435088a3039b342c87e873d0a921d44a37418793762ae476f845a802f065400f81cd147a007c952811b27a6)) (q (ReplayFast.packedGroup 6 0xff40ea81170076158435440f581ea05240808ded0e2a30e45bd93b91771040607a81011665052600e877f02922ccc0ab87150756009caf883df115220fa0a4c0f50203165c4fb804f02e903d604b80f51bda1c54158965481eb165459984cb01ea04040138c4324ee041c46f41018f96310a07ac4232aca15dc07a80eb179a0ebc00e877f2be2441a07ac57701ea427c4728853184d03d600e877f16c22f5c14f95c681d7418c0aa87fe813f03ac6114097812e027c2cb80ae813f027c56693d9139a027e04f8c97012d027e04b83d30b5a03d40808b330b2e3854440888310ea1f0caaa809f031d040604b83d30b5a05240ea8b33027a040470a4149942203d62bb80971666165c70a88830f8603d4aaa838f27b20456013801d28f635445aa8b5f075a35e207acb331c2a223442280f5144217b404b40f5966638544468845012e00744eb8d5f075a51ec4fa409f83aa04f407a4097812e37b40b281491902027c61d409782ca05240c38115004e06546408b8b0afa025c5e383bd04260a541ad81b31f51065601383950afa31245da8b7527be0ef410993dd0fc61f6c15d82bd11ce302c3bc815507960d4c9a24115830e05940a48c3b08462e2c08a87f118fd061e0b281491902027e04f8b8a82cb28b40a4c149030e55c40b28599003a21320c7c01d27b22d5a0b2c01d02ca1f0c4418e152ae22f946f68c00830f052459c9571003a027c5ad4175803a2fea0b2d5551b3a2d820a4c149004e15dc36c8e06829300744fd85770e2a108c70341319b56413c510412791763852080c88110ea03d622791d481d70a4caaf40918b2e0242058cf770cb501c61cd8070803b15ec058810101d60b440018359003a006c2cb802715ba56e410980030b6e220c446880f20ba21146de839b2c364e649ec8709152e26bc9e38595074e048c83d40b1917a000c21582d1003a006c2cb85b711061f0c44088e7073e04040758003004e2b740588dab01ea4cfc4d6410181d60b4400e801b0b2e009c56e810114b256e41d78cce820303ac168801d004e040445e8a64820303ac1688003003a006c0138add00de10ac3a389a681d715ec0754047996219bc02340eb803a568456e408d8262302a03ac5710441010e3da9370803b000c29f801d0086000c046857b01d605240b281871666165c2db838d07aa04041ac8123074e220c446880f20ba211409393c10aae06fc04595b12a120d8c11b81db00e9049e4468845024d059600e804314790526075801d0086000c046857b020205240c38b330b2e059470a86cf0b710596441888d20ba21146af83ad136505260018a5714c612dc1d682a511ba14cc53040eb803a010c001808d085629640c38a9d0b2e3a249538a96808702340018575008501d6a4f961a8087010c0758074808702340218003085604040c38b3300ea05246b493c0829304c46058c11073603ca098c3b7029a4f3a03ac08d000615ec0c38b33020201d41d893cf029a2d9a03ac08d000610ac5b94043811a000c0218101030e2ccc2bd83b1279e053403a40eb871a03aa080c123074e069416183c9020238aa03acc25054a218a021c003011a15d403a8cbf0a662ccc0b283d10ec20d6409183a7034a0b0c6ba8e2b2a06010a03ac003011a00742ba83590b36061c599807500520ae40ba859b1102220c82c905d267205243b5813082eb38542dc84b7188d04c60288c2480eb0234599801d000600a45bd83bf1a6653449e7872302622d8a014c359024659d4953953b2bd20f340ba80290a8e01d20c3c533000505962cd85b702b7220482c93391811052617b8c52826304f46b2410587320622049c6a10de902362bd810502ca024c358863313c2166c2db888320ba1f0c44081a101fa0e746598b751a1e06bc3b6876f011a1c3c27085550c9e19cc40f88a6812705944f08165020a166c2bd85b711062204001835901fa056c0498b3302620b0c31183c9268e2dea098c59b0b6e220482c9339110641743758b6f16da026408fc4b7041641942f180468127056c08280fd02ca15ec001835904be140c08f8131073e166c2db888320ba1f0c83293fd073a345c6da85e30126023415d814916de2da41df8d3321f21c2c90541498b3616dc44081a1076e4f3c6c1883102921e9410a415b820a05942bd859b0b6e220482c80fd02b62ccc99c873111050596082859b0af616dc446884527b243b40b2863314210596082859b27b205863d788151461056e86a8b7282632dec5bc8b631f5212dc43f96468253014451a4127853e0c14a84411f8e8a056a082c01d136a000c08293d90b2e04662998b32820b007451e40eb853e45f206cc29f1379031e0a68d48814b0b0c0ac801f0231027602d9520805b142475d401f8356116200ec003003a00b40018359003a00cc93a81fd003d00ce38c8164803f00746a8800306b216bc06280c7023214cc65a85471666108459084c90b2e007c4e58c6310f23804a46402d832246ca00fcac927b2271a00ec3cf05a2000c00e92a7274e41a40ab855701b2417c8ae80332b6e0d64aec87570a8e3edc7bf8fd52682494c7e2401d8006007416181551aae0d2c0ac906327b615840628119033a04141fe802d0e9d007600183cf02ae007459984230af616dc446884511061f0c44088e7003e2b448438ac4803f4f7400f93dd053e) (q (ReplayFast.packedGroup 6 0x553c39b87530276024c33a84a50af616d40ab888120b201fc525429391de32fc1d1829311de4d8c5368ba9178e319c4a94293852623bc86a8b33074632fc9b182bb0b620b141dd8b31125e04443e642c5951a245c5578a5d076a084c08a42bb84c2292a149c8ef21aa32fc14982a18b5e177c2a4429382ae24ba12dcb330af625e4604825b076a2eca12dc14706820af42cb831b04b620ac43285b5119630ea147cd0b272e1c8c4bc8c0909f22a62144c2ab212909fe20c93610ba61c8213dc799181109de3cc88b284c315ec3f341b9a2fe4d2c0dc40b19c3a02c442c423384c21e6c119426792ca005c11942618f322f8a12dd0a523a909661b59616847f08fcaaa42358f3208d210fc799060d024e9cb821f0125091637087530f01090e3c589d28477044c5ef810d0222284a11cc4cb09d108de1b69424843f087c2a842358f2a2de2119c79517c508be1a283af0da508b600e8962845753144b942258b5a1e12110cc7f2ae22fe210ecda91885086644182150f860eb4aaa8baa842b0e54441956b111908466d48bb2835b0fd45f741898af60ec42cd81a10716569cb3485b904c2220c446880920ba2114a5682d727f504161c8857b0b36062408284d928b5054e441888d20ba21140d68152814b0d2c05242098f2a13aa0d6c38b035904be9a9812e840b160ca7441f58f32218a0f4c3a30add07962c0850483b30e8c0ec416982ee05a20e4c7990421055e0bb82668243172c43841198446006200bc177002d01a6168806880370b4400d40a38146086202cc17700b103860bb80e0801f11ac00741178b4217d208ac39705c903ce3cd84ec81bf113424340918f3635e2023c5271665006629f804700322e2a023c019008e045406f80f307460d6c65f93631f522b445628091213d03ce08a957113c1011e00c8116807712dc63f40198032037c00e835b00760e8c65f804726c63ea4ac98f7f0af60e6c59e8bf705ba1db458080919b322362023c01902ad00ee00c803b155e166c51693d7096624c200cc54701be00ec00e80f30746011c9da87dd0782564c08c835b0aee132c00c8e151f523dfc44182dd05b653ba00cccbf0aee2b7470a95a111022a1c00c8a76808f14cc07980df197e15dc01d801d1666049cb068b330122011c2758bea808f0e6c02881e5008e300a079c1191b6e165c9ec8e151106417401d801d0466049c70a888120b24ce42bb89f5073656840798add272e27fa048ca83150a024453d40df81be04845b940df8242037c0e488b307d90796253910c839b165c2cd8a9c831f049c62341218242073406f8b810af2166c43d8121022a220c82e853f031d073608b8121824226140e441878b32061a0e4c0df1649048644b812083872adc0938a84835b0eb41ed412181be04820b2ce1518d1037e06f8b7302ca037c01d81c9035a149c2d4801d18762a645ee839b22f64f0484f828d18122ecc2ac88d907560a540e141ad839a037c0d6853d1c4a30b20d6c1ad166507360b280df00760074440888320b241740e481cd03ca149c2cd94870b5200749e08bdd213e2ed20f2ca79213e14a454d41cd9666220482c81cd003a037c0b281c90b2e521c0f481e483db481439941e9a72e2eca0f2d33917ba049c29f8c0a839b037c01d801d14f2049c29f8a9a8393037c01d81b39c1e1e7a0cec57b0eda1c4c6234165803a00ec06f902502ca06741fd41ad9c2a30ea0cec6b1204a11ac440888320b2239c6218a99290e50ec6e093ad0176183c0ca88b10a52239c82c95391b82068459985070af620ca0cac6530d2e207445a41658076037c812879f01bf14fc06f41058af6041206fc03b02ca067452e801d01be06543f440df8b3615ec2dc801d07220ec40e480df07be065441f419d82ca00744418195a0ba2d6c0c7d09f171505960b2829f10c5061e1d98ca282eb4e5c53b41658076292a0abc03b155d05563488a6c82a7427c503415191462cca099c2bd2a024ce2090c03b154d045e01d8a5c822b00745ad40938d421b4404985ef10b1031e19f80c681eb00745fc40eb875e1c5c88b8a6881cb555461d409f8e3602da04bc4030d45013ea9b8df51ead00ee29f80e5012e03ac5a0803b009e51ec08b8b330b2e0cb408a8c2101ea30ec19f809e822b040408a411781ca025c0758b410076013ca3d8b330b2e15ec1968d51194a04546108c3b072e0eb48868d79172904565c18c1918660a7c65b40e5809e00745fb409f987610445c5404f81d6025c196804f004e51ec5a080e5179230f404f8b8c81cb03ac8d9804f004e04f484f88d910ea52248ea404f812e03ac5a08b330b2e15dc01d8d51194a16cc441905d009e03ac6a88097065a2d045998597007600745ee9183070e0bdc08a403b8076039207acb4f1d122f02075c1170b32025c075802701ea1fd45c58c3b178e15ec1c982950766441a08bc0f5190103ae07a8097007603ac080c4ad18d103ae07a809700761c54599801d0af632045fb839701d6040421185b88203220444188e720ba36ac3b78c190ce22da207ac0f50202045c07a85771c1204ca075d06302aa0d4c075855702420b540dc4133812e0f3c2cc801d026616cc441888d20ba21149da801d02a2257c9cc8b5682a300741d981499abe2b0a08bc09701ea00ec080ce09004d00eeab2803b02a218e40a9403b879e) (ReplayFast.packedGroup 6 0x2240db40bf817e149c02181cd02ba04ec0ab828f1881057602181cd0d6204ec07a904d0f3d04ee29f80be81eb006c070860b12ed02fe02180f50046057409d88a3017d04ee00d8019187607fc4bf40f58086383c07a857b00362ccc09d904d0b6e220482c815702ba04849cb829b0d39057670787a082af010c05f413b81ea04ce00d904d0031048600d818e81eb010c2bd801b01c21b140e682dd1106417407a80192a9103d600d804305a215ec36281cd05ba220c82e895f166622cc1cb81270c16067454d946d0f662ed205fc0cf003618f205bc2a5053e251a058cc8f1371028e00d8019127a4f6447f4069908a09b2021c06926ae028c2d6801b003a02c403480430b5e4354196910f016e2ccc2bd884b0d46165c42885b9024203d497c81a3110605a41058b5d0f86197405f41218036006411640f5803603d2058c0b100d2010c00d812102d204cc86a8b3326ae006c912859702c104ce93a8595088646ca090c0690162525449740bf8806345c04582c4816301a41e380a307420aa41f540a3a1aa083405180511595028e0218b3680ff006c6a240698a9a006c03f80b1004e15ec1e381690b5a105c0bb80690086489428c8881104e53143c18723017e08244df83c70b5a105ca6287830e46443c32a80a313b102fe4f886551849028e1d080a2816301fc0bb806901622b7453f801b11ad01ae00d806b017e32aa058c07f0162008c599857b1496006c7958adc8163006c03f90d51666165c2bd8cf501620a1452e801b0af6165c1428683169902c602180b1156e006c2d780cf049638d4a938f088163006c28c888120b23e445e540a38b5a086a03fc92f26ee01fa049c01b05a214fc0e1407f80fe0cb4051812100fe009c049801b00324be448140938036006400e86070086251c482819f0426010c9ee87db26a208aa03fd0d50036006400e806701460484109807f0736265441d809312c501fe00d8019003a258c021801b0032240c03380a3073a43544ca8121042601fc04982d306a202c2090c01b00322502058c1a1132e19ac14b8227201d01fe05190d50f0243a4391807e8147006c00c895280ff006c00c8903072a019c4ca807f01261fa41b282132ab24df449d40938776028c4b6404b8036012a033c01b0032245a025c637092d010e192806721aa2ccc1d180430096062c049936315ba05bc00d80cf29a6292a049c0670096062c0218637019e4354599801b012605bc77786271211024e41d806780ce010c30c406780864354090804b00362ccc1928237019e05bc7828f530c6e05140a38a77244a26b2025c01b0d8e0072021c01b0d8e006200dc0431b261e6400d4029a90a58c200dc067008600a400d804b0466065c01385ad006622b40f18359011207f493a406780ce1d8402180290036012c1198197046a009c01983cf04ce0c741ac94851db1019e0218029003616bc0cb821f07de2ccc2f8815c8087337c3cc82ef0052006c54c40298f3200a400d8de08053006c7be801b0086342c70e873700521294033867504ed019e9e085631a161cdc35084af016100a60218d0b0e464e5c01480030a662ccc00d813304f5010e01480030036010c2a387990c29010e1308adc80531e6400d804b17b9006e00d8d93117a006c02582408037019c02580930c66009c65e80290126000c1cf83552a9e2b74130801b0126000c0338547058d006e049839f00060d54aa78add1f224164440801b00ce15ec16585df180900a6049800300ce0e7c1aa954f15ba3e4482c8881003615ec16580290a8e0b92014c093073e000c1aa954f15ba006c0e080670446010c01482428127019c025883880cf019c14993bb062201a2033c09300962d6c033946d15b9019e025809305ee2d6c12f815705de033c14983c70242435423782a102de487c033409385de012c53f82f705260e8c1e3804b024206fc56e8d0b0d420ab49cb80932a9e1cdca1282451eee04ec33d815782ae258a0dfc2f7009644640df815712c106fe14983a304460a5411f868f189e155c0df87810e6e0bbc12f80cf01820484025867505f2204c252941b106d0be633a8efe85ef32fc149c04b05261b1c0018b5b05260bbc001804b21aa2ccc1928add14fe012c17b4293917a0f1cb37804b16b6012c1778a7f00960a4c56e90d505ee2cca149c3c7055a1f749cb829285ef010c4fd42ef80960bae6a8802685cb1e2c5bf415d8b2e057216ec8b30b6906fe8bf934b037d012e3c5804a85af57fca6a404b80962ce216ad3cd2aaa2e5a165c59709c90b1e3c58966858b14ec80d404b8b5e58f40258b36847f3e4406083bb0cc104ce1db814d0f5a371a051c1a10265012e47780a30642272c47790d51666028ca62823f125e012c57f423f8146347c391853f236604f411f8b30857712b460b429386da1542051c0a30ee223ba11bc74106a20f1c394876926c5028e4778121078e028c35082ad046e47e2051c8ef21aa2ccc051829302de292c47786c7019e2b740608eed028a18ec0218920852723bc1ad8a4b11de164c86a8b3301460a4c5a68ba913da15ec72293388527435410694870fd20eec0d085931596010cac382bd1409028e47783a315820a4c56e8a4b0af614ec4748b1880cf028c2ef942f21661064033429391de43541068b33078e0e8c65f81210526342c3509397055a))))) (q (q (q (ReplayFast.packedGroup 6 0x741e8831d0006007c0218dc30b2e15ec052809f1531029600d874a813f056c6e1401f874a0d2c00f80a505864a4c0ac85fc8127012c5fc804b00d2027c02580930af601a400d8dc30b2e212c2dc8883110e1f0c3e080a9015e49d405c8391191e334c0bf81af138102be025896300d2012c6e1884b01520a9446e83ad28f62f52054c0a9009629fa054cdc30b2e15ec03483b107220242049c0690096024c04fc65716b5024e6e1904d00d2165c02581ac80d3012c0218bdc80af012c0138057002e019e0338a7e80af012c56e8057075e009c00d8067131600646e18d151c6a2372033c8db00af012c01381568097019c00d804b01260d1402b8d0b0eaa3ea202bc04b00ce05dc30c80930096006c2bd8057244a34ac79e83ad01d5015e00d804b03fe015c049806900ae2ccc2938a2c8127019c00d804b02ee010c04988a31aa24e5c14d8b328127019c00d804b02ee010c30c864280d3006c2cb8ccb045e26a2033c01b009601a40339225015d019e02b804b00ce024c5998dc30a4e0d1400d857b03fe28d422389e28127015c2d7804b00d249d404980c5003603848d9813d00ce0d142cb80b1013e1cb41fc846d110a22343a082252a2e4a3c3eb88450d4a06141f080a900da0a7c29d89dc815310140548679058902c61a2801b0f26221444687d7108a060c1f08111054a28d2049c04b02ee48b4034c0670096006c034857d1a564894a0f8dc3031501a6025806700ae01a45998527003607fc08089b680d30d1400d8ccb0161019e021804b003601a493a80b90af6019c9128dc3102101a6021804b0036019c9128dc30365012e02580690c3201a44cb80b700d2012c71e9275017215ec04981bb017e165c6e18940816f01a405b409380d2010c4bc40698096015c00d80191b86024ca628d51072e01a408e853f0036049c0798e251261047600d80191b86049c29f8a2c81e7006c4468219108a1b72068c53f1875024e025809300d1031e1d682148127024c063853f05a2006c11040c78126006c00c8dc30b2e02fa049c057146251ec00d80191b8615ec2cb8057054a12dc2dc853f02a501a6021853f003600640ae8dc280cf010c02b8a108097024c034805701a2012c451946d272e2ccc063806681a3006c00c8dc301a2049c29f8aae81a3015c00d801928da033c7828dc3024e03f4060853f13dd02de02b8902812701a400d80931b86006405b816900cd024e03480570b2e024c71e80d10af6006c2cb85b917b223d2049c59701e6047405f8092823b006c09380570a7e26da079c5970af60e2c02b801b076203f40488a3081a323cc05f891c818f165c1c5801b018e03f447e40bf8af6006c25b82a50c5a16e204bc9b9135a01c61d6809080d3010c034801b0c8651b400c897880d3010c034801b1b86006449e8913100e25fa034c04302c214fc4bc405780ae02fc00d812500e2354464b94c51666165c2bd8097068a1464396822f111a01a45a4409780ae04ec4974071824a015c05f838b003601c41a281ff01a2011c00d80e10af6010c2d785190e5a323c441888d184a41744228741044a1db43b783e10e1219745a8928f012e0472068cb8b0cae31fa038c071008e01c402b813b024a02fc05b857b0716006c2d7859701a2251c44b898f01e6255c04f8e3d11ba16e41d68883184a41743a08225251e1dbc351865d08060472079c01b0539034603880570276049405f80b70af60e2c25b860b00a20244079893f075a24dc09c893a80e3015c09d8125017e02dc0c48b3301a21a3c4a089970af6006c25b80708313006c2cb8127128601444cd4139813e006c2d78741044a4a3c34786a30806047432e86d6824b015c09d80bf1b8624bc07ac57b0b2e0e2c00d80e1068a1464a1780ab0da6220c446810706c2208c82e884505c61dbc1f081db0cba0a4412b40d7824a006202bc0d701ea02fc00d857b0312015c2938b3300ce0d1428c8fa9111a1d544228d0b2b3a0f8202bc01b0312006406b80f5017e0e2c2cd813900ae149c59980c712a64e5c4b641898af6035c07a80bf0716006c826946d1b8603842cb81892b4616e444688450dba14fc4864189803603d482680e101ae51b405f80570a7e254a06bc0f5017e006c06b818900ce38d41a295ed03170a7c1528a628313006c00c80bf027202dc0b4ce3d00c904e6665804681af03d405f801b0046413459980e10b2e32942bd85b91106417409c853f01ad04e62bd838b0762024459b40f585a2006c07a85a90e7e008c36280190b2a36e4146836910d20f8c43e9165027203fc2908531247504062bd838b0036166c1d884450122427c63f40f5966602fc00d80f50032049c557801b1996264a07ac0bf01ea2ccc826946d0b2e0e2c00d857b024e04042dc888d108a05a436e8a6e82d3006c0c48bc681eb2ccc05f82d10036049c03f80f50386195c52f40f58036006466583b112b901fe82685af00fd02fe07a8527017e010c09d801b187607fc4bc40f5817e16b402180f502d24f046204169817e04ec02185ad22f6347c391825a823b027c16280a702d2047476c416998ae14ec2b484c92b9503d60218b330b2e1ac43cf8043017e2ccc2cb813b01ea1ac40b482d10b5e50bc055811d096e0e5ca2d865d1b3e0b120b4cb3302c3010c00d815d824e30ea09dc3d30b5a0b443b0801b0032) (ReplayFast.packedGroup 6 0xa402c8b0b00d2166400d857b0b6e220c82e8397196219742f2888120b2341c037804b039d01be1a8801b005207fc9e289d480d3009c0348311016d01a605b801b005207fc0348b331b860404293801f19162e5c0ef805080d300a400f80590b2e4134075404b87460b3a014c92f009601a4099806f004e006c00c8089006615ec01495a30766006c694872f148500a60148027003600640448217075229040d2809e805301bc019802700360064044857b0b2e04c452183b3004e085c1d481a500360f2401482ab2b4643ec3478289011e42641008203000e23442fd8bbc80530ecc0148a4e80df006c00c904d004e006c00c80890066023404a8089042e0ea40d2806f14f2027e091834b252600f434f408d804e006c00c80890066023404ac7c9003e006c54b961521ee066a046c2d1003600640138089006601bc29f80a480d3007c0258027003600640448ab4809704cc2bd81a10066165c013801b0232097c07983bf29a2012c358808d012a33b46aa95a70b7201a430787250176220482c95390296141c2aa86530d2e22bc16087a3072220c204ac095006603cc00d94d1057501a600d8033077e165c013825f00d216e2046c09500360064013804b05561ac401980f3012621ac1df94d10342165c10b825f0f92301c256819b1b0234a487d888100d202f405d872b0e4a416485d8bd12a720dcc1ac814b0a0e458c8ca8555011a1c2432981c6812b006c00c802700960aac0798033042e0f2485d88810a7e0472025c03301e6006ca68809500960414612404b812a03cc00d8019034a009c025809f225a218204fc0270792006c00c821719da569c34780b905160a440fa404b81e6025401383c900360efc01985970032085c12f80290a7e027c256804b18e5027e013801b19da569c069868f017234ea04ac03301e6006ca6883bf0b2e00640138095184a12dcb2388ed1b0243ec3918c0701721a3c305866917a2036c1ac8709232a1d7c9e381930a8e3e0a04ac0f300660efc00d8597004e00640378cd10b7234a4440872320b254e409e8d6517ba009c00d801901e60efc0378cd10066165c2dc88811a524164a9c8723027a3594049905d0a7e0484305895e811f0aac10b83c90eb20a241018f730cee0952037c2a919f901ae156936480af0ecc36940338036370c00c402795ba01ac02b803301e6009c0378047003648944e5406f8b32006c2bd809f0b6d01ae019806b01e6006c00f805700b2009c0ec8b3311a620ec57f406b80de02a407980570066009c023801b0b3208bc358801b02ee003c1de85990af60e5c65885b721f2589c4408887024a1a5434987250a761f0414a866f185a18542e480ef00d6025404787a7057e1334084814101f101be079801b00ae166401980270af601bc2db40a98066009c07985990036015c1fd8881111a239c422878f1972310204fc01b11061f0c26d80d680df006c446884519723dba02bc0f30b3200cc013801b013e015c05489030afa08a4057894100de370a057c01b27b101be00d806f132e26242cc82230bbe04947128982815314fc00d80191b8600cc02b80f3004e4db42bd806f024e31fa02bc09f01e60ef42cc801b00ae25e4054890280af03cc00d8033004e00646e180d100ae210c4328e251c2a02bc516853b1439034600d80191b86284411c80d0824b0e5c1de88811106239c82e877b0ef21db43b786950d261c9438887f6813f027c49787f50065027e079801b0066009c04f813312f20a6402b883f20ba04944c988e1096614ec4c141258036427a04fc92f0d8a2ccc079801b0066009c04f811d111a211402b8e091875047600d819b02c904066f681e881e7007c59c40eb9722014464440e1803e2fb206bc1ff145902fe00f8bfa816f007c62140b1803e006c48f8a8709b607fc91287c315722af444185251c4a2a92057c01b077a165c054c299048d00ce0198a4a814b006c53c81271535027e00d80d68127166c00d912a80d30e5c2cd801b1102220c473905d0ef61de4658876d0e561c94247406784762842032c01f0afa15dc51b405787161b72025c3bf0b36068400d8577099634cc6c190f9252e1cac05d81948087007c51940298716024200fc01f00960bac00d8029003a0e9400f80430f760aac33f84fd0945010e00d8029003a000c6e18add02ae0ebc14c803311ba12cc2a38aa28067006c3784029809600a4175801e8053007c01481510096010c019890f00d200a400f872d02e9010e03480290066007c0a883b10096006c2bd8e1f12c500ce00f801b003251b4014c04b00cd007e00d805701260074001802900661d8402b8093003600741e8831d0006007c0218dc30b2e3094032850b209a3104559801b01fa0534308857b0d4d019644090592672293a019c0570126006c00e80030052006c049801d1b86165c01984b71b2900ce05280570126000c0198761003600741e8831d003e370c441809f096e0a9465b905d0f86006c00183590ec200741e8831d003e0e943b98065135a07246568db520921974333865f06fa041c9ae84f51a0a0c5400086050df607b204fcca5013d029602b8093000600cc3b0801b003a0f4418e801f1b86165c8268ca51b2a027e441905d054a32dc0328339151500ce02b809300360074001809f00530d640198028813f1d8402b80930036)) (q (ReplayFast.packedGroup 6 0x36448388025157e2a8418280f6804b006c009801d004e363c6c89071003215ec07e8013000600cc00d801d004e1f3c00f8c5304ba3042009c01315e1008e1dc872f096e34a200bc00f1369004e00d8013002e14fc0118599004a15f42db88811106239c3e184db008600ec023801f00364f7446440438b32006c2be85b711061f0c26d888111ce003c00f95591a8e028c3bb8dc2804b004c0238017004a008e009853f0046004c00b853f0086011c00f801b244a356c4ba80c71301010e0078397003e241c50c83450af60142012c597001e006c2bd85b71f6a220200bc013001e006c0128017005215f41ca8351008616642db88830f86417426d88492c52022c083803b1962419404d865d0e124f64027893e8087004c0128017004700a401d8023008d00ee013801b00d6370a014c00f1395005e00b8025803600a42cc8025007615f42db82e10afa166400d85b711061f0c26d89788077009401480570af60162014c01b003200940148dc31666012c9f080fd016100a600f801b244a24d2012c53f0025008e00f801b0b2e48949ec89488033003c0214013804e006c2bd8023002616642db88811106223447387c3108a00941ca806509b62124aaa8dab011625bc00c8cb12ab219742a9881b1815009600780131c122732011c00f0af6009c00d80130b3216dc441888d0f862114011839509b62124b14955501160094658955925f619742a989431036044a012c57b0036004c2cc85b70046005c170801b0af6004c2cc85b711061f0c072802380261664007857b004e008c02c80251b8600a450989e31f0204a2014ce090025008e01280328027008c0098032804701a400d801f005200ec3f288e50046007c00d8c5880d70aa41d085e91ab501a6007801f003628dc0ff81270066241a032cdc30066006c2be85b711061f0c26d955527b2250a02cc38b001e006c0c3834511e9015e0078a1080a3003c00f801b14160eb436c8ca28053007c00d92250051012e007801f003628645bd93d9003e388201dcdc3001e019400f82d4805308e44ce4025801e006c09389cc802f006c013834f0031004e007801f13a608e459e400f80d2009400f802900b2009c0098687001e005c523829f158500960138013004a183401d401380fe004c03483b3001e00a400b801b109616ec44688450291004e0348599004a003c01480170026370c599810117c601445ab4013802601a4012800f0052005c00f8059004e006c042803b00962ba2009c0690b32015c1d9801b002622344228d5f0052220c82e800f002e2d6c014801f00b2009c1d482170156291c27181c880d3007c014800f002e2bda02bc029002e003c0128027079e007c02c859502ee006c01d83a3209a49dc42590a310d2022c8b281d101724f5456182a315e900ee0148017001e2f72012c029002e003c53f803b004e007c0148059004a1a1c358800f002e097c00d80bf0af63d445998525106e045c5ad403b804e007c0148059004a1a1c0078017003600ec02b8a87150229542cc83b30aee0e3421f40578052005c007803b17ee166c013801f005201640128687001e005c00d8dcf111a21148768b5a807700a400780171482009c00f802900b2009434386b1001e005c12f801b00760efc2bd8bdd16b60ab41cd811721f232c425288370d1e1bca01dc027003e00a4007801700362f945ff83a3055a15dcb1d936517ad00962bd800f0052005c00d802500763d446e18bf9100e2d6a01dc029002e003c0128599003e01645428051209a2952012c01f00b22a1c6018807209a2d82009c00f0052005c00d8dcf0b7612dc5fe400f8052006c00783450026166402b4013804e007c014805900260094343800f008e15ec1a2801f003614644468845070a0f82012c0270052004c358800f07160d1412f801b004a16641d98cb911e220f441f88e720ba4e3c307857b24b2124ca564025803e006c011c1ff1901004e009800f0052008c65c884310ca006c2cc857b0b7214ec5904023804a007c014800f191203840118345003e006c15283e1108621942bd86570baa16e2012c029001e0d1400d8b330b2e015c0148597001e0d1400f801b004a03d41fc81b1173500960148a71001d004e00d8029002616640078cb9108621946e7803b0b75004e0078029068a006c0ff801f191e322a007c06b008e01ac009802500d200a42bd8b0b004e003c156801f00b2006c4698519110a1f5c52183a30b2a49dc1f2886918a2041c19e94f107f901ae009802500d200a400d81ff1616009c007806b010a2ccc0808a4c80d71834547402580d200a400d81ff0af63d4459985271661004e58583a3001e01ac013400f872e006c01481ff0af62c2c0348599003e016401385b71962220c32e905d0bca1db4388870d00262ccc080800f0a4e2752007c599003616dc44088e720b205dc00781a1287654e49d68dc1017604fc307864d099d004e0098027003e00a402c8b0b072e01a4658865d0bca166400d88d3184a01445624013872e15ec00d80690b3216dc441905d004e007c0148059161632c432e85e501122ccc009852700dd004e585801f00520164034801b004e0e5c65883510af616642db888320ba1db444088e720b20f0ca1d9539275a370401293470ed602f405d813f0c1e193416480e7002641f2044c027003e) (q (ReplayFast.packedGroup 6 0x30c109804b001e00fc0a48a8d076a14dc08a8aae8277030c025800f007e14b42a2814902de2ccc060892f028a04ec77640c3801e14b42a28149055a05444918b330b3e003c156814b15aa2b9c0618083137d0546025800f007e0ab451f4149801e012c01f82ad029228fc0a4800f0a8a0ab44a98017001e368c41d814902a216249e687db20b2012c2968b330b3e00fc1568145038a052c0f84151801e14b45998545055a23e40a589f28293003c41d8017009614b4599803f00fe0eec0598151028a350c3f587d70291054641d8545120502ce2c4957f279901fe007804b007e292a00bc04b001e14b45998545007e0abc15680171b4620ec4f0807f147a162462a93710fd21f0caaa8537128501fe529893700fe2d4a00bc04b001e14b45998545007e0abc15680171692294c49b83410b3e030c22889e101062d4a00bc04b001e14b45998545007e0abc1488a5d0182167c5628921002e030c568808313c1012e007804b055e2c940a980b302aa05440ac81578a8201b40ab41599bfa390c2a0812c82a3130459282af02a602cc6fe815102af15144974155aa0e382c15681912445012e157815301662c941568155019e012c07cd103001d012e07c8dfd0d1e1b7c3728ecf1d9a11cc56e89cb1496012c5654155855e2c940a982ad1bfa2b744e58b3914962b2c2c394f32c31054e0078059055a03e42a2892f055e4284a9d95e9055a01648af815300da292c2958b3302da3ca20a9d0a102e639220a8c17700f201b4720414b8282341c3f587d7028a07040a4c1770a8201e40368e63030205bc29b85f708e90506009892f028a150407e8079027f01b4731413b855a033a089c69b022504e6312960082670a9459b413188722c62097c435163104b62548b18825312d458c412788662c62092c4311631048e2178b18824310b458c411f88522c6208ec427163104662098b18822f10dc58c40ef858603ba06dc34901b500a60968028811b042404640a9831a02a2081c51b0205013e2f9804e822b160408a41139bca0c52088c34506862ba2086cdb112510426296800e820b3a047e380dd1df9040629b85c10b7e4c5a07ec0590a5a20ec0b740f99496030456e406d80da2c6207bc095266a1bda03bc009001a01da05dc0bb163103d60aa81451b0d03ce086810f16b902b682f81d5235a02b46f58f6c815b501490180ac817702ec9e58e9b085a3ffa077c34d2c3903ae5948b18812b118404a8b1881cf0fcc58c40658cfe0192072c2b705b20ae2005c4190ba6174420d800b001a426a035c499123201aa070c5230811036e16183c1040d035e1cf844081a746cc02d9274810f021c27840d1a17a1072063cf4502f23c72062c537081102fe0a38a8c8137026c1398c1a80ff162403f40bd89ae0b340b6408997f20434044409381261acc35b86bd207d02ee800900708523a7a05bc63f0c8a3792058c9cb16622ccc4978b0b015f132c13e40ab88924992054c4fb0d3102961b494a2812b0254631868b19ed028e85a805c813f3d240bc8f20807700ec865409b84e6050c55440979a7a2c2204acc63012a10cc2128eb4812b3aa421690128127410c82086c920710246108821d1771023e2ad9254811b10649b086251a5d02265fc8111146902169df85a507a60a9ca6c812e80ff0efcb1a407187820d441cf82c30a2607ec979402b8b1a00aa037c5cb289501ae24c8e6302fe3c32034c145028e2a42032c4bf0df101766938c9d02f234fa02cce11001d015e7d18e8302fe3c8a028c5f30bf21be2027c4572261012e06083bb279a51e44634003800612e2023c00305cd010ea6280e2807714d498e403387661e346cd40298b4e477c92e8df6804f1e2454f402587a24cda011c58f25a500862459320803f106430f827e803b49a40ea83692841006e0018c7c80331e5c3c68abe802f0eec0d08397029a0af439781cb273e1fa43f687eb1012205c414826904dd004e2a2800f966a000e00d8027001e004c00e83a5042e005c0d383cf282e000c96582ab0d964b1c84a828b00ba5204062865d005213dc10b83a502c6008412940038af6007c1c880190766004c00180330b2e024400d801d002e1c0c0b58c24803f006400d8013000600cc2bd801f077217fa00fc01b0026007400180270f9e005c3818c088033004c00180330b2e006c00e80190046007c1d68346803f007c00d8013003a000c00b87031609008e00c83910af6004c00d801d0006005c38180330b2e003c00f8a0b00e228ea00cc0130036007400180270f9e02da00bc013000600cc00d801d004e0e9400c8023055600ec0128017117223ac6d58a42802f005c012c01b002600740018027001e008c155803b0af6006401983a529a2024c45c89c28047006400d8013003a000c0198597008e008c1d983468047010c00d8013003a000c01387cf004a15ec00c80331512008c54f40478086006c009801d0006009c3e7800f004a15ec0198597135e0e4404b40438036004c00e8003004e1f3c00780250af60064019859729a2024c612905d020a2804107811e8077006c009801d1356009a012c0270036004ca4b801c8033004c00d8027003a0e9400f8019004a0aac45c87e91356294400980030066006c00e80270f9e007c99c80fd1821009600c801b0026007400180270f9e00cc2cb801f1b1e) (ReplayFast.packedGroup 6 0x3dc73c40ada7c2163c6c280590a824e4c13180eb04ea39dc0bf8f16803b003c8cb904b003a169c2c78de7017204f4083892f00b200b403281810fb21f0407684a504c500762c785a70039029e2c785a7014e112c240808101f6057c6c280ac810f3fbc74881231fe101569a1837106d2169c2c78de7232e069c6fb808711a900a686f84f30051014e0298055113e22548cb40538b4e49a40ea805306d2535a0cbc6e10989009630d864b264e1d440124195825204b4636418d831a3eb20c7c18f1fe90306060902083271ae47ee4191823e3e3a0c7ce97023e3fe20c6ce7f023e3ee2012cd2f004a47a20c5ce7b02423eaa0c4cc450e262f820a1ca9d028630320c3ce7b024a3a020c1ce571976394a0bbcf1f1e42045c727417582ee05d409381251d4105de8008e9f025e402a0bace9b022e400a0b9c1271f5d05ae7b281271ebd05a60738fac808f1504023406f8a821062023c49d215a01bc41684650832011c2eb41658eba27e20b1c11f1ec105860b08c9502423ac20b0cebb024e4062085c10b204e3afc08f901c82bb3a0c7d8811f1f79056e7458fb7023e3f12085c10b202a0484756410b824e042a0accdd124d103267428fbf0246047c7e880c91f6504ee09d8e7e81e703cc4f0414d8662147c69240d781ae05347d78c951f7505360928cbb1f55052e7ce8f9b023a3e82099d11f0ebd044600b934881b701e4a0c40d99fee3fec08f8e9881af3ee47d6811d1f8d0306761811f2055011e2f78094808701e4075403b8c5e0ff445b919a805b2c2c05a800f008e00ec009801b053e010c06b8ad1005a278435f8f41158500b61d9810f29d61f6c3ef88e70fae3d043c68ac3058609e46ba834d1666548c2a0859d00f201b420f8779005a0602021c03b034e006c896800f00760b6415280b5008e137c009801b026e03044e88bf9008655c2060c2d91dae03044e98f411381030676b82d909be11d40608f7115ed0306a7587df10da07942968b32816b004c4974047801e14dc009892f0036368c01d81a7161a2cf414f8acd05b244b44e68df915e500ee009801b008e169c01d8b0b016a036c14c917b00ca2b9c29a878d295502d605a8b331616011c56b829900361c144df8013007636bc11c87df15a621b423d8204816b2c2c0238ad70532006c38289bf002600ec2d3852301b636bc3f288e504f245ec662878d15cd01962a0806c8037003c2a0801a8077566c494402b8a82003a00dc013029a0444497806d1cf2006c096803a80370194009802b125e01b40888b0900360e443ea89c88077004c0a6803b125e01b473f401b80ca0144088814d00360302032c01306ba003c0a6803b029600ac497829104c6163c03694191cfe008c9ca812d1bd6026c73140518a6e003a01dc0510a6e004c032835d00a200ac497806d022205345988b0b054a0a7c74583d70faa0b443ae87550eb617040008e871d0217746d6889d2192077473982f100760bd40a983e313910196009892f00da04440a68e7880a3130c015c00f0266053414884bf029600ac99a852d0da900ae29b852d16660a440a6806515ae12fc0a5805100560444089814d02961d8c148865d016a2b5c088801306ba1d7437b809526360a0c76d941705d2414c1c480d9161a24a457c8c131389036614f801b01b22b14609892080570a440a684bf02961be401f80cb00562c5c064c5372ba901960a684bf02960444009829101920d74296806503ee044e7ce8f9f024239e2064c291097e59ac34780650c3605340a580130a5a143c599815900da056c0648c9d022503262968b3300da053425f814b022203240ae814715f105763ae8e6482b701b43478111029a0a6464e811315aa051c0c287d320b2239cb04877d15ce3404ad541138506044a0acc9292b36249c76b86cb126a12444844051929e161402841558e0e175a088c1111615054e0738e7a819314b401f80c88223004c49783d9029a01b4745410d821a03de088810d15f20d04575405181ee1bdc02892c6829b004c03c413382662c2a0a5c2911de905267578c951d71050680f9029023e3b0209dcfc7025e3eb2085ceb7192a3afa06bc0d71dae2b5a019c0331875036e586829915bd035e06b82a3054a2b1a06bc8411625033e73180998a1239f2019c0e71861006e148829f0532006c5668adf139a526459e80330f1a022c04c8ee5097e2c9a060cb0d054a2cea059c533050101fe002840c80eb3e94742817d1e9901c63c48a92809714dc2a09382802f012c00784bf0b1a01c42e1807f002e030400782ad0b4a168c5e6814b166501c600b80130096003c01f82ad0c6d005e007852d00962ccc0a0807f0026005c00784bf007e0abc15680cf029a0f0405982c3073e0d2403a8071029204ec0a8810b01ae0bfc27f90ac80e3050415782ad01b657fc03840b3929623ec0598938829b033c03f804b16660504009800f007e0abc156816f29c2053431d894d016624ea067c04b166601fc0a2800f007e0ab4a70804b0282004c00784bf007e0abc1568151011e033c856922f1d9505466b695ff0dfd0506007852d1666050403f414982de35b48b68cc080e30e7c009804b001e12fc01f858d055e0ab41e082c300e201d46d3849e8277380492b9453215904567ba8c15018739cc06e8ef0802f003c0258545007e04ec484813b002e)))) (q (q (ReplayFast.packedGroup 6 0x10240099202831f063c0b580510026480c6d0418f82d6014401a9321081a173c28880a1021206ec8ed80cd031d06ee0d3818f802605ba0b5d68901ad0496092816b025e045c7ae406380c6399a0b9c13b022e05ca0c5c12102463d920aece7f02af3a0465d8e7c829f055c0dd814f02423b1a0abd0352056048c761414f997606ea076ce9f1d3a32ec75040e59ada038606680be814f029c0c740df831632540938e7c81bb142475940d986020c0c1d2933c81a32c5c059c0ad017d029e0538c95024e3a52053ce9302423fca02bcf1f02fe3e7a00ac0151d06015c0534041806202e40749303007213ec245847d01be06bc2e7804101fe036426e40a79f7a048c7e7405780ae00540ae4057a376004c3ae8057125d00ce0288032809b02e40748409080e001c2e785cd211e11a40d74041807203fc46a95e6802b00540208e83025e3f3a020c1092c550056070804102ae02cc7d8814f21723fb46bf80e52d1246147b48fd706320134400880321921f44068850301da1434053919123b64c2c79c8ee91fce3dec00a85d90b96078420e82d110f903466bf80d12062374406e8f0a829f053c7d840e19f620bb40708005083a172c053840682af388c6f985f32acd053e2f9962b21860014053840c80830104059ceab0212055a020cfb100da045c6bf80b301a203940ab8503014e145428b930b1fae3d9c7ba9623217201042f08fe906320134400880321921f440f09191029e0b4479b80f11b3d055e028807f883601fc20c40e581b203940ab841b00ff172c03f40b3925e039405940d1817203a423e80d1035e14340c1c41b08320034ad9414983063952042c0851d72045c8144141828205240938121202d06f60918cbb1ca906ee81781171d7506e65b9878d1721034606880e909de06ba0dbcc6f01ce32020dac13700d506ce28881ae83633c8478e811d1e35014e08f8052835f15cc018c3710061068e7a381a31e8905563ab864502a906b60738a8a834732547a140a3814624ba092ce6b1cce0494736405f834e04ac0ea805f1ba20f3c9159308819302b40d59080801f03240074025804a003a023c047001d01be037800e8097012c00740fd81fa003a080c101001d0386070800e818b0314007408d811a003a047c08f001d068676e800e8047008c007419f8d82003a041c083001d0206040800e833b47ec007419b84c6003a0c9cd2f001d00fe01f800e8323368c00741859bfe003a0c0cdf7001d0586713800e82bf4d540074159aa0e003a0abc543001d05369a1800e827b2094007412ba4d2003a08dd197001d03de0eb800e81db168c00740e98b7e003a072c539001d0366297800e81a3162c00740cd8b4e003a060c4bf001d02fe2e1800e8173170400740b78b1e003a056c58d001d029e291800e810b32ec0918ec08063003c0188545007b00ac03c4031801e00f401885450a6e04dc015892f00da11d464c403d806200f41bc837f27363c6400785450a6e55042a08d910ec2555c042841500da327a042c00f2aae150429684bf016e4c0c20d80ea8063003c1bc855d037a02149df93530a820084497939b006202dc00793bf00f235c464f812f1af900c600793bf0aba0f8c08d852d015a15046c881bd00621d840538734815b003c2b2837903e60754a6c8170814f36443b0801900da029c8918c9e810b003c29b800f0a820212053c1451a810216007855d07c6151443e852d0836003c2ae81bd00420de41f180310a8a459443e9557010a01641f5408581d60de41bf87510eba0cd40868084814334b4007408b8dee038c59640859bba32a408f8dda804f4de400740198032009c55040718e763b9a031cc951cd10166031800f002624bc0158109166601640a2807901fa398a02cc02b001e004c0848017125e2ccc041806300b201e441d80fd011602143a88e8b00e239bc528408b811602fc738408b8a6e2abc0388a4f0d7608f4528407180e23092042cec71cda01960a3807100d1018e0ab800e80ab058406040538eba39e201dcf451e9204747a1402d805a0f640ad402d81b200b42f3811f1ced00b67f787651ff500a600b807a803b37ec0a6401b801e004c131801b209a00b4a1680590b2a00a41f188692686028470c8ad7056237dc1e98053097612fc245803b24d2018c00e403b803616548268053005221a49a180a107c637dc016942d097612fc24580591c322b5c15883d300be0072016c01b0b2a00a41f188692686028470c802d24d2033429b887c805b14dc8b24029803641342d3836929b2075401480a704c500a62d3836903aa006c93680fb04c612fc0168029000e0152014c01b074e49b41b485a703aa03ec01494d903ae033413184bf0976165482681b906da014c2d394d901a203ac01282870c42337476a8b8f02ba00ec73b81911f1900ee36681928037004c00d800e803b038c06c401b803a1afc497803b00b2006c02980651ced00ee029801d0076098c3ae85410a5a449407590c702b100ee2d3801d074e4d0c011811b00b204ac35f802d00760ac478894d90492093c148805326a60214592892f2bde1504384915b00da054c73d8e83161a2cf423b9172805b0164072401d925e0074007806500a6169c02c802d011603b41e581f30e0a02048ef81d506d606d401a80b9027a03a43df87d7030a0cf405640ed86ba) (q (ReplayFast.packedGroup 6 0xc01880b901d200a4015810900a2001c1e581d5005e013423e81c0805f00c405c80e90056014486b85f3018211f42b98cf90a21001e00180e9005604240098051000e0164aea4007802600ac00180e9005e00a402080510042046c0f7801d2616005c08480350096001c00292030ca1012e00180b9005604240098051081a223c204875f08fa1d346e591b301a60caa01ad05f025603dc0b08373014a480ca9f8ad705620434043402f805e233a001c0130212000c01a80cd0096016690181d303aa0f3c9bd404b80a2004c084802b0052000c02c8035019a012c050801d2616005c206888f27061024181803f00ba0194a6c8847014a0ad406d406580e60434072405d815a173c066848523b646b428884dd079e55f40e94059819a0284985803924ce440420693830b9e016498a91da80b302b4919818106d257bc0a68136806b000c066804b005600d2025c02b00a202cc86b4035819a0f2c02b81d48007007401580512616005c0098003011e012c3ab8751009e575486b91bb02ca044c01a80ad021a02fc24f8561220a24ca025c04b002600740158059005e00e4040892e80b3000c0098017003a00ac0288409027a01e40a780c302b9012e08480131ada0162001c003006a00bc0658eca8007004c00b81091666007401580512baa10349c1840908d602b40ce909100b2012c00c8fd51f8a3f3404981190005006621d81450031016601580512baa015a025cf451e9232ec7a340298052004c126802b00a24c2c08481a702de0dbc1be82fd1a7e349c6b088671ad5011e5998d3f101635ca014c1a70056014400b8109002606440148d6d2baa102402b80c101c6363a014c191002609341bb837d002e00ac0289657066a1d443158029286201744974029800a08042069383081217343578d8f01c60304377401d82120144015807e802f00ac0848051008e01fc00e803d005201f40158017024900760238109005658aa00bc04700f6005c01e802902b201f40098109125e00ac0288b33003a01a40368059025238e4761954100ca485c07c401d805604240238051003a007a023c07b002e00f4014815900fa004c084892f005601440238055012a1d440c281411666012c03180651076059a031c0631eba058c735406380c604840938f5a809702ec71c804b011205fc031404b82fa012a023c07b002e00f4014815900fa004c084892f0056014498580830ea246ec0b2818502be38e440c8b33008e022403283c11cb1022678781211c99020e0158051261600f4014807d0026042449780810072499c206875f011220ec041874c811304dc8a0839f2961012e284817b1ca500f6009803c808f04a40444029802600ac03c801301fa01f4015810900a2023c0148111026e03bc05680bf019a05bc9b183a102a2011c025849e80fb004c497802b00a200a403d80f501fa01e4088813702720dac1b4836f07420acc03e81612622131423a801300565a2401880b901d204240628333235a11f4076cf1b1e3a047c72740c5817203a401580510ea2040c082847d035d01f608480f5002605bc6b6813906de0da41b580fd00a2044409b802b00f202e4074892f00fa0ccc3a88103035e041423e80c480fb04e41d080f5022204240098d6d03d600a403d82b301fa05440b78b3300a204dc01580792d1224bc1979311040244ec0b680f101da1d5caea9455002a03cc78a806d1c8e3a1c72d8e531c7e397c72886fb0c1e193408c807d1ac503ce044866b01e503b607a81090026014401580792d1203b408a413981ea042400983e926c60f140b74115805603aa088c109002623342fb816e81eb004c497802b00a203d41e1882107d201e41cf81b481eb00ac01484c50172004c4978051022203d404188bd01f21cf49d5813721b247a4ac183a100d644cc16b84a081eb042401581590052004c07a892e822305640148013021224bc015818501eb01e4355807501ea04fa082c06b2d1203aa042c06d02a501960a280648103021404040ed9ada05bc197888f0ebd039607680e5200e045c80440e5824604848054085810a38e40bc817f02423d52061c06d0185022e7368cbb1cd5021604080ed1c7205ec7368cbb1cd1015e0848056810305240de8f3302423cd202bc013125e01440b5818f0152020408d8057245e022c09c834d038902060b5922f011604e40c78057064e0214028801306a2053c191875b015206ec184930b006a0204206909103ce17642e585cd0d621abc12f80c300da041408a81490c1218d444e889b21921ab465781f91d1d015e0288013011604e40b5818f015206ec917930b01ca00d417d8081081a070c84881e70222053c02b80c393321e34494405780ae01b40618af102920b6c07640e582d648bc0c780510152022c00980e507e2046c05840e582224d8c04780ef074202b421e408b802601440b5818f01524c2c04581c308ce223c05680e481df24bc0ca805780ae39fa045c08b00a205acb44818f015248bc077404b8096434c07240ef838a24ba045c05102d6063c05481bb245e067c00d815f023641340f382f301161bbc15c40a9a61602a46d283a701dd071623a806d0291070e1a68302838315cc0dfd21d02061d7a0dec149037a045c79841bb8322063a042c08520663b14090902c831f04240dd808f031d06ee0b58051015a) (ReplayFast.packedGroup 6 0x43ae802b0212004c59980cf125e031c091809e8013000c3ae802b0212004c028803d01d6003c1a88008801f02e4074920302de103420481a70b9e11f40d940098212014401580030eba00f4075802102360fc400980b0800700ac00980030012010c084802b001e004c02880ab2d12106caa08034802f35ec6b7811d025e35cc0558c9c801f002400d800f034a005c93680230902013a00bc00f003606940048003005604240098051002e12040a683a7003e00cc07540238012000c015810900260144011801f029606c4016892e802f006c074800f015a06bc0048031021201440134009807a0094084802b2c56000c0048fbf1f66047c742400980361d440178009004a064c0078017018202443cb8036805f0424015962b0006004c03c815a801300ac007801b018233ec3a8802503260424015800f003658ac060800300260024017847f00f200540ad892f00da3a1435a803783320002004c1090056006c018801300a215a42b6851109ba04040048048805f00c407480ad035e03240d3837703520e04023907f2a5e05b2012c02b001e006c06080248037004c497800f015a04240178013003603840b7401b807600bc01b806100260424194802b0006006cb15803d00aa1d5c0858751001e1d9c00a8933007e02f201dc01b006e18840158003001e33340684037832200ac0018109003658ac017803d00aa1d443ab800f002e014401b80710a22038c056863f126616f42294037832200ac001801b007a01543a88757001e005c0288373079200dc28880e300361d4400780ad000618fc49985bd02a900de8828cfb04e219fc3748ad7014d00ce43e91ea805f00f401580030212006cb1580bb00c605f43a8814101322cca00dc0030056006c04a9689024a00ec05a401b800600ac08480ab01ad003e001802b0212004c497800f0066006c01b80b9005e02ac01dc17502fa061c73f4037801e0424055803b01d200dc019801b001e004c497802b021201440058d6b02fa327201dc0e10066006c0158109001e004c497800300a24d846fd833701362ccc0a28aaf025a05a200cc0190e6900de01880a0806700acb44800e805f00ac084800f1bf61d4419b90e324c6004c497801700a202dc05c9541093200bc71c401b8212006c015962b001d006e007800300560424028801b024a03a405c80311a7e002a013c10101fe4e84099401b801e0424055400f8056006c0078003034600ec00d800f002624bc0848037004e00cc0258b330ea2000c0158051028a051c0228aaf015e26b40c88337137647443c68054809700cc013803b0ea2003c009892f00060144029804500964a7409b405382122cca019c1091666004c497802b00a205140a38033009606b4557404b807600ac00b8003002624bc00d8751009602ec0a0817d0a1200bc759404b8076004c01387510eae003c00b802b00a201dc0d0948300020dcc28480d9021a3e72019c013125e05140078033019a33ca019c02b00a22abc0738a48804f00dc01d87510eae006c0078013125e000c015810900a2066c5998145155e009c073809b00660cdc12c805519ea47449c28a7c804f00ec00d819b00a2004c4978109166605145578751001e000c015804b01361604013404b80061d440848b33033601440a28aaf028e00ac2bf80271519011602285091ffe05ec7964045a00a05ec7974027899618c419b8259008a139c437885d00964744013404b817605040be8509026101160838026806f006c009892f002e042401b819b1666051454c4037802e042461e8013005624bc007801b007600dc025801700a20112025c7570006005c015801300a2041c0bd8067017603641b981a0808b24bc0a380cd19e601146058c071402132c2bf826a806f004c4978017005601440258145155e26bc0878036809700ec3a88757001e004c4978017005604240288143142a30d4622833704b2039c0878daf0fbe21b41288189270a2154aa090e68077006c001802b01ad00de0a28aaf135e2a5c26585811b5e039c2e34033813606443c68aac8037000c015801b007a03aa016c17b0075006e01584c502122ccc0078013125e000c02887570ea2065c373819300f201d400a815b00021dd47e08509036e3d0a007c003002e00ac084801300a2012c01e802d01f603ac0ad87570ea213140cb86e70dda064c00a800f02da05c400d8137223a04d401b823106ea06e2007c02b01d61d440c9800102b6004c4978051000a018402d809d001e09943ba8bcf010a2f12016c053002600ac001892f009600f40758757002e042459980ed02fe3a1c73e8e7b02320164376802d006501663a880010df60b7c90088c50f5222fc3568013125e05fc0158c5f229639cc7c18e7480a700ac001803d01d63e6c0298f9c809f00c405c80e9021201440df81ae8097004c01580790056000c06f804a809b480c0b7819b2239012e0158003031900be09680968053022c734400783163d8c08b8f60800700a40158109002601440018041000e00bc026804b009e00d2026c92f19ca01aa025c003006202e407480290212014423e85730096002426e93a10e021d7a025c003006200a407480b908fa15cc0288013021200ac003802f008210342e784dd00930034039803580d624ba017c031017203a46b6840d0812173c23e8048800f))) (q (ReplayFast.packedGroup 3 0x15c03f8001000e05e406e4009827605cc0c34007800e00a2002c013125e00ac001875d00260024b448051021202ac20d80050832172c2068019001a02e407480310016060c00781af09022354aa08b330eb60304046805f0022005a00ccf491e8604bc7314017828a006455783dd1fc10046009802b0012042402880030156106c002800d017203a4018800b0306003c0d7848111aa55046e8835708ea3bac76880d51c9d003e02880090056042420d80050832172c20680030eba005a005c41b000a002c0d581a50352028caa080108013000c3ae802b0026002401e80eb049a0102004c02b002601e400480030eaa) (q (ReplayFast.packedGroup 2 0x1d7401591b5000200740ab8121022e3eea000c013125e01440158003000a46d40848013001600e49c1840d002a172c006806f000a000c3ae802b0002001a006c0a90099000600280030eba00ac0a7875500020424599875b0a121d9c813400b800a000c3ae802b02ee001400187550eba00ac08480511666) (ReplayFast.packedGroup 0 0x56000400280030eba46d400440018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35234 : (runProg 6 (evenMask 217) (s35234,get4 s35234 0) p35234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h62 h72 h80 h84 h103 h108 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have u8 := (R (R (R (R (R Z4791 u20 20) u39 39) u72 72) u84 84) u103 103)
  have good : Claims4 f s35234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,Z7689,(R u1 Z3 1)⟩,⟨Z979,Z5127,Z979,Z979⟩,⟨Z1751,Z5642,Z1751,Z1751⟩,⟨(R u113 Z2558 113),Z6570,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,Z5240,Z1193,Z1193⟩,⟨Z1954,(R (R Z5822 u39 39) u103 103),Z1954,Z1954⟩,⟨Z2779,(R (R Z6787 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),Z4911,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,(R (R Z5356 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2187,Z6118,Z2187,Z2187⟩,⟨(R u113 Z2927 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5011,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1496 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6332 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R Z3259 u128 128),(R (R Z7411 u16 16) u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,(R Z7747 u128 128),(R u1 Z42 1)⟩,⟨(R Z1091 u81 81),Z5156,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z5680 u39 39) u103 103),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2605 113),(R Z6628 u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z282,Z3797,Z282,Z282⟩,⟨Z1216,Z5267,Z1216,Z1216⟩,⟨Z1975,Z5978,Z1975,Z1975⟩,⟨Z2822,Z6833,Z2822,Z2822⟩⟩,⟨⟨Z496,(R (R Z4937 u20 20) u84 84),Z496,Z496⟩,⟨Z1391,(R (R Z5378 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2241,Z6160,Z2241,Z2241⟩,⟨(R Z2997 u126 126),(R (R Z7196 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5046,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),(R (R Z5513 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2398 45),Z6408,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3320,(R (R Z7438 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3617,(R Z7839 u128 128),(R u1 Z90 1)⟩,⟨Z1124,(R (R Z5195 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u108 Z1849 108),(R (R Z5728 u39 39) u103 103),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2660,(R (R Z6716 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u8 Z308 8),Z3843,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1278 u17 17),(R (R Z5313 u20 20) u84 84),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2073,Z6024,Z2073,Z2073⟩,⟨Z2848,Z6861,Z2848,Z2848⟩⟩,⟨⟨Z516,(R (R Z4958 u39 39) u103 103),Z516,Z516⟩,⟨Z1416,(R (R Z5408 u20 20) u84 84),Z1416,Z1416⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z6236 u16 16) u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z3032 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z724,(R (R Z5075 u20 20) u84 84),Z724,Z724⟩,⟨(R u93 Z1580 93),Z5552,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2472 108),Z6454,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3395,(R (R Z7458 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1151,Z5216,Z1151,Z1151⟩,⟨Z1867,(R (R Z5767 u39 39) u103 103),Z1867,Z1867⟩,⟨(R u62 Z2742 62),(R Z6763 u128 128),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u8 Z365 8),Z3877,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1327,(R (R Z5334 u20 20) u84 84),Z1327,Z1327⟩,⟨Z2146,Z6070,Z2146,Z2146⟩,⟨Z2872,(R (R (R Z6945 u16 16) u80 80) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z554,Z4982,Z554,Z554⟩,⟨(R u29 Z1473 29),Z5442,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7362,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5094 u39 39) u103 103),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1631 u16 16),Z5602,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2526 49),Z6512,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3455,(R (R (R Z7487 u16 16) u80 80) u128 128),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,Z7699,(R u65 Z21 65)⟩,⟨(R (R Z984 u81 81) u84 84),Z5132,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1760 u97 97),(R (R Z5655 u39 39) u103 103),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2577 49),Z6584,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z244,Z3762,Z244,Z244⟩,⟨Z1197,Z5247,Z1197,Z1197⟩,⟨Z1962,(R (R Z5834 u39 39) u103 103),Z1962,Z1962⟩,⟨(R Z2784 u126 126),(R (R Z6791 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z462,(R (R Z4921 u20 20) u84 84),Z462,Z462⟩,⟨Z1360,(R (R Z5364 u20 20) u84 84),Z1360,Z1360⟩,⟨Z2209,Z6128,Z2209,Z2209⟩,⟨Z2946,(R Z7151 u128 128),Z2946,Z2946⟩⟩,⟨⟨Z593,(R (R Z5021 u39 39) u103 103),Z593,Z593⟩,⟨Z1500,Z5480,Z1500,Z1500⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6341 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R u62 Z3266 62),(R (R Z7421 u16 16) u80 80),(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,Z7774,(R u65 Z62 65)⟩,⟨Z1102,Z5161,Z1102,Z1102⟩,⟨Z1822,Z5687,Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z6668,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z292,Z3811,Z292,Z292⟩,⟨Z1229,Z5279,Z1229,Z1229⟩,⟨(R u8 Z2043 8),Z5988,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2836 u103 103),Z6842,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z501,(R (R Z4941 u20 20) u84 84),Z501,Z501⟩,⟨Z1400,(R (R Z5384 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u108 Z2272 108),Z6178,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3015,Z7240,Z3015,Z3015⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5059,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2420 109),Z6416,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3328,(R (R (R Z7443 u16 16) u80 80) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1133,(R (R Z5199 u20 20) u84 84),Z1133,Z1133⟩,⟨(R u108 Z1853 108),Z5737,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u124 Z2671 124),(R (R Z6733 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z347 u72 72),Z3852,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1292 93),(R (R Z5317 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6036,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2852,(R Z6877 u128 128),Z2852,Z2852⟩⟩,⟨⟨Z524,Z4965,Z524,Z524⟩,⟨Z1440,Z5419,Z1440,Z1440⟩,⟨(R u108 Z2290 108),Z6252,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3043,(R (R Z7301 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5079 u20 20) u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6462,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3415,(R (R Z7463 u16 16) u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3703,Z141,Z141⟩,⟨Z1161,Z5223,Z1161,Z1161⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5789 u39 39) u103 103),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u62 Z2748 62),Z6770,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3881,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1336,(R (R Z5340 u20 20) u84 84),Z1336,Z1336⟩,⟨(R Z2159 u44 44),Z6082,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2879,Z7022,Z2879,Z2879⟩⟩,⟨⟨Z558,Z4991,Z558,Z558⟩,⟨(R u93 Z1484 93),Z5447,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R (R Z6304 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 (R Z3179 u61 61) 62),Z7383,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨Z929,Z5103,Z929,Z929⟩,⟨(R (R Z1655 u80 80) u128 128),Z5610,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2530 49),Z6534,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3462,Z7607,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3531,Z7733,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1042,(R (R Z5140 u39 39) u103 103),Z1042,Z1042⟩,⟨Z1765,Z5662,Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6596,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z255,Z3767,Z255,Z255⟩,⟨Z1201,Z5254,Z1201,Z1201⟩,⟨Z1967,Z5954,Z1967,Z1967⟩,⟨Z2796,Z6818,Z2796,Z2796⟩⟩,⟨⟨Z475,Z4925,Z475,Z475⟩,⟨Z1369,(R (R Z5368 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u108 Z2219 108),Z6136,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u62 Z2964 62),Z7180,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u108 Z600 108),Z5028,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5487 u39 39) u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2360 109),(R (R (R Z6348 u16 16) u80 80) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3273,(R (R Z7426 u16 16) u80 80),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,Z7803,(R u65 Z66 65)⟩,⟨Z1111,(R (R Z5168 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1830,(R (R Z5717 u39 39) u103 103),Z1830,Z1830⟩,⟨Z2628,(R Z6688 u128 128),Z2628,Z2628⟩⟩,⟨⟨(R Z296 u72 72),Z3821,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5286 u39 39) u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2047,Z5996,Z2047,Z2047⟩,⟨Z2840,(R Z6847 u128 128),Z2840,Z2840⟩⟩,⟨⟨Z505,(R (R Z4945 u20 20) u84 84),Z505,Z505⟩,⟨Z1407,(R (R (R (R Z5390 u20 20) u39 39) u84 84) u103 103),Z1407,Z1407⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6196,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R Z3020 u60 60),Z7257,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z695 u16 16),Z5063,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1556 29),Z5533,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2449,Z6428,Z2449,Z2449⟩,⟨Z3337,(R (R Z7448 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1140,(R (R Z5207 u20 20) u84 84),Z1140,Z1140⟩,⟨Z1857,Z5746,Z1857,Z1857⟩,⟨(R u49 Z2688 49),Z6754,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3857,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1307,(R (R Z5326 u20 20) u84 84),Z1307,Z1307⟩,⟨(R u109 Z2110 109),Z6046,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2857,(R (R Z6902 u16 16) u80 80),Z2857,Z2857⟩⟩,⟨⟨Z539,Z4970,Z539,Z539⟩,⟨(R u124 Z1446 124),Z5427,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2303 45),Z6262,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z7305 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5084 u20 20) u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1594 93),Z5587,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),Z6476,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3427,(R (R Z7475 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3713,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1172,Z5229,Z1172,Z1172⟩,⟨Z1937,Z5796,Z1937,Z1937⟩,⟨(R u62 Z2754 62),(R Z6778 u128 128),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z406,Z3886,Z406,Z406⟩,⟨Z1344,(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103),Z1344,Z1344⟩,⟨(R u108 Z2166 108),Z6092,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2888 u128 128),(R (R Z7068 u16 16) u80 80),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z562,Z4996,Z562,Z562⟩,⟨(R u93 Z1488 93),Z5455,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7401 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5111,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1712,Z5619,Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z6548,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3467,Z7637,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3542,(R Z7740 u128 128),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),Z5147,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5673,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2591 49),Z6614,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3774,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u8 Z1209 8),(R (R Z5260 u39 39) u103 103),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1971,Z5964,Z1971,Z1971⟩,⟨Z2815,(R Z6828 u128 128),Z2815,Z2815⟩⟩,⟨⟨Z488,Z4930,Z488,Z488⟩,⟨Z1380,(R (R (R (R Z5374 u20 20) u39 39) u84 84) u103 103),Z1380,Z1380⟩,⟨(R u108 Z2225 108),Z6148,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z2976 124),(R (R Z7191 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z5035 u39 39) u103 103),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1508 29),Z5498,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2385 45),Z6366,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u62 Z3280 62),(R (R (R Z7433 u16 16) u80 80) u128 128),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,(R Z7814 u128 128),(R u65 Z70 65)⟩,⟨Z1117,Z5179,Z1117,Z1117⟩,⟨(R Z1842 u44 44),Z5724,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6704,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,⟨(R (R Z1253 u72 72) u84 84),Z5297,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z2051 u39 39),Z6012,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2844,Z6854,Z2844,Z2844⟩⟩,⟨⟨Z509,Z4953,Z509,Z509⟩,⟨Z1411,(R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103),Z1411,Z1411⟩,⟨(R u108 Z2281 108),Z6216,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 Z3028 124),Z7278,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z719 u80 80),Z5069,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1566 29),Z5541,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2459 u16 16),Z6440,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3357,(R (R Z7453 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1145,Z5211,Z1145,Z1145⟩,⟨(R u108 Z1861 108),Z5760,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2720 113),Z6759,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3873,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1318,(R (R Z5330 u20 20) u84 84),Z1318,Z1318⟩,⟨(R u109 Z2122 109),Z6062,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2865,(R (R Z6937 u16 16) u80 80),Z2865,Z2865⟩⟩,⟨⟨Z546,Z4978,Z546,Z546⟩,⟨(R u124 Z1455 124),Z5434,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),Z6280,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3093 124),(R Z7352 u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z776,Z5090,Z776,Z776⟩,⟨Z1624,Z5598,Z1624,Z1624⟩,⟨Z2522,(R Z6492 u128 128),Z2522,Z2522⟩,⟨Z3436,(R (R (R Z7482 u16 16) u80 80) u128 128),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z3722,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1181,Z5236,Z1181,Z1181⟩,⟨Z1943,Z5806,Z1943,Z1943⟩,⟨Z2770,(R (R Z6782 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z429,Z4907,Z429,Z429⟩,⟨Z1350,(R (R Z5352 u20 20) u84 84),Z1350,Z1350⟩,⟨(R u108 Z2176 108),Z6106,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2892 u128 128),(R (R Z7073 u16 16) u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z567,(R (R Z5004 u39 39) u103 103),Z567,Z567⟩,⟨(R u93 Z1492 93),Z5460,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),(R (R Z6320 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3234 u61 61),(R (R Z7406 u16 16) u80 80),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z5118,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R Z1733 u33 33),(R (R Z5628 u39 39) u103 103),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2554 113),Z6560,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3493,Z7652,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3503,Z7691,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z980,Z5129,Z980,Z980⟩,⟨Z1755,Z5649,Z1755,Z1755⟩,⟨Z2574,Z6572,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1194,Z5241,Z1194,Z1194⟩,⟨Z1956,(R (R Z5824 u39 39) u103 103),Z1956,Z1956⟩,⟨(R Z2781 u126 126),(R (R Z6788 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4913 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,(R (R Z5357 u20 20) u84 84),Z1357,Z1357⟩,⟨Z2189,Z6120,Z2189,Z2189⟩,⟨(R u113 Z2933 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5013 u39 39) u103 103),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1497 93),Z5474,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3260 u128 128),(R (R Z7414 u16 16) u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,(R Z7758 u128 128),(R u1 Z43 1)⟩,⟨Z1095,(R (R Z5157 u39 39) u103 103),Z1095,Z1095⟩,⟨Z1818,(R (R Z5681 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z6656,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z283,Z3799,Z283,Z283⟩,⟨(R u8 Z1217 8),(R (R Z5269 u39 39) u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1976,Z5980,Z1976,Z1976⟩,⟨Z2828,(R Z6838 u128 128),Z2828,Z2828⟩⟩,⟨⟨Z497,(R (R Z4938 u20 20) u84 84),Z497,Z497⟩,⟨Z1394,(R (R Z5381 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u108 Z2269 108),Z6164,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2999,(R (R Z7197 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5053,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1529 93),Z5517,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),Z6410,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3323,(R (R Z7439 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R Z7845 u128 128),(R u1 Z91 1)⟩,⟨Z1127,(R (R Z5196 u20 20) u84 84),Z1127,Z1127⟩,⟨Z1850,(R (R Z5731 u39 39) u103 103),Z1850,Z1850⟩,⟨(R u124 Z2662 124),Z6723,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z317,Z3847,Z317,Z317⟩,⟨(R u93 Z1281 93),(R (R Z5314 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6028 u128 128),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2849,(R Z6862 u128 128),Z2849,Z2849⟩⟩,⟨⟨Z518,Z4959,Z518,Z518⟩,⟨Z1419,(R (R Z5411 u20 20) u84 84),Z1419,Z1419⟩,⟨(R u108 Z2286 108),Z6238,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u124 Z3034 124),(R (R Z7297 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5076 u20 20) u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1581 93),Z5553,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6456,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3397,(R (R Z7459 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1154,Z5218,Z1154,Z1154⟩,⟨(R (R Z1894 u33 33) u39 39),Z5773,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u62 Z2743 62),(R (R Z6764 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u8 Z366 8),Z3878,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1328,(R (R Z5335 u20 20) u84 84),Z1328,Z1328⟩,⟨Z2156,Z6072,Z2156,Z2156⟩,⟨Z2873,(R Z6970 u128 128),Z2873,Z2873⟩⟩,⟨⟨Z555,(R (R Z4983 u39 39) u103 103),Z555,Z555⟩,⟨(R u29 Z1474 29),Z5443,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7364,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z908 u17 17),Z5095,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1632 u16 16),Z5604,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2527 49),Z6516,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3456,(R (R (R Z7488 u16 16) u80 80) u128 128),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,Z7706,(R u65 Z24 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z5137,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1761 u97 97),Z5656,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2578 49),Z6586,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨Z1198,Z5249,Z1198,Z1198⟩,⟨Z1963,Z5849,Z1963,Z1963⟩,⟨(R Z2785 u126 126),(R (R (R Z6792 u16 16) u80 80) u128 128),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z466,Z4922,Z466,Z466⟩,⟨Z1363,(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103),Z1363,Z1363⟩,⟨(R Z2212 u44 44),Z6130,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 Z2952 62),Z7158,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z594,Z5022,Z594,Z594⟩,⟨(R u29 Z1501 29),(R (R Z5481 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u62 Z3267 62),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3578,(R Z7775 u128 128),(R u65 Z63 65)⟩,⟨Z1105,Z5164,Z1105,Z1105⟩,⟨Z1824,Z5704,Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R Z6672 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z293,Z3813,Z293,Z293⟩,⟨Z1231,Z5281,Z1231,Z1231⟩,⟨Z2044,Z5990,Z2044,Z2044⟩,⟨(R Z2837 u103 103),Z6843,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z502,(R (R Z4942 u20 20) u84 84),Z502,Z502⟩,⟨Z1402,(R (R Z5385 u20 20) u84 84),Z1402,Z1402⟩,⟨(R u108 Z2273 108),Z6184,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3016,(R Z7247 u128 128),Z3016,Z3016⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5060,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,Z5525,Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z6418,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3331,(R (R Z7444 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1134,(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103),Z1134,Z1134⟩,⟨Z1854,Z5739,Z1854,Z1854⟩,⟨(R Z2677 u84 84),(R Z6747 u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3853,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z6040,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2853,(R (R Z6886 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z525,Z4966,Z525,Z525⟩,⟨Z1442,Z5422,Z1442,Z1442⟩,⟨(R u45 Z2297 45),Z6254,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3044,(R (R Z7302 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z750,(R (R (R (R Z5080 u20 20) u39 39) u84 84) u103 103),Z750,Z750⟩,⟨(R u93 Z1591 93),(R (R Z5562 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),Z6464,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3417,(R (R Z7466 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3708,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1165,Z5226,Z1165,Z1165⟩,⟨Z1924,(R (R Z5790 u39 39) u103 103),Z1924,Z1924⟩,⟨(R u62 Z2749 62),Z6771,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3882,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1337,(R (R Z5341 u20 20) u84 84),Z1337,Z1337⟩,⟨(R Z2160 u44 44),Z6084,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2882,(R (R Z7038 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z559,Z4993,Z559,Z559⟩,⟨(R u93 Z1485 93),Z5448,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R Z7398 u16 16) u80 80),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5106,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5613,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2531 49),Z6536,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3463,(R Z7611 u128 128),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3533,Z7735,Z35⟩,⟨(R u29 Z1044 29),Z5141,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1774,Z5663,Z1774,Z1774⟩,⟨(R u49 Z2588 49),(R Z6600 u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3769,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1203,Z5257,Z1203,Z1203⟩,⟨Z1968,Z5956,Z1968,Z1968⟩,⟨Z2802,Z6819,Z2802,Z2802⟩⟩,⟨⟨Z478,Z4926,Z478,Z478⟩,⟨Z1370,(R (R Z5369 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u108 Z2220 108),Z6138,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u62 Z2965 62),(R Z7187 u128 128),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z5029 u39 39) u103 103),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1505 29),Z5488,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z6354,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3274,(R (R Z7429 u16 16) u80 80),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,Z7806,(R u65 Z67 65)⟩,⟨Z1113,(R (R Z5171 u39 39) u103 103),Z1113,Z1113⟩,⟨Z1831,Z5718,Z1831,Z1831⟩,⟨(R Z2649 u60 60),Z6692,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z297 u72 72),Z3823,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5288 u39 39) u103 103),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u8 Z2048 8),Z5998,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2841,Z6848,Z2841,Z2841⟩⟩,⟨⟨Z506,(R (R Z4948 u20 20) u84 84),Z506,Z506⟩,⟨Z1408,(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103),Z1408,Z1408⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6202,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R Z3021 u60 60),Z7259,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z696,Z5064,Z696,Z696⟩,⟨(R u29 Z1557 29),(R (R Z5534 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2456 u44 44),Z6432,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3339,(R (R Z7449 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1142,Z5208,Z1142,Z1142⟩,⟨(R u108 Z1858 108),Z5749,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2693 49),Z6755,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3861,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1309,(R (R Z5327 u20 20) u84 84),Z1309,Z1309⟩,⟨(R u109 Z2115 109),Z6052,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2858,(R (R Z6917 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z543,(R (R Z4971 u39 39) u103 103),Z543,Z543⟩,⟨(R u124 Z1449 124),Z5430,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2308 45),Z6264,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3087 124),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5087 u20 20) u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1595 93),Z5589,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2512 113),Z6478,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3432,(R (R Z7477 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3715,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1175,Z5231,Z1175,Z1175⟩,⟨Z1938,Z5798,Z1938,Z1938⟩,⟨Z2757,(R (R Z6779 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z408 1),Z4904,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,(R (R Z5345 u20 20) u84 84),Z1345,Z1345⟩,⟨Z2171,Z6096,Z2171,Z2171⟩,⟨Z2889,(R (R Z7069 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z563,Z4998,Z563,Z563⟩,⟨(R u93 Z1489 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,(R (R Z7402 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z934 u81 81),Z5114,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1723,Z5621,Z1723,Z1723⟩,⟨(R u113 Z2551 113),Z6552,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3488,Z7643,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3547,Z7742,(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),Z5148,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5674,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2602 113),Z6616,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3793,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1210,Z5261,Z1210,Z1210⟩,⟨Z1972,Z5968,Z1972,Z1972⟩,⟨Z2817,Z6829,Z2817,Z2817⟩⟩,⟨⟨Z491,Z4931,Z491,Z491⟩,⟨Z1383,(R (R Z5375 u20 20) u84 84),Z1383,Z1383⟩,⟨Z2231,Z6152,Z2231,Z2231⟩,⟨(R u124 Z2986 124),(R (R Z7192 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u108 Z611 108),Z5038,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5505,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2386 45),Z6382,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3284,(R (R Z7434 u16 16) u80 80),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R Z7816 u128 128),(R u65 Z71 65)⟩,⟨Z1119,Z5189,Z1119,Z1119⟩,⟨Z1845,(R (R Z5725 u39 39) u103 103),Z1845,Z1845⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6708 u128 128),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z302 8),Z3830,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1254,Z5299,Z1254,Z1254⟩,⟨Z2067,Z6014,Z2067,Z2067⟩,⟨Z2845,(R Z6855 u128 128),Z2845,Z2845⟩⟩,⟨⟨Z511,Z4954,Z511,Z511⟩,⟨Z1412,(R (R Z5399 u20 20) u84 84),Z1412,Z1412⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6224,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 Z3029 124),(R (R Z7293 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z720 u80 80),Z5072,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5543 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6444,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3359,(R (R Z7455 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1146,Z5213,Z1146,Z1146⟩,⟨(R u108 Z1862 108),(R (R Z5761 u39 39) u103 103),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2731,Z6760,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z359 8),Z3874,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1321,(R (R Z5331 u20 20) u84 84),Z1321,Z1321⟩,⟨(R u109 Z2128 109),Z6064,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2867,(R (R Z6938 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z548,Z4979,Z548,Z548⟩,⟨(R u124 Z1458 124),(R (R Z5435 u39 39) u103 103),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2315 109),Z6286,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7353,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z883,Z5091,Z883,Z883⟩,⟨Z1628,Z5599,Z1628,Z1628⟩,⟨(R u49 Z2523 49),Z6496,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3451,(R (R Z7484 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z3733,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1184,Z5237,Z1184,Z1184⟩,⟨Z1948,(R (R Z5817 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2772,(R (R Z6783 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z434 65),Z4908,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,(R (R Z5353 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u108 Z2177 108),Z6108,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u49 Z2895 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z568,Z5005,Z568,Z568⟩,⟨(R u93 Z1493 93),Z5463,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6326 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R Z3235 u61 61),(R (R Z7408 u16 16) u80 80),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z5119 u39 39) u103 103),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1735 u33 33),(R (R Z5631 u39 39) u103 103),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2555 113),Z6562,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3495,(R Z7659 u128 128),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z7695,(R u65 Z19 65)⟩,⟨Z981,(R (R Z5130 u39 39) u103 103),Z981,Z981⟩,⟨Z1756,Z5653,Z1756,Z1756⟩,⟨Z2575,Z6578,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z3760,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1195,Z5243,Z1195,Z1195⟩,⟨Z1957,(R (R Z5827 u39 39) u103 103),Z1957,Z1957⟩,⟨(R Z2782 u126 126),(R (R Z6789 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z455,Z4917,Z455,Z455⟩,⟨Z1358,(R (R Z5362 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2203,Z6122,Z2203,Z2203⟩,⟨(R u113 Z2934 113),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5014,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1498 93),Z5475,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6336 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R Z3261 u128 128),(R (R Z7415 u16 16) u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3569,Z7770,(R u1 Z44 1)⟩,⟨Z1099,Z5158,Z1099,Z1099⟩,⟨Z1819,(R (R Z5683 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u113 Z2613 113),Z6660,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z290,Z3800,Z290,Z290⟩,⟨(R u8 Z1221 8),Z5276,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2030,Z5982,Z2030,Z2030⟩,⟨Z2831,Z6839,Z2831,Z2831⟩⟩,⟨⟨Z498,(R (R Z4939 u20 20) u84 84),Z498,Z498⟩,⟨Z1395,(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103),Z1395,Z1395⟩,⟨(R u108 Z2270 108),(R Z6168 u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3011,(R (R Z7200 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5057 u20 20) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),Z5520,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),Z6412,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3325,(R (R Z7440 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1128,(R (R Z5197 u20 20) u84 84),Z1128,Z1128⟩,⟨Z1851,Z5732,Z1851,Z1851⟩,⟨(R u124 Z2665 124),(R Z6730 u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z340,Z3849,Z340,Z340⟩,⟨(R u93 Z1286 93),(R (R Z5315 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6030,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2850,Z6872,Z2850,Z2850⟩⟩,⟨⟨Z519,Z4960,Z519,Z519⟩,⟨Z1425,(R (R Z5414 u20 20) u84 84),Z1425,Z1425⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6244,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u124 Z3035 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5077 u20 20) u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1582 93),Z5558,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),Z6458,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3399,(R (R (R Z7460 u16 16) u80 80) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3675,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1155,Z5221,Z1155,Z1155⟩,⟨(R u109 Z1905 109),Z5775,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2744,Z6768,Z2744,Z2744⟩⟩,⟨⟨(R u8 Z369 8),Z3879,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1330,(R (R Z5336 u20 20) u84 84),Z1330,Z1330⟩,⟨(R Z2157 u44 44),Z6078,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2876,(R Z6981 u128 128),Z2876,Z2876⟩⟩,⟨⟨Z556,Z4985,Z556,Z556⟩,⟨(R u29 Z1477 29),Z5445,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7371,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z926,Z5096,Z926,Z926⟩,⟨(R Z1653 u80 80),Z5607,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2528 49),Z6520,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3458,(R Z7521 u128 128),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3527,(R Z7711 u128 128),(R u65 Z25 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z5138,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1762 u97 97),Z5657,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2579 49),Z6588,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3764,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1199,(R (R Z5250 u39 39) u103 103),Z1199,Z1199⟩,⟨Z1965,Z5859,Z1965,Z1965⟩,⟨(R Z2786 u126 126),(R Z6805 u128 128),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z471,Z4923,Z471,Z471⟩,⟨Z1364,(R (R Z5366 u20 20) u84 84),Z1364,Z1364⟩,⟨(R u108 Z2217 108),Z6132,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u62 Z2953 62),(R (R Z7173 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u108 Z595 108),Z5023,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1502 29),(R (R Z5482 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u62 Z3268 62),(R (R Z7424 u16 16) u80 80),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3581,Z7785,(R u65 Z64 65)⟩,⟨Z1107,(R (R Z5165 u39 39) u103 103),Z1107,Z1107⟩,⟨Z1825,(R (R Z5709 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2617 113),Z6676,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3816,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1236,Z5284,Z1236,Z1236⟩,⟨(R u8 Z2045 8),Z5992,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2838 u103 103),Z6845,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z503,(R (R Z4943 u20 20) u84 84),Z503,Z503⟩,⟨Z1403,(R (R Z5386 u20 20) u84 84),Z1403,Z1403⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6188,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3017,Z7248,Z3017,Z3017⟩⟩,⟨⟨(R Z692 u16 16),Z5061,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1554 29),Z5526,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2424 109),Z6420,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3333,(R (R Z7445 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1135,(R (R Z5201 u20 20) u84 84),Z1135,Z1135⟩,⟨(R u108 Z1855 108),Z5742,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2682 49),Z6748,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3854,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1299 93),(R (R Z5320 u20 20) u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2096 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2855,Z6893,Z2855,Z2855⟩⟩,⟨⟨Z531,Z4967,Z531,Z531⟩,⟨(R u124 Z1443 124),(R (R Z5423 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2298 45),Z6256,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3051,(R (R Z7303 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z767,(R (R Z5081 u20 20) u84 84),Z767,Z767⟩,⟨(R u93 Z1592 93),(R (R Z5565 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),Z6470,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3422,(R (R (R Z7467 u16 16) u80 80) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3710,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1167,(R (R Z5227 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1934,(R (R Z5792 u39 39) u103 103),Z1934,Z1934⟩,⟨(R u62 Z2751 62),Z6773,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3883,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1341,(R (R Z5342 u20 20) u84 84),Z1341,Z1341⟩,⟨(R Z2162 u44 44),Z6088,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2885,(R (R Z7053 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z560,(R (R Z4994 u39 39) u103 103),Z560,Z560⟩,⟨(R u93 Z1486 93),Z5450,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z7399 u16 16) u80 80),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5107 u39 39) u103 103),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5616,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2532 49),Z6538,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3464,Z7618,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3536,Z7738,(R u1 Z36 1)⟩,⟨(R Z1065 u17 17),Z5142,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z5664 u39 39) u103 103),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2589 49),Z6608,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z259 8),Z3771,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u8 Z1204 8),Z5258,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1969,Z5958,Z1969,Z1969⟩,⟨Z2805,Z6820,Z2805,Z2805⟩⟩,⟨⟨Z483,Z4928,Z483,Z483⟩,⟨Z1374,(R (R Z5372 u20 20) u84 84),Z1374,Z1374⟩,⟨(R u108 Z2223 108),Z6140,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2970 u60 60),(R (R Z7188 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z605,(R (R Z5030 u39 39) u103 103),Z605,Z605⟩,⟨(R u29 Z1506 29),Z5490,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z6358,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u62 Z3278 62),(R (R Z7430 u16 16) u80 80),(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3594,(R Z7807 u128 128),(R u65 Z68 65)⟩,⟨Z1114,Z5174,Z1114,Z1114⟩,⟨Z1834,Z5719,Z1834,Z1834⟩,⟨(R (R Z2650 u20 20) u60 60),Z6696,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z298,Z3824,Z298,Z298⟩,⟨(R Z1251 u72 72),(R (R Z5291 u39 39) u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u8 Z2049 8),Z6000,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2842,Z6850,Z2842,Z2842⟩⟩,⟨⟨Z507,(R (R Z4951 u20 20) u84 84),Z507,Z507⟩,⟨Z1409,(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103),Z1409,Z1409⟩,⟨(R u108 Z2279 108),Z6204,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R Z3023 u60 60),Z7266,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z714,(R (R Z5065 u39 39) u103 103),Z714,Z714⟩,⟨(R u29 Z1564 29),Z5535,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6434,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3351,(R (R Z7451 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1143,Z5209,Z1143,Z1143⟩,⟨(R u108 Z1859 108),(R (R Z5753 u39 39) u103 103),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2708 113),Z6756,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3866,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1310,(R (R Z5328 u20 20) u84 84),Z1310,Z1310⟩,⟨(R u109 Z2116 109),Z6056,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2859,(R (R Z6932 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z544,Z4972,Z544,Z544⟩,⟨Z1451,Z5431,Z1451,Z1451⟩,⟨(R (R u45 Z2312 45) u61 61),Z6272,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7344,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R Z773 u80 80),Z5088,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,(R (R Z5590 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z6480,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3433,(R (R (R Z7478 u16 16) u80 80) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3716,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1179,Z5234,Z1179,Z1179⟩,⟨Z1940,Z5801,Z1940,Z1940⟩,⟨Z2763,(R (R Z6780 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4905 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1347,(R (R Z5348 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u108 Z2173 108),(R Z6100 u128 128),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z2890 u128 128),(R (R Z7070 u16 16) u80 80),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z564,Z5001,Z564,Z564⟩,⟨(R u93 Z1490 93),Z5457,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,(R (R Z6316 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3216,(R (R Z7403 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨Z936,Z5115,Z936,Z936⟩,⟨Z1729,Z5624,Z1729,Z1729⟩,⟨(R u113 Z2552 113),Z6554,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3489,Z7644,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3555,Z7745,(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),(R (R Z5149 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5676,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2603 113),Z6620,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z267,Z3794,Z267,Z267⟩,⟨(R u8 Z1211 8),Z5262,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1973,(R (R Z5970 u16 16) u80 80),Z1973,Z1973⟩,⟨Z2818,Z6830,Z2818,Z2818⟩⟩,⟨⟨Z492,Z4933,Z492,Z492⟩,⟨Z1386,(R (R Z5376 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2232,Z6154,Z2232,Z2232⟩,⟨(R u124 Z2987 124),(R (R Z7193 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z612 u80 80),Z5041,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5509,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2394 45),Z6402,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3318,(R (R Z7435 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R Z7817 u128 128),Z88⟩,⟨Z1120,(R (R Z5193 u20 20) u84 84),Z1120,Z1120⟩,⟨(R u108 Z1846 108),(R (R Z5726 u39 39) u103 103),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6712 u128 128),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z305 8),Z3841,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u29 Z1255 29),Z5302,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2068,Z6016,Z2068,Z2068⟩,⟨Z2846,Z6857,Z2846,Z2846⟩⟩,⟨⟨Z512,Z4955,Z512,Z512⟩,⟨Z1413,(R (R Z5402 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u108 Z2283 108),(R Z6232 u128 128),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u124 Z3030 124),(R (R Z7294 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5073 u20 20) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1568 29),Z5547,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2461 u16 16) u44 44),(R Z6448 u128 128),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3393,(R (R Z7456 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1147,(R (R Z5214 u39 39) u103 103),Z1147,Z1147⟩,⟨Z1863,(R (R Z5762 u39 39) u103 103),Z1863,Z1863⟩,⟨Z2734,Z6761,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z360 8),Z3875,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1322,(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103),Z1322,Z1322⟩,⟨(R Z2133 u97 97),Z6066,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2869,(R (R Z6941 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z550,Z4980,Z550,Z550⟩,⟨(R Z1460 u84 84),Z5436,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2316 109),(R Z6289 u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7354,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z5092,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1629 u16 16),(R (R Z5600 u39 39) u103 103),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2524 49),Z6500,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R (R (R Z7485 u16 16) u80 80) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3735,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1186,Z5238,Z1186,Z1186⟩,⟨Z1951,(R (R Z5818 u39 39) u103 103),Z1951,Z1951⟩,⟨Z2773,(R (R Z6784 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z440 65),Z4909,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,(R (R Z5354 u20 20) u84 84),Z1354,Z1354⟩,⟨(R u108 Z2178 108),(R (R Z6110 u16 16) u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u49 Z2902 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z573,Z5006,Z573,Z573⟩,⟨(R u93 Z1494 93),Z5469,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3237 u61 61),(R (R Z7409 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z5123,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1736 u33 33),Z5634,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2556 113),Z6564,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3496,(R Z7666 u128 128),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3506,Z7697,(R u65 Z20 65)⟩,⟨(R (R Z983 u81 81) u84 84),Z5131,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1759 u97 97),Z5654,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2576 49),Z6580,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1196,Z5246,Z1196,Z1196⟩,⟨Z1961,(R (R Z5828 u39 39) u103 103),Z1961,Z1961⟩,⟨Z2783,(R (R Z6790 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z459,Z4920,Z459,Z459⟩,⟨Z1359,(R (R Z5363 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2205,Z6124,Z2205,Z2205⟩,⟨Z2942,(R Z7117 u128 128),Z2942,Z2942⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5017,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1499 93),Z5477,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3263,(R (R Z7419 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,Z7773,(R u1 Z45 1)⟩,⟨Z1101,Z5159,Z1101,Z1101⟩,⟨Z1821,(R (R Z5686 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z6664,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z291,Z3810,Z291,Z291⟩,⟨(R Z1223 u20 20),(R (R Z5277 u39 39) u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2041,Z5984,Z2041,Z2041⟩,⟨(R Z2834 u103 103),Z6840,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z499,(R (R Z4940 u20 20) u84 84),Z499,Z499⟩,⟨Z1396,(R (R Z5383 u20 20) u84 84),Z1396,Z1396⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z6174 u16 16) u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3012,(R (R (R Z7201 u16 16) u80 80) u128 128),Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5058,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),Z5523,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),Z6414,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3327,(R (R Z7442 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1132,(R (R Z5198 u20 20) u84 84),Z1132,Z1132⟩,⟨(R u108 Z1852 108),Z5734,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2666,Z6731,Z2666,Z2666⟩⟩,⟨⟨Z343,Z3850,Z343,Z343⟩,⟨(R u93 Z1287 93),(R (R Z5316 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6034,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2851,(R Z6873 u128 128),Z2851,Z2851⟩⟩,⟨⟨Z522,Z4962,Z522,Z522⟩,⟨(R (R Z1437 u20 20) u60 60),Z5418,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6248,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3038,(R (R Z7299 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5078 u20 20) u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5559 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2499 49),Z6460,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3401,(R (R Z7462 u16 16) u80 80),Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z139,Z3689,Z139,Z139⟩,⟨Z1158,Z5222,Z1158,Z1158⟩,⟨(R u109 Z1906 109),Z5785,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2745 62),Z6769,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u8 Z372 8),Z3880,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1335,(R (R Z5339 u20 20) u84 84),Z1335,Z1335⟩,⟨(R Z2158 u44 44),Z6080,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2878,(R Z7015 u128 128),Z2878,Z2878⟩⟩,⟨⟨Z557,Z4990,Z557,Z557⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5446 u39 39) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2321 109),(R (R Z6302 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 Z3169 62),Z7372,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z927,Z5101,Z927,Z927⟩,⟨(R Z1654 u128 128),(R (R Z5609 u39 39) u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2529 49),Z6524,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3460,Z7552,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3528,(R Z7726 u128 128),(R u65 Z28 65)⟩,⟨(R Z988 u81 81),Z5139,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1763 u97 97),Z5659,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2586 49),Z6592,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3765,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1200,Z5251,Z1200,Z1200⟩,⟨Z1966,Z5865,Z1966,Z1966⟩,⟨Z2787,Z6815,Z2787,Z2787⟩⟩,⟨⟨Z472,Z4924,Z472,Z472⟩,⟨Z1368,(R (R Z5367 u20 20) u84 84),Z1368,Z1368⟩,⟨(R u108 Z2218 108),Z6134,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u62 Z2963 62),Z7179,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z599,Z5025,Z599,Z599⟩,⟨(R u29 Z1503 29),(R (R Z5484 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2359 109),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3272,(R (R Z7425 u16 16) u80 80),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3582,(R Z7786 u128 128),(R u65 Z65 65)⟩,⟨Z1108,(R (R Z5166 u39 39) u103 103),Z1108,Z1108⟩,⟨Z1828,Z5710,Z1828,Z1828⟩,⟨Z2626,Z6680,Z2626,Z2626⟩⟩,⟨⟨(R Z295 u72 72),Z3820,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1242,(R (R Z5285 u39 39) u103 103),Z1242,Z1242⟩,⟨(R u8 Z2046 8),Z5994,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2839 u103 103),Z6846,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z504,(R (R (R (R Z4944 u20 20) u39 39) u84 84) u103 103),Z504,Z504⟩,⟨Z1406,(R (R Z5389 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u108 Z2275 108),Z6192,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3018,Z7255,Z3018,Z3018⟩⟩,⟨⟨(R Z694 u16 16),Z5062,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1555 29),Z5531,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z6426,Z2435,Z2435⟩,⟨Z3335,(R (R Z7447 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1137,(R (R Z5204 u20 20) u84 84),Z1137,Z1137⟩,⟨Z1856,Z5743,Z1856,Z1856⟩,⟨(R u49 Z2687 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3855,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1304 u81 81),(R (R Z5323 u20 20) u84 84),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2107 u33 33),(R (R Z6044 u16 16) u80 80),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2856,Z6896,Z2856,Z2856⟩⟩,⟨⟨Z536,Z4968,Z536,Z536⟩,⟨Z1445,Z5424,Z1445,Z1445⟩,⟨(R u45 Z2302 45),Z6260,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z7304 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z768,(R (R Z5082 u20 20) u84 84),Z768,Z768⟩,⟨(R u93 Z1593 93),Z5571,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z6472,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3424,(R (R Z7474 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3712,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1169,Z5228,Z1169,Z1169⟩,⟨Z1936,(R (R Z5795 u39 39) u103 103),Z1936,Z1936⟩,⟨(R u62 Z2752 62),Z6777,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3885,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1342,(R (R Z5343 u20 20) u84 84),Z1342,Z1342⟩,⟨(R u108 Z2164 108),Z6090,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2887 u128 128),(R Z7067 u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z561,Z4995,Z561,Z561⟩,⟨(R u93 Z1487 93),Z5453,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7400 u16 16) u80 80),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5108,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5617 u39 39) u103 103),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2549 113),Z6540,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3465,Z7634,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3540,Z7739,(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),Z5144,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1789 u33 33),(R (R Z5672 u39 39) u103 103),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2590 49),Z6612,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3773,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1205,Z5259,Z1205,Z1205⟩,⟨Z1970,Z5960,Z1970,Z1970⟩,⟨(R Z2810 u39 39),Z6821,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z486,(R (R Z4929 u39 39) u103 103),Z486,Z486⟩,⟨Z1376,(R (R Z5373 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u108 Z2224 108),Z6146,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z2975 124),(R (R Z7190 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z5032 u39 39) u103 103),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5493,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2383 45),Z6362,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u62 Z3279 62),(R (R Z7432 u16 16) u80 80),(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,(R Z7811 u128 128),(R u65 Z69 65)⟩,⟨Z1116,Z5177,Z1116,Z1116⟩,⟨Z1837,Z5721,Z1837,Z1837⟩,⟨(R Z2651 u20 20),(R Z6700 u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z299 u72 72),Z3827,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5294,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u8 Z2050 8),Z6008,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2843,Z6853,Z2843,Z2843⟩⟩,⟨⟨Z508,Z4952,Z508,Z508⟩,⟨Z1410,(R (R (R (R Z5393 u20 20) u39 39) u84 84) u103 103),Z1410,Z1410⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6212,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z3026 124),Z7267,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z718 u80 80),Z5066,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1565 29),Z5538,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6436,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3352,(R (R (R Z7452 u16 16) u80 80) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1144,Z5210,Z1144,Z1144⟩,⟨Z1860,Z5757,Z1860,Z1860⟩,⟨(R u113 Z2719 113),Z6758,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3868,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1311,(R (R Z5329 u20 20) u84 84),Z1311,Z1311⟩,⟨(R u109 Z2121 109),Z6060,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2864,(R (R Z6934 u16 16) u80 80),Z2864,Z2864⟩⟩,⟨⟨Z545,Z4975,Z545,Z545⟩,⟨(R u124 Z1452 124),Z5432,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2313 109),Z6276,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7345,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R Z774 u80 80),Z5089,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1621,Z5597,Z1621,Z1621⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6488,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3434,(R (R Z7481 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3719,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1180,Z5235,Z1180,Z1180⟩,⟨Z1941,Z5803,Z1941,Z1941⟩,⟨Z2764,(R (R Z6781 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z420 1),Z4906,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1348,(R (R Z5351 u20 20) u84 84),Z1348,Z1348⟩,⟨(R u108 Z2175 108),Z6102,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2891 u128 128),(R (R Z7072 u16 16) u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z565,Z5003,Z565,Z565⟩,⟨(R u93 Z1491 93),Z5458,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3232 u61 61),(R (R Z7405 u16 16) u80 80),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z5117,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1730,(R (R Z5625 u39 39) u103 103),Z1730,Z1730⟩,⟨(R u113 Z2553 113),Z6556,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3491,(R Z7651 u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3559,Z7746,(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),Z5150,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1815 u97 97),Z5679,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2604 113),Z6624,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z281,Z3795,Z281,Z281⟩,⟨(R u8 Z1215 8),Z5264,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1974,(R (R Z5972 u16 16) u80 80),Z1974,Z1974⟩,⟨Z2820,Z6831,Z2820,Z2820⟩⟩,⟨⟨Z495,Z4936,Z495,Z495⟩,⟨Z1388,(R (R Z5377 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2235,Z6156,Z2235,Z2235⟩,⟨(R u124 Z2988 124),(R (R Z7194 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5043,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1527 93),Z5512,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z6404,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3319,(R (R Z7436 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R Z7836 u128 128),(R u1 Z89 1)⟩,⟨Z1122,(R (R Z5194 u20 20) u84 84),Z1122,Z1122⟩,⟨Z1848,(R (R Z5727 u39 39) u103 103),Z1848,Z1848⟩,⟨(R u124 Z2659 124),Z6714,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u8 Z306 8),Z3842,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u29 Z1260 29),Z5309,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2070,Z6020,Z2070,Z2070⟩,⟨Z2847,Z6860,Z2847,Z2847⟩⟩,⟨⟨Z513,Z4957,Z513,Z513⟩,⟨Z1414,(R (R Z5407 u20 20) u84 84),Z1414,Z1414⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z6234 u16 16) u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 Z3031 124),(R (R Z7295 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z722,(R (R Z5074 u20 20) u84 84),Z722,Z722⟩,⟨(R u29 Z1569 29),(R (R Z5551 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u108 Z2466 108),Z6452,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3394,(R (R Z7457 u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z5215,Z1148,Z1148⟩,⟨(R u108 Z1864 108),(R (R Z5764 u39 39) u103 103),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u62 Z2736 62),Z6762,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u8 Z363 8),Z3876,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1323,(R (R Z5333 u20 20) u84 84),Z1323,Z1323⟩,⟨Z2136,Z6068,Z2136,Z2136⟩,⟨Z2870,(R (R Z6944 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z551,Z4981,Z551,Z551⟩,⟨(R u29 Z1468 29),Z5439,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),(R Z6292 u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7356,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5093,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1630 u16 16),Z5601,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2525 49),Z6504,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3454,(R (R Z7486 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3756,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1190,(R (R Z5239 u39 39) u103 103),Z1190,Z1190⟩,⟨Z1953,(R (R Z5819 u39 39) u103 103),Z1953,Z1953⟩,⟨Z2776,(R (R Z6785 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z441 65),Z4910,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103),Z1355,Z1355⟩,⟨Z2182,Z6114,Z2182,Z2182⟩,⟨(R Z2916 u61 61),(R (R Z7077 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z579,Z5008,Z579,Z579⟩,⟨(R u93 Z1495 93),Z5472,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3258 u128 128),(R (R (R Z7410 u16 16) u80 80) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z962 u17 17),Z5126,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1737 u33 33),Z5637,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2557 113),(R Z6568 u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3498,Z7688,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35234 ok35234)
