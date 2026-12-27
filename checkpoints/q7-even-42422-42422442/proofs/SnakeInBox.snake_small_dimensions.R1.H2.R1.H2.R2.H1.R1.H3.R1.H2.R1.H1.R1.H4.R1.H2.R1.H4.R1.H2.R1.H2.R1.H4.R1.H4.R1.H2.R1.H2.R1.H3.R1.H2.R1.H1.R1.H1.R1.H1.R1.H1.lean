import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s23166 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 94568603549726) (lf 155655) (lf 155655)) (node (lf 12282405043) (lf 82472499068936) (lf 12282405043) (lf 12282405043)) (lf 12544308438262509879364) (lf 9298276040563618382004)) (node (node (lf 774698310208405636) (lf 131954281152576) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8120639543) (lf 108861181181966) (lf 8120639543) (lf 8120639543)) (lf 17114587295) (lf 1139544861982818492)) (node (node (lf 12282224791) (lf 7379508371979579588652) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028284) (lf 101166210285606) (lf 175926223028284) (lf 175926223028284)) (lf 132506789388489) (lf 3522881)) (node (node (lf 7046897703) (lf 7822284278442500816950) (lf 7046897703) (lf 7046897703)) (node (lf 1486246156249423882) (lf 130855843250256) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 140203773485231) (lf 3359103))) (node (node (node (lf 10000343173) (lf 100067101294636) (lf 10000343173) (lf 10000343173)) (node (lf 134702322573477) (lf 107761266884616) (lf 134702322573477) (lf 134702322573477)) (lf 12618104422856248672278) (lf 140204444672231)) (node (node (lf 783713206178758790) (lf 1736788) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516157) (lf 114359142055956) (lf 516157) (lf 516157)) (lf 1990885) (lf 3416479)) (node (node (lf 1220745) (lf 7084369475098456277038) (lf 1220745) (lf 1220745)) (node (lf 117111747289221) (lf 130853024677926) (lf 117111747289221) (lf 117111747289221)) (lf 1941613) (lf 3244369)) (node (node (lf 15771984011) (lf 112163071557696) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323589) (lf 135256305746036) (lf 130306155323589) (lf 130306155323589)) (lf 132507192107217) (lf 117657408552976))) (node (node (node (lf 4765048839) (lf 1425454) (lf 4765048839) (lf 4765048839)) (node (lf 9002857885867424645268) (lf 8559928838321111941132) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1810643) (lf 9150697582724241866934)) (node (node (lf 14026940557) (lf 136355548954736) (lf 14026940557) (lf 14026940557)) (node (lf 8389107757) (lf 129752439291926) (lf 8389107757) (lf 8389107757)) (lf 15906676901) (lf 3277079)) (node (node (lf 1843345) (lf 7379517383576880857140) (lf 1843345) (lf 1843345)) (node (lf 126457260597382) (lf 129754720993336) (lf 126457260597382) (lf 126457260597382)) (lf 139104127639757) (lf 3539297)) (node (node (lf 130303739076749) (lf 116561923440716) (lf 130303739076749) (lf 130303739076749)) (lf 62128917192781) (lf 16309182643) (lf 6715425569931664982032))) (node (node (node (lf 13490069641) (lf 139650057355316) (lf 13490069641) (lf 13490069641)) (node (lf 105015642742935) (lf 114358605185036) (lf 105015642742935) (lf 105015642742935)) (lf 14832804045) (lf 136905708437736)) (node (node (lf 117110136283283) (lf 9371765731446508404766) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523341871) (lf 107763145932836) (lf 8523341871) (lf 8523341871)) (lf 16577847527) (lf 3424553)) (node (node (lf 1368103) (lf 9298059832039456702516) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 127556503011396) (lf 128106595147973) (lf 128106595147973)) (lf 9298240007368015970476) (lf 3457393)) (node (node (lf 16174669997) (lf 138552693194836) (lf 16174669997) (lf 16174669997)) (lf 132506252353681) (lf 136905641320629) (lf 7527172381168909221904)))) (node (node (node (node (lf 1204357) (lf 105563719991326) (lf 1204357) (lf 1204357)) (node (lf 16308953267) (lf 8560027915313891016712) (lf 16308953267) (lf 16308953267)) (lf 134705007206597) (lf 2023543)) (node (node (lf 1171471) (lf 112163608428616) (lf 1171471) (lf 1171471)) (node (lf 8120705081) (lf 127552879132686) (lf 8120705081) (lf 8120705081)) (lf 193520556818524) (lf 140204243271902)) (node (node (lf 14429905047) (lf 9297969755648862617644) (lf 14429905047) (lf 14429905047)) (node (lf 1581245) (lf 8560181054193896308774) (lf 1581245) (lf 1581245)) (lf 1117024664621465828) (lf 3227973)) (node (node (lf 7046733833) (lf 9150485880549023481910) (lf 7046733833) (lf 7046733833)) (node (lf 128656552321162) (lf 127557308317776) (lf 128656552321162) (lf 128656552321162)) (lf 1144046262788374702) (lf 3506559))) (node (node (node (lf 11074117765) (lf 1409068) (lf 11074117765) (lf 11074117765)) (node (lf 101716973625493) (lf 9076734907762302648328) (lf 101716973625493) (lf 101716973625493)) (lf 135804653068487) (lf 136905775440055)) (node (node (lf 44531361898505) (lf 2031736) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564861) (lf 1212436) (lf 1564861) (lf 1564861)) (lf 133056612319460) (lf 3547567)) (node (node (lf 1302559) (lf 105564793733166) (lf 1302559) (lf 1302559)) (node (lf 1026937276696404100) (lf 107764488110136) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 68727060930637) (lf 3424597)) (node (node (lf 11068316684945203691532) (lf 139650862661696) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 121509793800333) (lf 16175194321) (lf 138548129792016))) (node (node (node (lf 13355786375) (lf 138550143057966) (lf 13355786375) (lf 13355786375)) (node (lf 65424633258007) (lf 90169349013516) (lf 65424633258007) (lf 65424633258007)) (lf 1728715) (lf 66528440393833)) (node (node (lf 14026940553) (lf 139654620758136) (lf 14026940553) (lf 14026940553)) (node (lf 12685058221) (lf 1228822) (lf 12685058221) (lf 12685058221)) (lf 9003074085041038983332) (lf 3440927)) (node (node (lf 3557138469) (lf 7379562419573154644020) (lf 3557138469) (lf 3557138469)) (node (lf 44535120453701) (lf 1507384) (lf 44535120453701) (lf 44535120453701)) (lf 132507057823949) (lf 3309923)) (node (node (lf 11745452199) (lf 138552156323916) (lf 11745452199) (lf 11745452199)) (lf 53331750363153) (lf 68727329415253) (lf 9150395787665754980368))) (node (node (node (lf 5033287691) (lf 1490998) (lf 5033287691) (lf 5033287691)) (node (lf 7010591510958326464662) (lf 1146892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1826911) (lf 136905708339384)) (node (node (lf 117110136283269) (lf 112160789856286) (lf 117110136283269) (lf 117110136283269)) (node (lf 17114341567) (lf 127554355527716) (lf 17114341567) (lf 17114341567)) (lf 16577781927) (lf 3457325)) (node (node (lf 100617059360903) (lf 9298077846437966217268) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147913) (lf 1605700) (lf 128106595147913) (lf 128106595147913)) (lf 69826572574827) (lf 3424633)) (node (node (lf 12953428113) (lf 9298167936022699835476) (lf 12953428113) (lf 12953428113)) (lf 1080987069898653840) (lf 139104933028069) (lf 112159850332176)))) (node (node (node (node (lf 80273610948740) (lf 116558836432926) (lf 80273610948740) (lf 80273610948740)) (node (lf 31339638464533) (lf 91268592222216) (lf 31339638464533) (lf 31339638464533)) (lf 990909030104334484) (lf 69827109511223)) (node (node (lf 25840603750407) (lf 138551887888456) (lf 25840603750407) (lf 25840603750407)) (node (lf 12953526455) (lf 127552879132686) (lf 12953526455) (lf 12953526455)) (lf 15101321425) (lf 1148553160883421374)) (node (node (lf 100615985488007) (lf 7822284272944942678060) (lf 100615985488007) (lf 100615985488007)) (node (lf 11953940561512800755716) (lf 114360350015526) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1117024664621449416) (lf 3211591)) (node (node (lf 1333122668064702472) (lf 9150503894947532996662) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 59928820162629) (lf 130857453863016) (lf 59928820162629) (lf 59928820162629)) (lf 62129856946281) (lf 95667175669776))) (node (node (node (lf 13221798021) (lf 136350985551916) (lf 13221798021) (lf 13221798021)) (node (lf 134702859460773) (lf 1114120) (lf 134702859460773) (lf 134702859460773)) (lf 1108007568553951382) (lf 135805995245751)) (node (node (lf 1225023080250851336) (lf 131955623329876) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1564843) (lf 91269531746326) (lf 1564843) (lf 1564843)) (lf 7852564549) (lf 3244303)) (node (node (lf 10671546511) (lf 8855355985369596788782) (lf 10671546511) (lf 10671546511)) (node (lf 12027736550504451858438) (lf 108863999754296) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 68726792429613) (lf 3490139)) (node (node (lf 11611234445) (lf 9371900858127027437632) (lf 11611234445) (lf 11611234445)) (lf 8707800064226900869260) (lf 16175145169) (lf 7084261372214724771856))) (node (node (node (lf 11208417415) (lf 109963242962996) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855638) (lf 7674674273965792755724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510321741) (lf 13872496543863466164280)) (node (node (lf 12013723795) (lf 9371729702649489375262) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 8560036937906308562980) (lf 1564735) (lf 1564735)) (lf 7449927751) (lf 3260709)) (node (node (lf 10773348927599370608644) (lf 8855301945472603127860) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 44535120453641) (lf 127555697705016) (lf 44535120453641) (lf 44535120453641)) (lf 132507057627309) (lf 3244397)) (node (node (lf 16040452263) (lf 9371900864724097204300) (lf 16040452263) (lf 16040452263)) (lf 12396716473473078755344) (lf 66528306044981) (lf 7527091316375616405520))) (node (node (node (lf 13624270987) (lf 136351656640566) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651826838) (lf 81373390077966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8523604055) (lf 1711436585126035516)) (node (node (lf 10256777031044682629126) (lf 136350046027806) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819226783) (lf 9003056033251550101540) (lf 12819226783) (lf 12819226783)) (lf 66528037642313) (lf 3359035)) (node (node (lf 126456052433063) (lf 8265096207105371308084) (lf 126456052433063) (lf 126456052433063)) (node (lf 128107132035209) (lf 127556637229126) (lf 128107132035209) (lf 128107132035209)) (lf 69826438291503) (lf 3219847)) (node (node (lf 131953073684624) (lf 9298276029010826690656) (lf 131953073684624) (lf 131953073684624)) (lf 5839167571) (lf 136905641205941) (lf 131951059927056)))) (node (node (node (node (lf 2483200005) (lf 138549069316126) (lf 2483200005) (lf 2483200005)) (node (lf 93091568025198314593337380) (lf 7674674271766769500168) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1098999269653250196) (lf 69826975031351)) (node (node (lf 711647915559436422) (lf 131955086458956) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 136902151184565) (lf 91269397528596) (lf 136902151184565) (lf 136902151184565)) (lf 942181) (lf 3219847)) (node (node (lf 1237141) (lf 8855355984270085161004) (lf 1237141) (lf 1237141)) (node (lf 112713432342661) (lf 135251071254566) (lf 112713432342661) (lf 112713432342661)) (lf 15906726059) (lf 3457353)) (node (node (lf 11611234443) (lf 7527172407557188288576) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 130857722298476) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1657386792662171728) (lf 109960827043856))) (node (node (node (lf 1543626759) (lf 100067235512366) (lf 1543626759) (lf 1543626759)) (node (lf 9002857885867424759972) (lf 130851011411976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 761939) (lf 135805189939383)) (node (node (lf 1187983) (lf 131955757547606) (lf 1187983) (lf 1187983)) (node (lf 4362575917) (lf 108861718052886) (lf 4362575917) (lf 4362575917)) (lf 15638241477) (lf 3195157)) (node (node (lf 1581215) (lf 138550143057966) (lf 1581215) (lf 1581215)) (node (lf 127007083520135) (lf 8781587028970692018232) (lf 127007083520135) (lf 127007083520135)) (lf 110016824881924623227781164) (lf 3440993)) (node (node (lf 15906218149) (lf 9298077857433082495048) (lf 15906218149) (lf 15906218149)) (lf 1712209) (lf 16443662547) (lf 9150359758868735950864))) (node (node (node (lf 1122313) (lf 123157382692916) (lf 1122313) (lf 1122313)) (node (lf 135802102669479) (lf 107761535320076) (lf 135802102669479) (lf 135802102669479)) (lf 8389369933) (lf 136905775554793)) (node (node (lf 1243022085866012676) (lf 9297969747952281223198) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8523358271) (lf 8560118002699601379364) (lf 8523358271) (lf 8523358271)) (lf 16040927463) (lf 3211559)) (node (node (lf 125356406571173) (lf 109963242962996) (lf 125356406571173) (lf 125356406571173)) (node (lf 57729259970569) (lf 134152767569976) (lf 57729259970569) (lf 57729259970569)) (lf 139104127393965) (lf 3211631)) (node (node (lf 131403384938639) (lf 9298239989218691383372) (lf 131403384938639) (lf 131403384938639)) (lf 114912724066449) (lf 112434676557187077582258228) (lf 105562780467216))) (node (node (node (lf 81000834017446539126980612) (lf 112163071557696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825655861) (lf 7674674275065304383502) (lf 3825655861) (lf 3825655861)) (lf 17114603743) (lf 139104597410012)) (node (node (lf 10671546515) (lf 9298113863140357341214) (lf 10671546515) (lf 10671546515)) (node (lf 1581121) (lf 7674674288259443916838) (lf 1581121) (lf 1581121)) (lf 136905372803303) (lf 3408193)) (node (node (lf 3825524773) (lf 9298167918430513791028) (lf 3825524773) (lf 3825524773)) (node (lf 1044945627757707400) (lf 135253218738246) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132507192090799) (lf 3441021)) (node (node (lf 1466419) (lf 9076428662987640897544) (lf 1466419) (lf 1466419)) (lf 16309215443) (lf 139104664330421) (lf 9150539902853831098384))))) (node (node (node (node (node (lf 1161938600137375748) (lf 95668115193886) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 12148170899) (lf 6125057697579801018376) (lf 12148170899) (lf 12148170899)) (lf 134704470319301) (lf 9150688575524852891828)) (node (node (lf 918813498284261508) (lf 136352327729216) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362543157) (lf 114358739402766) (lf 4362543157) (lf 4362543157)) (lf 1843297) (lf 1720444884563640382)) (node (node (lf 14429708439) (lf 7527082324569524437036) (lf 14429708439) (lf 14429708439)) (node (lf 175926223028280) (lf 107763280150566) (lf 175926223028280) (lf 175926223028280)) (lf 136904835899593) (lf 3547567)) (node (node (lf 7046750217) (lf 9298023804341949300790) (lf 7046750217) (lf 7046750217)) (node (lf 15772262603) (lf 134154378182736) (lf 15772262603) (lf 15772262603)) (lf 140203773452463) (lf 3383707))) (node (node (node (lf 11074084997) (lf 105564659515436) (lf 11074084997) (lf 11074084997)) (node (lf 134702322573461) (lf 108860778528776) (lf 134702322573461) (lf 134702322573461)) (lf 135804116164807) (lf 140204444672215)) (node (node (lf 1187857) (lf 1753174) (lf 1187857) (lf 1187857)) (node (lf 516139) (lf 127553281785876) (lf 516139) (lf 516139)) (lf 1925351) (lf 3449251)) (node (node (lf 1515669) (lf 7527091332868290822190) (lf 1515669) (lf 1515669)) (node (lf 1026937276964864197) (lf 134151559610406) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 68727060930667) (lf 3293521)) (node (node (lf 1053937981860438154) (lf 8265060184905422045248) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912724033677) (lf 1998964) (lf 114912724033677) (lf 114912724033677)) (lf 16175194349) (lf 123154966773776))) (node (node (node (lf 9597689991) (lf 116559910174766) (lf 9597689991) (lf 9597689991)) (node (lf 1499191) (lf 81373255860236) (lf 1499191) (lf 1499191)) (lf 1810635) (lf 9372063017957162926262)) (node (node (lf 14026940557) (lf 138554572243056) (lf 14026940557) (lf 14026940557)) (node (lf 12953559221) (lf 130851950936086) (lf 12953559221) (lf 12953559221)) (lf 16443547845) (lf 3326231)) (node (node (lf 1843393) (lf 7527091336166825705524) (lf 1843393) (lf 1843393)) (node (lf 1035945575462789254) (lf 130854232637496) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 139104127639725) (lf 3162467)) (node (node (lf 8707709974640019669132) (lf 123158993305676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 53331750395921) (lf 1108019665060905138) (lf 7084360451406527102992))) (node (node (node (lf 900799099506311300) (lf 105565330604086) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 135802505322663) (lf 127552744914956) (lf 135802505322663) (lf 135802505322663)) (lf 16980353237) (lf 1121531563521933496)) (node (node (lf 12147925125) (lf 105563719991326) (lf 12147925125) (lf 12147925125)) (node (lf 8523341855) (lf 108862657576996) (lf 8523341855) (lf 8523341855)) (lf 16040911047) (lf 3457321)) (node (node (lf 3691372583) (lf 9371846808334429126708) (lf 3691372583) (lf 3691372583)) (node (lf 110514274869385) (lf 129755526299716) (lf 110514274869385) (lf 110514274869385)) (lf 9298226494919463764140) (lf 3482023)) (node (node (lf 12953444497) (lf 139652339056726) (lf 12953444497) (lf 12953444497)) (lf 1080987069898653896) (lf 139104664576213) (lf 109960827043856)))) (node (node (node (node (lf 1138823) (lf 109961766567966) (lf 1138823) (lf 1138823)) (node (lf 1089971177462849682) (lf 9002749773083725561864) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 121510330671253) (lf 69827109511283)) (node (node (lf 17043571204107) (lf 1638472) (lf 17043571204107) (lf 17043571204107)) (node (lf 106115288719541) (lf 129751902421006) (lf 106115288719541) (lf 106115288719541)) (lf 1585320401457348688) (lf 140204243271870)) (node (node (lf 100615985488019) (lf 100067101294636) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581241) (lf 108862791794726) (lf 1581241) (lf 1581241)) (lf 1080992019110461640) (lf 3260741)) (node (node (lf 7046897673) (lf 9371846809433940754486) (lf 7046897673) (lf 7046897673)) (node (lf 1679437) (lf 130855843250256) (lf 1679437) (lf 1679437)) (lf 1144046262788341934) (lf 3539327))) (node (node (node (lf 13221601413) (lf 116559775957036) (lf 13221601413) (lf 13221601413)) (node (lf 134702591025317) (lf 114358336749576) (lf 134702591025317) (lf 134702591025317)) (lf 135804116066455) (lf 136905775308983)) (node (node (lf 44531361882121) (lf 2064508) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548467) (lf 134150351650836) (lf 1548467) (lf 1548467)) (lf 1876069) (lf 3383707)) (node (node (lf 1288081172555022350) (lf 7527172397661583638574) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1026937276964839556) (lf 8707746009480191049784) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 68727060930605) (lf 3424599)) (node (node (lf 11068532865973856059428) (lf 8855392024062220468288) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 130305886822541) (lf 132507057856721) (lf 139647641436176))) (node (node (node (lf 10134610055) (lf 139649654702126) (lf 10134610055) (lf 10134610055)) (node (lf 65424633159703) (lf 91268860657676) (lf 65424633159703) (lf 65424633159703)) (lf 122060556353738) (lf 66528440393785)) (node (node (lf 1712273) (lf 139654889193596) (lf 1712273) (lf 1712273)) (node (lf 16980091061) (lf 6789149506826970382372) (lf 16980091061) (lf 16980091061)) (lf 1892455) (lf 3473695)) (node (node (lf 6778429477) (lf 7527136372163099492404) (lf 6778429477) (lf 6778429477)) (node (lf 57729259987013) (lf 8707908139066776682552) (lf 57729259987013) (lf 57729259987013)) (lf 132507057823917) (lf 3342691)) (node (node (lf 11745452175) (lf 139651667968076) (lf 11745452175) (lf 11745452175)) (lf 62127843385361) (lf 68727329415221) (lf 9297969740255699828752))) (node (node (node (lf 9597722763) (lf 116560447045686) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651925158) (lf 9076842996352382992396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510338135) (lf 136905574121656)) (node (node (lf 954862087049461892) (lf 7822338308443889827870) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819292335) (lf 129753378816036) (lf 12819292335) (lf 12819292335)) (lf 15503777959) (lf 3522861)) (node (node (lf 127005875364007) (lf 131953475846196) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035269) (lf 127556503011396) (lf 128107132035269) (lf 128107132035269)) (lf 69826572574823) (lf 3449251)) (node (node (lf 16174817453) (lf 9150666041026793046100) (lf 16174817453) (lf 16174817453)) (lf 1080987069898621072) (lf 139104933028053) (lf 8855355968876922372112)))) (node (node (node (node (lf 1089541) (lf 117658348077086) (lf 1089541) (lf 1089541)) (node (lf 64325255864357) (lf 8560036922513145774088) (lf 64325255864357) (lf 64325255864357)) (lf 1098999269653364884) (lf 66528440148023)) (node (node (lf 9961448974183116652550) (lf 139651399532616) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 136902151184567) (lf 129751902421006) (lf 136902151184567) (lf 136902151184567)) (lf 15101305041) (lf 3162371)) (node (node (lf 118208171532423) (lf 8855301941074556616748) (lf 118208171532423) (lf 118208171532423)) (node (lf 11953940565911115702276) (lf 127554489745446) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 7449976939) (lf 3227975)) (node (node (lf 3154485291) (lf 9371864823832450269238) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 134155988795496) (lf 44535388872717) (lf 44535388872717)) (lf 62129856946257) (lf 98965710602256))) (node (node (node (lf 7231862348606289805445) (lf 138550008840236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702859460757) (lf 9003056017858387312648) (lf 134702859460757) (lf 134702859460757)) (lf 1108003719927611542) (lf 140204310323415)) (node (node (lf 1225023080250834952) (lf 136353669906516) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1466539) (lf 101165136543766) (lf 1466539) (lf 1466539)) (lf 6778560549) (lf 3457297)) (node (node (lf 14966579351) (lf 123156980039726) (lf 14966579351) (lf 14966579351)) (node (lf 1468229559387742214) (lf 114361557975096) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 68726792233005) (lf 3318163)) (node (node (lf 15906218155) (lf 9298276011418640646208) (lf 15906218155) (lf 15906218155)) (lf 8707854109071898132620) (lf 1085498367919587536) (lf 9150296708473952649232))) (node (node (node (lf 13355901063) (lf 112162266251316) (lf 13355901063) (lf 13355901063)) (node (lf 101717107957927) (lf 101164465455116) (lf 101717107957927) (lf 101717107957927)) (lf 8389402717) (lf 1693419988264583224)) (node (node (lf 14161207443) (lf 98966650126366) (lf 14161207443) (lf 14161207443)) (node (lf 4362592311) (lf 9002758795676143108132) (lf 4362592311) (lf 4362592311)) (lf 7449927719) (lf 3309861)) (node (node (lf 99517413499013) (lf 9150449850652492824628) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 8781713129760258621496) (lf 57729259986953) (lf 57729259986953)) (lf 139104127590605) (lf 3309933)) (node (node (lf 12819226767) (lf 8855401037858544992332) (lf 12819226767) (lf 12819226767)) (lf 101553901350691461164236816) (lf 66528305913909) (lf 100065222246416))) (node (node (node (lf 909820592747806859) (lf 138550679928886) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 9076653868811560468630) (lf 82472901722126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6376054815) (lf 14020088509751603462204)) (node (node (lf 10256777044239291965458) (lf 138549069316126) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 17114325167) (lf 127554355527716) (lf 17114325167) (lf 17114325167)) (lf 8121098345) (lf 3391803)) (node (node (lf 126455515504774) (lf 8855392017465150701620) (lf 126455515504774) (lf 126455515504774)) (node (lf 1044949476249747652) (lf 129755660517446) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 13503584177088541573222) (lf 3375485)) (node (node (lf 1080969475363537040) (lf 9298276037806919712880) (lf 1080969475363537040) (lf 1080969475363537040)) (lf 14430150867) (lf 136905641074869) (lf 136349106503696)))) (node (node (node (node (lf 4630683653) (lf 139648580960286) (lf 4630683653) (lf 4630683653)) (node (lf 101716973740197) (lf 8560117987306438590472) (lf 101716973740197) (lf 101716973740197)) (lf 1761367) (lf 140204444672243)) (node (node (lf 783705509597364358) (lf 136353133035596) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16711622837) (lf 7674674278363839266836) (lf 16711622837) (lf 16711622837)) (lf 1594336947366314084) (lf 3260675)) (node (node (lf 1237129) (lf 8265096202707324796972) (lf 1237129) (lf 1237129)) (node (lf 125908377215173) (lf 1359910) (lf 125908377215173) (lf 125908377215173)) (lf 16040943819) (lf 3244363)) (node (node (lf 15772000427) (lf 109964048269376) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082885) (lf 1933420) (lf 114912724082885) (lf 114912724082885)) (lf 1657386792662138960) (lf 112159850332176))) (node (node (node (lf 4764852231) (lf 105564793733166) (lf 4764852231) (lf 4764852231)) (node (lf 9002857885867424759956) (lf 134149546344456) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 778315) (lf 9372063017957968363734)) (node (node (lf 14026940559) (lf 136353804124246) (lf 14026940559) (lf 14026940559)) (node (lf 8389140541) (lf 114359276273686) (lf 8389140541) (lf 8389140541)) (lf 15638241445) (lf 3277077)) (node (node (lf 1843359) (lf 139649654702126) (lf 1843359) (lf 1843359)) (node (lf 127008023044231) (lf 9002947957855609290808) (lf 127008023044231) (lf 127008023044231)) (lf 139104396091627) (lf 3473761)) (node (node (lf 12684992653) (lf 131954818023496) (lf 12684992653) (lf 12684992653)) (lf 53331750395977) (lf 16443662515) (lf 95667175669776))) (node (node (node (lf 4899086345) (lf 131953475846196) (lf 4899086345) (lf 4899086345)) (node (lf 100617327796375) (lf 108861046964236) (lf 100617327796375) (lf 100617327796375)) (lf 15101305045) (lf 136905775554745)) (node (node (lf 10182981059645083369476) (lf 7084369466302363254814) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228309023) (lf 9002839860469435924516) (lf 4228309023) (lf 4228309023)) (lf 16577798375) (lf 3260711)) (node (node (lf 125355869642884) (lf 7896107282434980642868) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729796874249) (lf 108864805060676) (lf 57729796874249) (lf 57729796874249)) (lf 9298240007368016167116) (lf 3285391)) (node (node (lf 8781505959233624260750) (lf 9372026965513663807564) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 132506252353741) (lf 112434676557187076642734132) (lf 7822284257551779889168))) (node (node (node (lf 112711552835723) (lf 1572928) (lf 112711552835723) (lf 112711552835723)) (node (lf 66524279136309) (lf 101164599672846) (lf 66524279136309) (lf 66524279136309)) (lf 15101321375) (lf 139104597409980)) (node (node (lf 12282159251) (lf 9371909846634584522782) (lf 12282159251) (lf 12282159251)) (node (lf 1441187619047702584) (lf 101166210285606) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 132506789404873) (lf 3440961)) (node (node (lf 2617548809) (lf 9298276004821570879540) (lf 2617548809) (lf 2617548809)) (node (lf 1044949476249747592) (lf 1622086) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 140203907735783) (lf 3473789)) (node (node (lf 3691421747) (lf 6789041405042750504968) (lf 3691421747) (lf 3691421747)) (lf 14430134419) (lf 134705544077493) (lf 9298113855443775946768))))) (node (node (node (node (node (lf 1106053) (lf 98966650126366) (lf 1106053) (lf 1106053)) (node (lf 16308936883) (lf 6789140484234552836104) (lf 16308936883) (lf 16308936883)) (lf 117112149942421) (lf 9298262528114529304756)) (node (node (lf 918828891648401546) (lf 138551351017536) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 66524816023605) (lf 9076734911060837531662) (lf 66524816023605) (lf 66524816023605)) (lf 1585320401457348688) (lf 1720444884563509310)) (node (node (lf 12282159239) (lf 98967589650476) (lf 12282159239) (lf 12282159239)) (node (lf 175926223011896) (lf 8560172046994641551398) (lf 175926223011896) (lf 175926223011896)) (lf 136905372803273) (lf 3178821)) (node (node (lf 3825508361) (lf 7896107283534492270646) (lf 3825508361) (lf 3825508361)) (node (lf 13758980235) (lf 135253889826896) (lf 13758980235) (lf 13758980235)) (lf 1144046262788374758) (lf 3408255))) (node (node (node (lf 13221568645) (lf 109962706092076) (lf 13221568645) (lf 13221568645)) (node (lf 103916265447589) (lf 108860778528776) (lf 103916265447589) (lf 103916265447589)) (lf 118211661586583) (lf 140204444672183)) (node (node (lf 9346855575561) (lf 1835104) (lf 9346855575561) (lf 9346855575561)) (node (lf 417835) (lf 129752305074196) (lf 417835) (lf 417835)) (lf 1990887) (lf 3482023)) (node (node (lf 1515657) (lf 100067235512366) (lf 1515657) (lf 1515657)) (node (lf 954875284611965060) (lf 135251071254566) (lf 954875284611965060) (lf 954875284611965060)) (lf 68726792478797) (lf 3342673)) (node (node (lf 1417261) (lf 8855355995265201438784) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 2015350) (lf 130306155323533) (lf 130306155323533)) (lf 132507192074449) (lf 131951059927056))) (node (node (node (lf 10134560903) (lf 131953073193006) (lf 10134560903) (lf 10134560903)) (node (lf 31339772698647) (lf 82472767504396) (lf 31339772698647) (lf 31339772698647)) (lf 1827027) (lf 9372058511608756486326)) (node (node (lf 1187977) (lf 139654083887216) (lf 1187977) (lf 1187977)) (node (lf 12953559213) (lf 134150485868566) (lf 12953559213) (lf 12953559213)) (lf 16443547813) (lf 3359007)) (node (node (lf 123158188507280) (lf 100067638165556) (lf 123158188507280) (lf 123158188507280)) (node (lf 126458200121478) (lf 134152767569976) (lf 126458200121478) (lf 126458200121478)) (lf 130307900154029) (lf 3195235)) (node (node (lf 1433647) (lf 131955086458956) (lf 1433647) (lf 1433647)) (lf 62127843418129) (lf 2007157) (lf 98965710602256))) (node (node (node (lf 1138699) (lf 109963377180726) (lf 1138699) (lf 1138699)) (node (lf 135802505322647) (lf 129751768203276) (lf 135802505322647) (lf 135802505322647)) (lf 16980353229) (lf 136905708437688)) (node (node (lf 14295408773) (lf 9150449838557864919070) (lf 14295408773) (lf 14295408773)) (node (lf 12953575607) (lf 108862657576996) (lf 12953575607) (lf 12953575607)) (lf 16040911015) (lf 3244331)) (node (node (lf 6912663591) (lf 112162266251316) (lf 6912663591) (lf 6912663591)) (node (lf 128107132035271) (lf 134153572876356) (lf 128107132035271) (lf 128107132035271)) (lf 9298240007367613317292) (lf 3277173)) (node (node (lf 16174817455) (lf 138555109113976) (lf 16174817455) (lf 16174817455)) (lf 1008921229187940496) (lf 139104664576181) (lf 8855337954478412857360)))) (node (node (node (node (lf 1204359) (lf 112160789856286) (lf 1204359) (lf 1204359)) (node (lf 1482805) (lf 90169080578056) (lf 1482805) (lf 1482805)) (lf 134704470204565) (lf 69827109511271)) (node (node (lf 25840603766799) (lf 131954818023496) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639157) (lf 135249460641806) (lf 12416639157) (lf 12416639157)) (lf 193520556818512) (lf 140204243140798)) (node (node (lf 118208171532435) (lf 9150404810258172526636) (lf 118208171532435) (lf 118208171532435)) (node (lf 1613893) (lf 114360350015526) (lf 1613893) (lf 1613893)) (lf 1117020816129425608) (lf 3293509)) (node (node (lf 1333122668064718884) (lf 112162400469046) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 44535388921925) (lf 134154378182736) (lf 44535388921925) (lf 44535388921925)) (lf 1144045712696983726) (lf 86871082516496))) (node (node (node (lf 11074183301) (lf 117659287601196) (lf 11074183301) (lf 11074183301)) (node (lf 134702591025301) (lf 127552476479496) (lf 134702591025301) (lf 134702591025301)) (lf 1108007568553951430) (lf 140204310421719)) (node (node (lf 1224988445433233416) (lf 2080894) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1548459) (lf 90170020102166) (lf 1548459) (lf 1548459)) (lf 7852630117) (lf 3178765)) (node (node (lf 1288081174635470870) (lf 109962840309806) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1630279) (lf 107764488110136) (lf 1630279) (lf 1630279)) (lf 62129722466349) (lf 3359067)) (node (node (lf 11068532865973856059404) (lf 9150539929242110165056) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 8707854109071898132676) (lf 16175177961) (lf 6641539514444890226704))) (node (node (node (lf 11208351879) (lf 100067638165556) (lf 11208351879) (lf 11208351879)) (node (lf 93694038668630720082395158) (lf 9076545758776975998988) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1810525) (lf 66528440295481)) (node (node (lf 1543675923) (lf 7527046288075924013086) (lf 1543675923) (lf 1543675923)) (node (lf 16980091053) (lf 7305658340891777351716) (lf 16980091053) (lf 16980091053)) (lf 7047274567) (lf 3490079)) (node (node (lf 29140078338053) (lf 105565196386356) (lf 29140078338053) (lf 29140078338053)) (node (lf 40136939708425) (lf 8781695115361749106744) (lf 40136939708425) (lf 40136939708425)) (lf 139104396091597) (lf 3178861)) (node (node (lf 12819226791) (lf 8855392030659290234956) (lf 12819226791) (lf 12819226791)) (lf 62128917192721) (lf 68727597867093) (lf 7084369458605781860368))) (node (node (node (lf 13624254603) (lf 117659958689846) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925142) (lf 127552744914956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8523620447) (lf 2072701)) (node (node (lf 1237015) (lf 123155906297886) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 135250937036836) (lf 12819292319) (lf 12819292319)) (lf 9076870068535266164902) (lf 3391797)) (node (node (lf 127005338427527) (lf 136351522422836) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912455598217) (lf 114362497499206) (lf 114912455598217) (lf 114912455598217)) (lf 69826572574767) (lf 3539321)) (node (node (lf 16174653585) (lf 9298239993616737894484) (lf 16174653585) (lf 16174653585)) (lf 8855446076609772716176) (lf 139104933028021) (lf 9150503874056812068880)))) (node (node (node (node (lf 2483134469) (lf 131951999451166) (lf 2483134469) (lf 2483134469)) (node (lf 64325255864341) (lf 9002758780282980319240) (lf 64325255864341) (lf 64325255864341)) (lf 1098995421161226388) (lf 69826975260759)) (node (node (lf 96217938911371) (lf 1671244) (lf 96217938911371) (lf 96217938911371)) (node (lf 16711622839) (lf 82473304375316) (lf 16711622839) (lf 16711622839)) (lf 123709958095056) (lf 3187075)) (node (node (lf 118209782210711) (lf 8855337969871575646252) (lf 118209782210711) (lf 118209782210711)) (node (lf 117111747322053) (lf 129753513033766) (lf 117111747322053) (lf 117111747322053)) (lf 16040960235) (lf 3260743)) (node (node (lf 10994736874783114616842) (lf 136351656640566) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 59928820162573) (lf 135255500439656) (lf 59928820162573) (lf 59928820162573)) (lf 62129856913489) (lf 100065222246416))) (node (node (node (lf 1105927) (lf 139649520484396) (lf 1105927) (lf 1105927)) (node (lf 134702322458773) (lf 127552476479496) (lf 134702322458773) (lf 134702322458773)) (lf 1108007568553853078) (lf 140204310323383)) (node (node (lf 79724190736521) (lf 138552693194836) (lf 79724190736521) (lf 79724190736521)) (node (lf 104466222563498) (lf 107762206408726) (lf 104466222563498) (lf 104466222563498)) (lf 15906709733) (lf 3490065)) (node (node (lf 999903581552427150) (lf 131953073193006) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 127008023060679) (lf 8560226100085774745656) (lf 127008023060679) (lf 127008023060679)) (lf 110016382146554406048989228) (lf 3375457)) (node (node (lf 12684992677) (lf 9372081002112122585152) (lf 12684992677) (lf 12684992677)) (lf 8707854107422429315212) (lf 7986913395) (lf 9297870661063897497616))) (node (node (node (lf 13356032135) (lf 1474612) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669491) (lf 8707691942095406694412) (lf 135802102669491) (lf 135802102669491)) (lf 6241820749) (lf 1693419988264484920)) (node (node (lf 14161436819) (lf 7822230222052832739358) (lf 14161436819) (lf 14161436819)) (node (lf 4362592303) (lf 91270471270436) (lf 4362592303) (lf 4362592303)) (lf 7986798663) (lf 3326245)) (node (node (lf 125906229502117) (lf 9298023803242437673012) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 129754720993336) (lf 57729796874309) (lf 57729796874309)) (lf 139104127590573) (lf 3342701)) (node (node (lf 16040452239) (lf 9298167931624653324364) (lf 16040452239) (lf 16040452239)) (lf 123709085556937) (lf 68727329300533) (lf 7822239221555506102288))) (node (node (node (lf 1155085) (lf 139650191573046) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 91268994875406) (lf 1515577) (lf 1515577)) (lf 8523603999) (lf 139104664527069)) (node (node (lf 10256777044238822162438) (lf 139648580960286) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 17114325151) (lf 129753378816036) (lf 17114325151) (lf 17114325151)) (lf 7584161865) (lf 3350935)) (node (node (lf 126456052375686) (lf 9298113875234985246772) (lf 126456052375686) (lf 126456052375686)) (node (lf 936859236700815496) (lf 130855172161606) (lf 936859236700815496) (lf 936859236700815496)) (lf 13503521126143666995246) (lf 3391869)) (node (node (lf 131954281660560) (lf 6789032397843495747592) (lf 131954281660560) (lf 131954281660560)) (lf 16309199059) (lf 139104664461525) (lf 138548129792016)))) (node (node (node (node (lf 4630814725) (lf 95669054717996) (lf 4630814725) (lf 4630814725)) (node (lf 134702591025331) (lf 101164197019656) (lf 134702591025331) (lf 134702591025331)) (lf 65426781003799) (lf 136905775538391)) (node (node (lf 783713206245908618) (lf 138552156323916) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711688377) (lf 101165002326036) (lf 16711688377) (lf 16711688377)) (lf 1892581) (lf 3293443)) (node (node (lf 1515671) (lf 8855392013067104190508) (lf 1515671) (lf 1515671)) (node (lf 117111478853765) (lf 9003056034351061729318) (lf 117111478853765) (lf 117111478853765)) (lf 16040943787) (lf 3293515)) (node (node (lf 11745452171) (lf 8855337980866691924032) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871749) (lf 135255903092846) (lf 130305886871749) (lf 130305886871749)) (lf 1657386792527921232) (lf 1179664))) (node (node (node (lf 2617434119) (lf 109962840309806) (lf 2617434119) (lf 2617434119)) (node (lf 9002839869819446395028) (lf 6051171644292049518604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1558297154291384394) (lf 9372063017957968363702)) (node (node (lf 9731940489) (lf 138552827412566) (lf 9731940489) (lf 9731940489)) (node (lf 4094074925) (lf 114359276273686) (lf 4094074925) (lf 4094074925)) (lf 16443613413) (lf 3162391)) (node (node (lf 15101075615) (lf 9150539919346505515054) (lf 15101075615) (lf 15101075615)) (node (lf 126458200129735) (lf 114361557975096) (lf 126458200129735) (lf 126458200129735)) (lf 132507057873101) (lf 3490145)) (node (node (lf 15906349229) (lf 139651399532616) (lf 15906349229) (lf 15906349229)) (lf 62127843418185) (lf 16577880275) (lf 9150368766067990708240))) (node (node (node (lf 13490004103) (lf 136351522422836) (lf 13490004103) (lf 13490004103)) (node (lf 135801968418983) (lf 114358605185036) (lf 135801968418983) (lf 135801968418983)) (lf 15101305037) (lf 136905775456441)) (node (node (lf 12147925139) (lf 100066161770526) (lf 12147925139) (lf 12147925139)) (node (lf 8523341879) (lf 101166076067876) (lf 8523341879) (lf 8523341879)) (lf 15638257863) (lf 3309863)) (node (node (lf 125356406513796) (lf 8855337974269622157364) (lf 125356406513796) (lf 125356406513796)) (node (lf 12101532530700077006856) (lf 114362363281476) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 9298240007368016167084) (lf 3375473)) (node (node (lf 12953444525) (lf 131955623329876) (lf 12953444525) (lf 12953444525)) (lf 132505178579089) (lf 139104933028083) (lf 9150449830861283524624))) (node (node (node (lf 112711552868493) (lf 116561118134336) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362543159) (lf 101164599672846) (lf 4362543159) (lf 4362543159)) (lf 17114587351) (lf 139104597278908)) (node (node (lf 14429642899) (lf 9298275992726942973982) (lf 14429642899) (lf 14429642899)) (node (lf 1441187619047702584) (lf 8560118003799113007142) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 136904835915977) (lf 3473729)) (node (node (lf 7046750245) (lf 7379562420672666271798) (lf 7046750245) (lf 7046750245)) (node (lf 1044949476249731208) (lf 127557308317776) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 132507192058031) (lf 3506557)) (node (node (lf 3557187603) (lf 9076437670186895654920) (lf 3557187603) (lf 3557187603)) (lf 1089988771796639890) (lf 9298276040563618513108) (lf 9298167898639304491024))))) (node (node (node (node (node (lf 1138821) (lf 100066161770526) (lf 1138821) (lf 1138821)) (node (lf 12282388627) (lf 90169080578056) (lf 12282388627) (lf 12282388627)) (lf 134704470319253) (lf 9298276040562678857908)) (node (node (lf 918828891648401540) (lf 139650862661696) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8120639541) (lf 114358739402766) (lf 8120639541) (lf 8120639541)) (lf 1585320401457348688) (lf 1720444884026638398)) (node (node (lf 14429642887) (lf 7822230229749414133804) (lf 14429642887) (lf 14429642887)) (node (lf 1581247) (lf 108862791794726) (lf 1581247) (lf 1581247)) (lf 9150666052579048063176) (lf 3195205)) (node (node (lf 7046897701) (lf 8855337975369133785142) (lf 7046897701) (lf 7046897701)) (node (lf 15772246155) (lf 1704016) (lf 15772246155) (lf 15772246155)) (lf 1080995317913796782) (lf 3441023))) (node (node (node (lf 10000375941) (lf 112161729380396) (lf 10000375941) (lf 10000375941)) (node (lf 134702859493557) (lf 114358336749576) (lf 134702859493557) (lf 134702859493557)) (lf 135804116164759) (lf 136905775440087)) (node (node (lf 44531361898509) (lf 1966192) (lf 44531361898509) (lf 44531361898509)) (node (lf 1414164371881738282) (lf 130851816718356) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1990891) (lf 3514795)) (node (node (lf 101165137297544) (lf 9371765740242601426990) (lf 101165137297544) (lf 101165137297544)) (node (lf 1026932878649892996) (lf 7674728341350577111096) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 68726792478765) (lf 3391829)) (node (node (lf 59926403915789) (lf 138551351017536) (lf 59926403915789) (lf 59926403915789)) (lf 130306960629957) (lf 16175194345) (lf 136349106503696))) (node (node (node (lf 11208302727) (lf 136351119769646) (lf 11208302727) (lf 11208302727)) (node (lf 65424767508519) (lf 90169349013516) (lf 65424767508519) (lf 65424767508519)) (lf 1827019) (lf 2039929)) (node (node (lf 14026940553) (lf 138555109113976) (lf 14026940553) (lf 14026940553)) (node (lf 16980123837) (lf 135249997512726) (lf 16980123837) (lf 16980123837)) (lf 15369543845) (lf 3408159)) (node (node (lf 1351717) (lf 7822239241346715402292) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 135252279214136) (lf 1646665) (lf 1646665)) (lf 139104396091621) (lf 3228003)) (node (node (lf 61026049777679) (lf 136353133035596) (lf 61026049777679) (lf 61026049777679)) (lf 62128917192777) (lf 66528306159669) (lf 7822230214356251344912))) (node (node (node (lf 1006739467) (lf 112162400469046) (lf 1006739467) (lf 1006739467)) (node (lf 135801968320663) (lf 135249326424076) (lf 135801968320663) (lf 135801968320663)) (lf 1135030266232471756) (lf 1121531563521933496)) (node (node (lf 14295670933) (lf 9371810767442782191646) (lf 14295670933) (lf 14295670933)) (node (lf 12953575599) (lf 114360215797796) (lf 12953575599) (lf 12953575599)) (lf 16577781959) (lf 3391789)) (node (node (lf 10847144912193109417990) (lf 8855355988668131672116) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455614601) (lf 135253084520516) (lf 114912455614601) (lf 114912455614601)) (lf 1957999) (lf 3252619)) (node (node (lf 16174669969) (lf 9150593983432754987092) (lf 16174669969) (lf 16174669969)) (lf 1080978823225868432) (lf 134706483601589) (lf 9150485859658302554128)))) (node (node (node (node (lf 1204363) (lf 1294366) (lf 1204363) (lf 1204363)) (node (lf 64324987412517) (lf 6789149491433807593480) (lf 64324987412517) (lf 64324987412517)) (lf 1098999269653364932) (lf 69827109511255)) (node (node (lf 25840603750411) (lf 136352864600136) (lf 25840603750411) (lf 25840603750411)) (node (lf 136901614297269) (lf 1163278) (lf 136901614297269) (lf 136901614297269)) (lf 193520556802128) (lf 140203706269886)) (node (node (lf 118209782145171) (lf 7527136367765052981292) (lf 118209782145171) (lf 118209782145171)) (node (lf 46734412161093) (lf 8560226090190170095654) (lf 46734412161093) (lf 46734412161093)) (lf 1117024664621465800) (lf 3162439)) (node (node (lf 1333122666856742920) (lf 8855355989767643299894) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 59928551710733) (lf 129757942218856) (lf 59928551710733) (lf 59928551710733)) (lf 1974385) (lf 94567664025616))) (node (node (node (lf 13221666949) (lf 131952938975276) (lf 13221666949) (lf 13221666949)) (node (lf 103915996881045) (lf 135249057988616) (lf 103915996881045) (lf 103915996881045)) (lf 999917328870719638) (lf 140204310421687)) (node (node (lf 1225023080250851340) (lf 117661971955796) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1564851) (lf 91269531746326) (lf 1564851) (lf 1564851)) (lf 7315693637) (lf 3293453)) (node (node (lf 1288081174635470862) (lf 9150485876150976970798) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1468229558448218118) (lf 108863999754296) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 68726792429645) (lf 3391835)) (node (node (lf 11611234469) (lf 9298113881832055013440) (lf 11611234469) (lf 11611234469)) (lf 8117504253868195217548) (lf 16175177937) (lf 6715326490739862650896))) (node (node (node (lf 13355835527) (lf 105565196386356) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855654) (lf 7231952416195958210572) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6510321749) (lf 66528306077753)) (node (node (lf 14161191059) (lf 9297942726354516951070) (lf 14161191059) (lf 14161191059)) (node (lf 1135012671898681516) (lf 91270471270436) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 7986864231) (lf 3178789)) (node (node (lf 55528894341157) (lf 7822284277342989189172) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874311) (lf 9003056044246666379320) (lf 57729796874311) (lf 57729796874311)) (lf 139104396091565) (lf 3195245)) (node (node (lf 11745419407) (lf 9298113888429124780108) (lf 11745419407) (lf 11745419407)) (lf 12396716473473078755400) (lf 68727597867061) (lf 7379517363785671557136))) (node (node (node (lf 11476787339) (lf 131953610063926) (lf 11476787339) (lf 11476787339)) (node (lf 9076626847213796245654) (lf 129751768203276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510338079) (lf 1711436585662906428)) (node (node (lf 47832447049751) (lf 131951999451166) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325175) (lf 1343524) (lf 17114325175) (lf 17114325175)) (lf 1908841) (lf 3424567)) (node (node (lf 100067236438150) (lf 138550545711156) (lf 100067236438150) (lf 100067236438150)) (node (lf 128106595131529) (lf 114362497499206) (lf 128106595131529) (lf 128106595131529)) (lf 69826438324271) (lf 3187075)) (node (node (lf 105564794618000) (lf 9372081013107238862932) (lf 105564794618000) (lf 105564794618000)) (lf 1728595) (lf 136905641205973) (lf 9371864802941729341456)))) (node (node (node (node (lf 4630618117) (lf 136350046027806) (lf 4630618117) (lf 4630618117)) (node (lf 64324987297813) (lf 91268592222216) (lf 64324987297813) (lf 64324987297813)) (lf 9003002017000365523092) (lf 69826975162455)) (node (node (lf 96217938911367) (lf 116561923440716) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953526453) (lf 90169885884436) (lf 12953526453) (lf 12953526453)) (lf 876645) (lf 3195139)) (node (node (lf 7896026205551422750854) (lf 8265060173910305767468) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125907840344261) (lf 130853024677926) (lf 125907840344261) (lf 125907840344261)) (lf 15906726091) (lf 3293511)) (node (node (lf 11745468587) (lf 9298276005921082507318) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 1900648) (lf 59928551661581) (lf 59928551661581)) (lf 62129722695761) (lf 105562780467216))) (node (node (node (lf 1543577607) (lf 98967723868206) (lf 1543577607) (lf 1543577607)) (node (lf 6936804533563976614036) (lf 129751499767816) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 778333) (lf 140204310192311)) (node (node (lf 9731956873) (lf 139652204838996) (lf 9731956873) (lf 9731956873)) (node (lf 4362575925) (lf 8560172038198548529174) (lf 4362575925) (lf 4362575925)) (lf 16443580645) (lf 3522833)) (node (node (lf 1302673) (lf 136351119769646) (lf 1302673) (lf 1302673)) (node (lf 118210990497927) (lf 8707800052675719594040) (lf 118210990497927) (lf 118210990497927)) (lf 110016824881924623630434348) (lf 3408225)) (node (node (lf 11611185293) (lf 8855355999663247949896) (lf 11611185293) (lf 11611185293)) (lf 8707854109071898083468) (lf 16577896691) (lf 94567664025616))) (node (node (node (lf 7305658333200028598407) (lf 116560312827956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135802505339063) (lf 101164465455116) (lf 135802505339063) (lf 135802505339063)) (lf 8389369941) (lf 1693419988130267192)) (node (node (lf 945853788350218387) (lf 9150395795362336374814) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362592287) (lf 101166076067876) (lf 4362592287) (lf 4362592287)) (lf 6912794663) (lf 3162407)) (node (node (lf 98967590576260) (lf 7527172400960118521908) (lf 98967590576260) (lf 98967590576260)) (node (lf 44535120437257) (lf 130854232637496) (lf 44535120437257) (lf 44535120437257)) (lf 130307497500845) (lf 3162479)) (node (node (lf 131403384971407) (lf 9150666036628746534988) (lf 131403384971407) (lf 131403384971407)) (lf 132505178579145) (lf 68727329169461) (lf 9150404794865009737744))) (node (node (node (lf 42334217707533) (lf 109964048269376) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737953558581) (lf 8560036925811680657422) (lf 35737953558581) (lf 35737953558581)) (lf 15101321431) (lf 139104664527037)) (node (node (lf 10256777044239291965446) (lf 9150539910550412492830) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9371810785588483047582) (lf 134151425392676) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 8121032777) (lf 3375425)) (node (node (lf 1035927981531652230) (lf 9150593965840568942644) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560226109437932765320) (lf 134153707094086) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140203907735787) (lf 3416479)) (node (node (lf 131954281644176) (lf 76974940848136) (lf 131954281644176) (lf 131954281644176)) (lf 14295916691) (lf 139104664461493) (lf 139647641436176)))) (node (node (node (node (lf 9463472261) (lf 98967589650476) (lf 9463472261) (lf 9463472261)) (node (lf 99517816152213) (lf 107761266884616) (lf 99517816152213) (lf 99517816152213)) (lf 65426780905495) (lf 136905775538359)) (node (node (lf 783713206245908614) (lf 139651667968076) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1116998273120780468) (lf 107762072190996) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1925349) (lf 3350935)) (node (node (lf 12416376969) (lf 9150395804158429397038) (lf 12416376969) (lf 12416376969)) (node (lf 125908377247941) (lf 127554489745446) (lf 125908377247941) (lf 125908377247941)) (lf 1071986469458493610) (lf 3539277)) (node (node (lf 15772016811) (lf 9150485886046581620800) (lf 15772016811) (lf 15772016811)) (node (lf 112713566560397) (lf 1949806) (lf 112713566560397) (lf 112713566560397)) (lf 132507192107241) (lf 116557896908816))) (node (node (node (lf 4764917767) (lf 112161863598126) (lf 4764917767) (lf 4764917767)) (node (lf 9002857884217955877012) (lf 6789041407241773760524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827037) (lf 9372063017957968232630)) (node (node (lf 9731940489) (lf 139652339056726) (lf 9731940489) (lf 9731940489)) (node (lf 8389107765) (lf 127553416003606) (lf 8389107765) (lf 8389107765)) (lf 15906676933) (lf 3211543)) (node (node (lf 1581201) (lf 9371900848231422787630) (lf 1581201) (lf 1581201)) (node (lf 117661167575174) (lf 127555697705016) (lf 117661167575174) (lf 117661167575174)) (lf 132507057873069) (lf 3514795)) (node (node (lf 15906218125) (lf 9371909869724328706120) (lf 15906218125) (lf 15906218125)) (lf 44535388905489) (lf 16577880243) (lf 9297942718657935556624))) (node (node (node (lf 13490004101) (lf 138550545711156) (lf 13490004101) (lf 13490004101)) (node (lf 135801968418967) (lf 9076734909961325903884) (lf 135801968418967) (lf 135801968418967)) (lf 16980386013) (lf 136905641238713)) (node (node (lf 14295408787) (lf 9150404802561591132190) (lf 14295408787) (lf 14295408787)) (node (lf 4228243487) (lf 107763145932836) (lf 4228243487) (lf 4228243487)) (lf 15638257831) (lf 3326247)) (node (node (lf 1026919682631049348) (lf 9150485879449511854132) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 114912455614661) (lf 114362363281476) (lf 114912455614661) (lf 114912455614661)) (lf 8855504637150434525356) (lf 3408241)) (node (node (lf 11745468561) (lf 136353669906516) (lf 11745468561) (lf 11745468561)) (lf 132506252353737) (lf 136905641320661) (lf 9371810759746200797200))) (node (node (node (lf 112711552835717) (lf 117660629778496) (lf 112711552835717) (lf 112711552835717)) (node (lf 66524816023607) (lf 107761669537806) (lf 66524816023607) (lf 66524816023607)) (lf 14967038111) (lf 139104060407996)) (node (node (lf 10671546503) (lf 7084360466799689891884) (lf 10671546503) (lf 10671546503)) (node (lf 1441187619047702584) (lf 9002839861568947552294) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 136905372803301) (lf 3506497)) (node (node (lf 3825524745) (lf 7527136373262611120182) (lf 3825524745) (lf 3825524745)) (node (lf 1663051) (lf 129756331606096) (lf 1663051) (lf 1663051)) (lf 140203907735727) (lf 3539325)) (node (node (lf 7717953587) (lf 81372987424776) (lf 7717953587) (lf 7717953587)) (lf 64327135043605) (lf 9298276040563618513076) (lf 9298275985030361579536))))))
set_option maxRecDepth 524288 in
private def p23166 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a6e38e8380854f1bcc15341958dca0652001c69b00051a4e34980028d3b1a740014ce189c60cf2197c03b065d337e26f8c1c8eb3139c3ac4c11809a3042625c2ef18952f7602a8bdc977711945dd4cdd87460c9a66dc3f30859336607c801099af16dc3224cd584460ad2669c047039e05ca668c3630681333e0248340999b138c1a04ccb8a2a156a653c4bf194d2ed60fa874303ed1bd61758bb48dbf1bd436f4cc9870a0eca129c2530569331e2748170998b05d40b9825303991c9e3bb872681a7315c22580d307f9102e0df81f6880b102c2024ca580a2099c5f7417780a2099c0bb40b98172027264ac04f06892f7e2748c948ee301545ef4429885232923acc05308560d0a3a2c57509361d643b88744998711842094c2988da30a2660c2e504d932fe26c85a70a1532f6658850a8e9f1dc43a74cbb818a018a378c7830de20a9a65cc30b03ed32de2db863a8127024c19746c38dea1b0a65ac4b50a2a167c2af40db842a0ffc06d432f89a20cba659c4a70b0d1c4e26e836906811066315826e882b105422084188d6318ac219409381261ac43894cb1893e161a657c449088e10b2656c4a10c751af607a87050ede1af2653c02b194d32ae28985348d731dc435c80d89953033407a4c11839e3042653c3ab064d0ea61d4839f08953296211844a9947186c2544ca18b5a142264fc25d04c60ad264ec3610a1506ce2ad855f0cee06ca64dc4dd06c2326625c850c992f12d42844c9584b205d2649c59f09b2161a644cc890ab532460cf82b4991f00bc09341b1837606c415a4c8d888e0eb2645c4a70b19322625385fc886b18f42c084a8886710cc222843497e301545f84c8787e610c2642c5b7098612a2641c0f50d821c52138c4e700920d0a137c26f055e09c2640c4b70cbe14323adc5fd040a1592358c7670d611b6e36d86c18eb61b02120c04f068108f612082ab04792f4602a8bd098ff040c23f8430921324244aa82c111fd242615d82b70572242263ec43f05de1a32303c6251831180616b846f189d159630384a10c0115862b2849f0ac131ee1ea845d076d31e622c8077188e14cc0d6877b0dd31d8c37449af8b9e174c4d746eb8e061baa63bc4c702bd1016202844a98eb01ac0404c738b6e17fa12bc5b7098617fa12ac25704aa0ad2638c2eb04d131be6378b7c96732cd459c8591166d31be5c1864f166531b615a86438b7e082a31fc63f094a190a0bbc4e902ed31ae04d819900d6070a634c45b08ba0caa377c76b0ddd319e1fa85c298cb01ac04c4c63833200423b2cba10c9e2d1a368c6d10eb61d92630c2010569192e3258b3e8f8f31843e585cd0f8d31862e785d30ff51c8e399872298bf0034607472988021de43b5872898bb00941944c5b895216f42254c5989b214225e5c2a70dee1e0c3784775979605423b4c2d505f91a863ba86a10e6e1222351c6a30ed11c3e3b7870e836706cc15a4c578b72112a62ac5f90cf9314e0818c5188fe04d2043c48105ea1a3a042c085000e021a627cc41091131362308315075d312e23e86370d19302616a8c08989317d42f184a8988f0b042998670988b0aec229846b1887122c620c301187f1cf439f86fe987b0ba423c868d09c20b1c22f8c3b8cfe14546174c3988f230d261bc4630bd61a0261ac2e90d1d30ce210872b0d9130c6232867e985f19f433f85b7097a12a234cc02f06491a5e00186990d2d30b628d83889847014c6114c2b8c361a3422285c29853122c613c687184b2e9c39a4c2388562f8a610c2f30d21307e25c8322983b12ec2854c1b852a19a260cc2ef0d15305e2758172982b16c41b2850e881308d40754403880610242254c1389060512608c4df02e5303e0078098981b11841d94c0b840209aa604c2bb0601301e44d80771061301603b8820980700c40084c0187e6112a5ffc3610da92ff625f83a706551d5e3b7875697f70b0c0a24bf9898e00c4193470d8e661c325fbc5b103e92fd61b286d589ba0d0234fc69f0da907360e681c905692fae03880988d8b2fac36246ab8d561b125f9c17709ca13a43484bf189d60d025f7c4e902e92fb609d880897d71e0c39a4be981be03940084be7894e17fa5f2c46108212f8e273834497c32f3c2454bdf89d60d125eec4eb02ed2f6e22e83d5075d1aee3ad86ba8ea31d9c3a84bd98b6e17f25ebc45d075d2f5622f8bd3859619fa383c7710e0d2f4627581748dcf1ddc37346ab8d561cd42454bcf97621cda395c6a30e552f3640d8139110d2f2e38687330da52f2623283b48ebb173c15f866e8b331d742cc4bc789b6141a288c49d0c79143e287849d0a212f1625284a70b091e0624e849f0b091d7e3ba852b0d421d7c2ce475d8f021e0c3ae476181d20c8420c46a58d4a1d825e1cba70ee52f061398bbf8566076a36bc6d70ede1c125dec38508952eee16685590d012ee60218063000e026235ac58b05f902be37f80af0d4f1a9c35a4bb78df21bb63bb86ec976b08043a1c19705920ad22c5cbb10df116262618328813f1624251858a813b0274005809e8e031e2c17e86a98d521c0234ac6950e86126a5d9c3f308252ec63bb8774975f010c04c4bad8dee2eae3c186c497531e24366c73f0d992e9e3c18780860b0c04181c7810f061bda150c30505420c0a247c46f05ae04b2246c383075910de24784370919) (q (ReplayFast.packedGroup 6 0x2e9c23a8e45025a182407684309c8f11441e0848a854b0a940d44e4585c61a126bec4711af9390e30f86291c11390622e83db092938fe15c82fa884311bc0778421091e10e46f8457f8afe021a619cc33025938f613e82a0816304bc36580b09c771224612cc250d09357e2408d5e9c7310fc2228da18be6368271bc10105da09a271ac5ed0cf538ce15d8d809c63188c3324e2f8ab230c2651c62119451dbe17a8481010e1a342bd8ca2874f0bd43b7439d873a0e9c2254cfb805e33ea686c36f1a19354e02384e91aa5322625e8c889c5b17ac33e4e2b823610c2709c35f1c2538a65f08670838300a40e04e27806210321d2c1bf074a02120e0c4c10382056a712c05d0021388e011840c9c4303140fb4e1f8b5a12d469a4dcb89c2161a206c1b91b95102620684089c3b12ec68b4e1b803e018a0eac1d50139386623a812e982f015460b46e98dd21bf2649c5151925385e2ee85c297cf2f9c2ae4e15894e158a709c4bf07420c9a708c4a30ac51dd63ba83109be711bc6f94e0f85ae0bfa62ac46305963152706c4eb00aa354a705c22b02b1382629e85490951381e23f862b022a10c2377c6ef0df5044e28d844a821b043408980109c0b0fcc2084e038a8e14ec2544e018bca17dc2544dff88da35e461284889bfb129424e86029bf70df41ba84dd068935e616e8d788d6f1adc3a04df980b602ca6fbc4fb066a0dca6fac449088e10c26f9c12f1be31b142444def86ae0d5451a4b6b96be28841ad8b6a8eb71d6c11b4ded897a15746f5c4a70c0937a61798de78c4611f43464dd18afe378a4c4c6371ba1257e4c4895f04fe25024c4c28504ee26226c5c2851b15379623c8de385e61a3a6f0c2fd1bbf0c0c3424ddd88be19fa6edc4530eb937661fd80d69baf0b1c33f4dd5888210c26e9c56d1b9d3746084826c9b9f0b8c23a86869b9b0b044484dcb8982056a6e4c5bd07f9371e26081589b8b189434642a5854a08626e1c159098a13043404d7988da35e2623c459188d37062bf86069b7f17b433e42738c1209ca6dec16918e11a7634e871c9b77152c29f84a89b730b646c9c4711b2536de16c86849b6b0a0c3b44db3857e175c3374d9d859a36726d8c28305f936be2b686869b5b080411d4dab888e0eca379c6f30ef936a635a866e9b4f162c3384da588920eca6d1c2cd08be19f26d0c0e70825367e37786c89b3b117c6c44d9b89860c9a6ccc4e502e1365e2708c2e9b2b0fdc06b476d8d521db26c9c60f0d093646260815c9b1f13cc2ce4d8d87e610ba6c5c5d30ca516662b685989adb12846b64d898a9e19fa242c72d090916662cc8686978b13845e24d8785c61a145d4812e9b0b139c19e4d8387e6103a6c0c4570b9a19ba6bfc6530d461e1a6bec6190d0935ee16e8d798c221a126bbc7811aad1de635187789aeb139c6674d73898a05626b8c38908951d2e017874a9adf12f42ff8d6d894e156a6b5c02d02ad35a6076860904d9359e25d81589acb014c19f46cb8d661b2a129c2eb04a6076a6b1c4bb1ac3008c0ad473f86d21cfa6afc2f50d19357623c868c996712946594d5b8b4a142a6acc6f70601355e26c850a993b12e464e4d43898e350a6aac5bb0415354e26380311a3935460b986f502e9353e146826c9a9b131c018832a9a9714740d14d49819e0ff26a3c4a7093e180a6a2c02d046a34aa6a1c031065135060038388978300bc5e04cdd80563372696c4b91a5908a6114815c97ff01545ff4d3f80a61b5269ec4b3062134be26e8d2e9a7716c41b5850a9a73039c11d4d378706147a69ac4dd0a1534ce100826c998b01546624d31818616c40fb4d2f86ca0902696c361064d34ae262815c9a530804175826c9a4f10fc2184d25893a0d02691c0e71765348607e80d69a3f12ec0ad4d1d82ea05cc0ae86f502b5346e263815c9a330dc468bc5b10a153456012836d00c5344e263815a9a2306dc0ad471380921c4a687c02302ad343602486d49a1701241b48062876f00941b7806287630ec422183b695db2bb45564d098bba12a2683c4890dca1cda682c201046d340e27481729a03067c2544cff897a19aa67ec5f30be20caa67dc40d065533e6251855a99ef1e0462c459f89b212d42cf850899eb12dc26d86590a112f165e2864499e7117c33c4cf189c60d12677c45b082133b622e83ac99d7111c03940e181c2035a674c2a904e5339e0128ce589720c9a671c4db0cba1432576c41f15d932de22284949943136c32c8cb698f3081c06b4c3d808e1d1a61cc7210e112fb60238062978310342c4478380920cfa39fc0490e7d1dde320863b05da1dbe24081348ed70e14039476785d62f023b1c4b50b3e142a392c06d073e30b236fc6df0e491d8633585b70cd11d2e25f83268e932b8c1a78ae88e8f07442728172868713ac1a1473f89ba0d0a0d9c4bd036510d627084348e7b0b0463c4733896a3282325c6490c951cc661e8c388e5f050c5f6470388c21d8235bc7030d6d1bce39f86f28e5b1cfc39e469b8e661a6a34ec7330d391c5e39987168d5f1ccc35747198ec61c62371c7630dc51ace3b186b28dc31dac37046e58eee1b92153c777054d10f63c1843c87031d9c1c041958ece0652390c7670e411a4e3b7869289371d2c24d471d8e92126a38dc747093510f6396843c8de71cc421e46e58e5e10f21c0c71b0701) (ReplayFast.packedGroup 6 0x194a7c5c07107113e0e7c1867e9f13003c006809a9f0f188c6434f85862a0faa7c1c5431b2d3e0612b841293d3174c4f445bb8b7617fa797c637190d335e16c8f2e81ef19a466b866a81e7003c0048082800303dc00080f29eff17ac5dd421983f609dc10c4f7d8c5619a2716c4631c593dee00f80829ecf3d9c37b4f7985b23dde14282fe9eeb153433c4f7197562e9c70c8dcf01123dc2057c0af05413dce1ce840e9a1311946844f718ace076a7b7c5210b8a1a02276c63f09d93b9e2db863c9a13154c618c5e90cf117461778ee68b8f1194618867d0a82154c684449b8b8e174424d4f6d8bd619aa7b5c5eb0cf13da6002809a94270bb45094e3f8b6e37f431e4d4b85aa38fa0ebc1d71a952f9e25e8be69ecf2eac70c4f65804605727b1c62b0212106460b84329d3b0f5c74e4c4d9e6a11246264f6187d62b9a7afc5ef0bbe399a7aec023024d3d6e25b86049eb317bc3354e558b4e021a6cfc2db1ca9346e26d8644976f06245a842fb8062346a128c0ef08e609446cf812c84330bec5db82189eaf052456e4a79896e17fa2edc5ef0951176622383ae8933176c24c85d89433294450c80a514f13d5615c81aa9ccf16047334f539bbe0a821bbcc65009e010c1bb4f5185963c643404f4f950629740528a269e9b08ec01682389e9711d4171812c9e930b2c2fc84630d013d1e0908f429e8b007c5f64e1985c63862074c32101d22f9220bc461076a112420b4f439e5a008c11b4a178302285a7a0c33506f53cfe16982fa9e7b182475e4f3b98b23ce625d84b70479190625384a30c813cde1f98f35862a2f92799c4bd0ab93cc66f1868b08fa13a43204f2f8e021a1a348c47d0d2109366cf824c9e5b08dc78d815a9e57010c6324f29840217c42f08e4482230fcc2308315081d042e088810b0021092616e84751c1609240964027804e00a411e4f27859636fa600c4611801352e0378d4a9e4b119461885411b2d3c8e2db85110bf93c861fd844a9e3f0ae41804f1d98ae17f25eec2ed17b935a623a82e317562e9c6b44dc585de371278dc237098a08ea72cc2011cb13c6611c84c11d1939fe73f82b48d971b2c0564f1788ca15343404f1585b20c020d4c19303513c4e312826c9e2314143354e6d88c20eb2509c47f022a04d2507ce6d0569280e5078a03030e284a4fdc0ab13f53b8626c8ee09e1f184c786c3f1186711cc6194f0b820a36f26cbcd5f1b2e021a784c2c90bee155433d4f0789be14225f7c433008e2fba782c4f90cd13c0e1fc861d0bc23a3a780c11b08653bfe6528e689dfb08041344ee189b61a4252bcee114ad31662848c5909b61a2a766c47305c635f40778ecc97530b7c5d44efb85c2364a10fc21f05693be65808a17030a2b5277bc2010c4a09aa77acd99198e1a2a779c0471a053bc60238174975315b473c8ba91b9d3bbe2b386829ddb18946af4eeb83f208fa3a1c2f10e852f76315811504d905be6638bdd02de01442194ee9857619ba773c6370d2114e61658ed08a6f153c1d244978a72125c29b4ee58be63b8e073823c9dc3029450e4edf996a19aa76ec26d0202051276dc50506f53b663128c7d0cf93b5e2f682cb0cfa10fc22083a50536151c29d8ca30d12198c74784d909513b560258043024d37e61df8df89da70ac40e14ed18a9a30c2767cbf108653b365d4812c9ad3382c6b4812c9d97110422483b49d63039c1018eb09d93046c1d38144964f0e5c5934ec7887e36aa762c57d1d87066c15a4ec1859205542f882389cf311d473c4ebf8576356275ec5050ccd336607f8cd89d77010c0314eb9824208f275bc6091abd3ad62f884ff0cd53ace0aa85f104793ac607c8d949d5f1d640934ead85f62eb4096419180b613dc0c84eab83f21bc2754c2df025d3a9e10187429d23025c7484ea582a6038c11e4abd96222af41228b3c8edf021c2bb876e9d4717f411d4d5997563562750c6a91d3f0a241504e9d862a0ec274dc23d1d33344c20a4e97975a04ba658c49d19613a562728e9380a205ca748c09500213a3e10285c29d1b08e411d802d02b53a2e10285e118553a263388e5b9cb61dfa743c20300213a162f886629d07118418a8e51081d3a06038806b075d399631a8e648d4f1a9c37f4e7f87060e140d14e7d9a020ad2026c04d02e939ee10282b49cf302340974e77894212743204e75856a066c2544bf380a22fca739c37d06e601241a24e71808e05ba737c315075939b603781a29cd7357c6e580868437086c15a4e6989020bd43484e678b0612a2732c62f0951398e0cd8d369cc30b4c35a4e5f88e604ba72ec5811a6d1cf615d8c470e7a1dfc1518e5b8d520c0272cc2ed0569395e0cd851e9a2300a46884e5581de394e239812c9ca311241d64e4f81ce1052726c201020209b2725c315082939162548e358afa05ac13546298386065c0fa457d8c3e18a425445798af215f4254459985c21662662c4651c95024e2758cc4807700ec0494daf85c236ba4c4c2ef1311361e23a8d869a7712e469d4e0b88ea39126bec2dd1af90e961658e34817702ec0ea40c381860e9269ec01d1a7937762628e0a9b67115c6d94c9d89ba32723b2c4bb02b91cce26f87328c9b1d94324864d168933ee2618cfa9a2700c46894ce7858e37721a1c36f19cd015602a834298ef00c463b4e4b8736112a724c2e31756))) (q (ReplayFast.packedGroup 6 0x1fac0f489131356175c5d149138cba1ff61418b488fd70e946078fb11a121fac4d28951122626744d5830f02922b7a3f5c88d0ffa0a0c3f58b688ffb2ca456b87eb0292247418789188fd725cc18789668f970aa4155875900aa09a20f4c4ff1185078e0f484ff0cb212d40f1902b1185078e3e581e30cb2197428184ff096a07a43f5813f2056050c3fe83c712291f2e0f186590cba140c25d84ff096a07a43f5813f2056050c3fe83c71ec206145188eb91746084c3e541e38286078a4aec3eb170d078e27f86590cba140c25a81e90fd60f2c09f81e3122b0fac59e41e38cb2140c25d84b503d213fc09f87eb07963d8432c865d0a0612ec25a81e909fe04fc3f5805b079605e44ae8915206e084c1f68a3b03c62c8a4aeceb91461245632c84b5205607a442f47eba0562242184cae7144e061459941e9a06a410c0f484b916d20c3c32c865d097613fc18490331d72259c5a48aef02f205248178b1a83d3196432e8503097613fc25a84b906121fac821903303d2413475c85d712b907a606381e9122a14cc81f89b6a09b196428184ff0612050c452903507da1f945c15043897619748219032a07340e4510504b8892110c2075043861213fc82188b0a09311dc6c6504788b632dc20747eb896a2e6a3f2d0470fca0eec3f5504787920f0c4db504582922bd2821c4b90cb2048420a5041a006386a81fc0bd076140f616e8ffb88da3fea81dc461081d40e6570818516591f861e383cd0fc140de5738b8d971a084c59e5033969240cc5774309861240d625d865d16922bbc0c2817914622c6c0f1c0471a0612e425a84ff0a063d140f183b102860faa184c4bb0cba0c24294852b16922bbc0bc8b1b205e40ce0c28a30a05f011c68181dd104d0c2625a84bb0cba136c5758b41205e05e45188b15008e05d4681830913d140c65778185169140be5758185168140b622e8c8d092940ae163867aa053116c5d95027853a3c427b3cf670541195e27982810cad34e6100828d1a71369e15d852b1b4e3c7a812c54d181d408e1638ed0a0430bcc345501f82922b9a80ec2851fe5406e26e833c9ef310dc61f8f789bc30b646f05019856e0a1438050178a8234da80ac2e31b253dde15b8f76a02711ac244501185c238ea77bc28f1ded3ec61668fb09e8b02fc7a24e5d833e3972152c2bd0549108630984209c53114c714492185ba2482613c46d184e1222493c2d905aa0b4c493500f89720d841944f1d88ce3c72806c8731bfe232a805c2c10cdd1ac608486b09d33039c2f98e991dc940266238822a00f139c3224ee585363b92690c0dd1a4123ee236846f08d623ea802c4c306553ede0468fb69d5302347545003801600140405001994a10b20d0c1a10a3d3ffe224844308253ff61658680890b12143c44ffb984a122a7fcc46d1b6d3fde15782a904713fd623682d918853fce21b8ff1987e0a827f7c2d918513fb622988909fd70f0c1e4888881c30fdc0704fe987ee045a7f3cd43036e0ec27f2cfe516c20d345b84fe586a60d645ad4fe385763c52690c3fb1a413bf60848efc9fa712dc25d82388fcf3f4c3f34fe189720ca27efc2b910613f7616c8e5a84972acc5a3824b15f53f6e228844f112d3f661658e010d0138ee2368e3a9faf11941d64e15894238527eacad91c1d04ae23786ab02553f4e1dd87ec81c3080c07044c189823582690c2031a41384624e8e109fa30b5c1804fcf88a6114444e4fcd9a26104411a840e93330f0c4cc4fcb847a08ec164815a9ceb0b2473a4fc987f218b42184fc788a6113c45a4b27964e2cda45dc8bb1b3e21c274bcb6d16fa0d4c5134df1897e0c8a472c2af055208fa46fc8df11c92bf6071803295b30ae415d883295a30124565c02300c51b16362812c943711bc6f8812c941301dc4064a0585ae3a5a112c0231d75086e112821a9407282450d8a0502fa06245014a1b9412062c0c08a02940b28140c18aca9413282450d8179030a280a50dcafd02f6286a504cad915a205fc5044acf8262049a503cfc7140e05f40c48a10940f281c0c18ace9f8f2ba4516817b162517f626185fc9f8b049411e4fc38406037406b4fc1879226e27dfce8705693ef6252849d0bf9396e15d8e5b1dd13eee27b86568d6b38cc15d86b49f73122c362812e91bf0a2413e88de9f6f0b7c6f948e591ca0a0446d492b87920f0c4954fb5847616dc751cf1b1d453dae396843698db003400280ea8bb7177c2ed470185b21c046c94c0f88c63daa549ca93026927a612e81cc92f312d425e86628bff13142ff497192e227a44bc49718b9e25c2549c0d10569097e0eb8c6c81a3097c0684a6f94de02945494a5794ae29f2025c04b181e045a7b4c0071ed1026600380050131316625d8c589f6713142544fb18aaa17a433d4faf86f20faa7d6c2e9058e316425b84b50cf5034606886429f5707ec128c2db04a13ea625e86049f4f1c046be4fa58be634e236dc6db02cd3e8e09286689cf30b8473c4fa188fe321a4b8c5cd12e13e7e6b98dc70cf53e761638e2c9f370adc1804e2f8c3a38ba7ccc61d07f210b27cbc61d0c4e36ea717c6271c110a9e0c982bd054d322e2528c8a841f1b9c153820f03551bbe1668e2e849f07ec1698f3f0dde093a7cac2cd0bba19f27c9c2cd05693e460388f8588c20ed47c283b29f1f01ec0e14f8d8c26) (q (ReplayFast.packedGroup 6 0xf342b5c2e10ad52d56236891296770a2c6994b2388a6402a506c18b030e283253bc179030e29da572c5050cd12b865f0875c95af0ba43454ac5945605ec5884a258d4219c2510ca21158a2892565c2d71e3d2b161a58a3495570b8c6134a9b9bde2daa53ec2bb189d29162298a448fcb0fa45c347e18fca0f043f04973852a25ca522c2bb0a6928ee61f82fe937f0b5418049b785ea379a4d5cbab1b3d26961768e4c934717cc727499f859a153c33d499d859a36224cdc3b50b5e0eba4c5cbad0541261614282a08b17162c707497d82b608f24abc2c312ad25d62328f2692e708041778f1292c717344b0425183f609ec309825092c30aec6d4495f883e2b124adc4630821255e100828b047525461708c2692970b6471d49418b52021a48ec08d05be02c248dc737176236ca48cc283054124561778ef692270f0c245491188be243e23c8494920f11dc21649038c0a19aa480c477085d031e06383ea91ff117c42cc4770929209620f8a448aeb3dac3be44d589aa15d23fdc47d08951e1e1468efc89a30b7c268431387fe0c4a3bac3710eaf16c42874755893a128c2af47538bf234e23a6c2c10a56114c338473f8822366c209472386de12e465f470f89ce3212386c62708591c162c98caa8dc3138c25446d78236035a114c02d04511b464de856d13751b3e26c8d5a8d3f257c4be894904f6267a204c03108111a566a183d51a991a0e0238aca8b97130c81445c9878214a47144575807e107c19945738cb231ca2b5c56d185113461e6808d09a114d616b846f1885148e160852b1c51134623784531f710136287804d09b6142a24cc2cb08be36fa197c27f1e7d0366066801b01b102fe05f8b7a802b0054197802f004a197426d8d3b068e3abc1e8ca3116f60d445c341e39df205fc0f1432f802a001426d8347065e0d04065c0cb16f50cbe00e84db068e345a0b2c21104262aaa00ac01d09b60d1c285801502ca16c45188b6906ae2e1a0b2c4db0fd600540b28a3116f62ffc0f4c17f1635078e0bc8a0c82cb02fc518835103c502fe518834d16d1005600e84db002a02fc68c80cb96d20d245c340bf96f6136c1a38cce802b007426d83470a161964194832708c2005405f80cb03da059439f81211765059600e84db0a16032c3f58d6303d205e4585804702c9063e1c183b281970074193832909b6142c3f58d0b17da2c2c0658d6302f207a2065c7eb08c2136c2a8817903d21d9469d80ca817f0d1c00a87eb017e063a0f4cd0d15c9063e6858bed161605e40108ae4802b0d1c00a87eb00422bbc7a28179163500561a3801d064e0e2c194846100b2136c285858f0fd6196430484ef174629a40f48d19170e32fc2d68b9f07662e6c2688513070612b419785350e9a1d4c3aa87570e461a7c2ba857307a20b8423686850f0e1b8400a8aef031e358c0b1857d03da1f4a00ac01504260542197c1a5034e358c57741e981463aec54780a703c734ec5c3416583ce340a065c3b308923682064c61d095100860db8d12803b12ec32e90330cb212d425c802116d21fac0f484bb0956136c5778ba3173605e400e82130a52148c2958b1b02a230f477886cf0da62e7c315870d0e7e0c4c5bd85c909a21a52062c6d702cd00860f180cb134e12ec32e9033018a0084065804d03d212e425d865d0cb203240908f39082a25d414184150ff60f2c5738b3b042e2a6a064c121065d008632e85030976059481980c916922bbc0bc832f00422fb458d432f897219645b48ba307fe2aa20b2c6590cba059432384b9097612ac19743e3803a0542197caef16d22e8c5a4801d04261264368815082cb12ec57781e309fe19745a481851462069471040cb809a07a40f184b9096a13fc25d85030cba19641d28c0f1f62342433c845f02ca032c1f1832f10b10f8e1e38b9b170e2bbc81881a71a620fb406489f6865f0a0c7ab40cb865e246c48383c7206e032c0fb432f865e1ff4481432f861e2da20b2c16511fe2444487830f12262d920b2c87d02ca14b44a589a302920f1c1f18ae682cb2d8c1879045129501360f1850310ee197428184b503d201343fe816512c23ec4684890112ae14b45cd4165874a2242026c1e903c612e425a84bb0a0612ac32e882513362464026877504fa2502026c6590cba140c25d84b50972078c0f4899b057612ac3048283009a2cb45ac8b5515ba0b642e585290a4636c469e86f70e0a2e9c34a856b0d05013648c81e909b6196432e8503097612d425c81e3133612ac1418b2d16b22d5456e85cb0a52148c69e87050e1e1a540268b0102ca247420d8914809b01345e88cc714fa2cc40e8832f16ad24760bd84d7143a1cfc598491983d2197428184b503c620944cd86090c5618943fe89630f96256a412c82510ed1dd65968b5515ba14a4295801d0ee92096412827d169120965cd852b104a21941008ec0922b24543158625137d24564c2862313151f2e16c84711bbe3f8a0f4c4ff0a06223432c865d097612e40f487cb1d7240e23e5c7eb03d2196432e8503097613fc0f184db122a18ac10082390f963fdc5bd903306922e1c0648bb4922b2bbc81981791de22c6a3f5c65d169107a627f81e910b5121623684851b6d07a632c865d097612e43f581e892272cb41098ae08fd71054090903283d3196432e8503097613fc25a84b903c6) (ReplayFast.packedGroup 6 0x15047328c1918ce399a874c3f91d1d0ac62bb82b0a1cf0fcc2408430a1cb040c7c3410d88fe043409a4d71833606646b84f3d9e7a3fe2871cf6120f2389417984e30b0d438625e86029ee70e9c7e0804f00e23a4404d46338af618ca61bc3f30bd63dcc61b50df8af6388286ec2f518a54176229905d0eb9436e2e28bbaa1b30dbc5b850d7870612a286ad003067d434e23b8c86a06b171481a50d197d200441908410a19f17e45dd50cd8bba15e2865c02b0b11432619e833f093a00141935047864e360a3a5c45b092a11142f58c0f208e1d2c20950c789ce0902692c325064600146924c9385e6324a702c31d1c092f761008bdc931308041468988a18b09fc35a50c38b8a19c42908e82a0a7117482950c18c6e10ca85fc6a91d5d42f61228b06a17701840935081870a2fa2394c5cd08ae1ca47194c338c260b6c0778c32a0970bbc6494fc188fe363276cc2c318c139b616585ed1db124d649a808d11dd33462738cd08eef284c3bb4bcb9d2204d258fc2d903260ae45e549f196a228d40bf8b1e93ab3f044ea49e7a10220121fac4610bd6412c2078e6d07ea25de2a084a892e325c44bb89e70bae27c25e3c5ab178d42e616a8c42a16f11445aa50b585723fd27dcc2e9058e11947dc50b385f617cc6a150b1833a01ca857c02d0ec942b60cb81da977f0abc5df40b7816e3aea82bc6ff0e5a1bdc5d382d908da114c82b9068a157047421950958a524252854c4db1a3200743ba50a7897a145c25450a5855619dc2e150a39cde112479a50a188a2427e15b8ff4a13b0b5c7444b6b8596180a54dcb6b15362e241ac8a2a83c7078c5808add02f6287284dc179163d42665a88b0102fa2b7284bcb1b15de05ec518509588b23a22849c4771c81420e22d9082a1230f342914be188a62f846d9508f9a2600b420a500197a24002846c2c70b8d347623286808d27054c7434261808e008c2628d1c84b7098412d82b48073033401c86929bb3081c6ec4229898e08a2021c043016e0eda845c61f041209b2844c4630bd6303c2a3853b0cfa198415584f918ce12a27acc01d1eb1421e33280150cd5421625b84b50cf1420e1ef8494a10320646d98810a0ff0bec1d8507d850a28ea08fc433023e0de2797c47d1e5d41ee30382950c4a15dc2bd85db0cc9093e15b824e84330adc10c4f29851e3ca2737c4611cdd14562d185149e1f0b6c7874d3188da34c2189c01b06253cbe0848f2e90b3116c42c4bb388c62eca5dac2e51769360e22d8d828ea70b2c3a943e389660f8a2b9c4b70ae53d9625d8f649cc71514731420f857a083a722c2eb1c89093e13b824e84330b4c10c4f3185e63cc2794c2eb1e513f9e0dc8fe69bf301dc6fc4fa585363e927bec2951ef93e0e1668f82984311f461090171ec141e623e8f610d1941de10485c29f733ee461a507585d2379a51dca3b091141ce10380fb18e116662368598a0e30adc6d8506f824610421fec3fd1ae141b627882fea0d70234502506988a63a227b1c2951ec5106614a84189bab375424a50678b5e070a832c58d0b65418e23c8e40a0c311e46e84e6185763984337505f88a6162e15d82850b161d7282ecbcf2025416e2298ee89e1f03bc7874f7588ca3dd282cc45309111db62298e5a85ff0bfc3b686548a570b0429583c71c5139be1eb8e6ea0af1a1c2c9848aa0ab09dc150505387aa12526d5c45f1c820f6c2a68daa95db2bb45714419821210625d9c5eb17653e1e23e8f86940b28141505051855209a27d5c2771f550ac629d82b10d1e10fc223867f055a147a158c2a9056219fc827c4430a3d30667328c188c6718cc7124d238bf2348a826c7e3208b0f241e387f0a08701dc41a503f87d20fac1b583b4a07303bc3ca503787862252041c00b000a020a772c9a317f23b926dec2011b7940d60739028a0630804146823a8dcb115c3724d5985ae35647545017833e405a817c3c9086d3fde25b8bd89f7330ec3464f7988d639e27b0c6330c5a12a27abc46f1d513a2615d8e888d4311b422786a11b651a9e35380b2930f0c544c34e2588fa1a22709c45f08ee125460785eb2052360c6c6802f1c25324e23c845f0d1a30ec347459f89b616fc25445158e46136425a8d190a29157602f8e248a2b145426c858519260bcc2cf84b50aba3d5c2ec85dd1ccd176633e843f19461a322aec55b0aba06fc651868d087e17627abc1bd058e07da79fc4a3051e0804252849d1c893c4e1668f951f6219fc77ec543095130ee2708c3a8ec713643b14ef9809e0cfa370c5150dc13bde62b84030c093ae628286609837189460d4eaf85763f4273cc44f0911393e23b8cda8d8b11dc1f9870c890f11bc36284869c9b0d042518388881716b42054e2188fa188c3444cd180923342512c45308da2892707c025064937be5e18e0a9bbf137c7784bcb97960bf2496c2a70df11b46368892c818303040424dbf893a18ea5d6cc09175a39e26d8c3cd18851a4617486909b530acc15682369b13143c26d8a65803a142a01dc06700750e5e532839714ba0e4452c4397872a0e5c5ae4a6596fe29941c98b629ab70adc29a4d3d856e3de2694c28d1a5134ee1768101051a34ca698c60f1b6d345e16c846d14fb114c53e4d0d879a10da685c2bb0c0132fe23c868897ff0bbc3474b3b85ca2cea5dac28b18152d662368dae96af)))) (q (q (ReplayFast.packedGroup 6 0x26dc45687c911421bbc7e3910d11551f262a8847f07e63a0c18a8461223637dc2ed474f8906051442a847f0f9211342298451089e22ac44a874f11411f264db909f11591d3e1668c36800300043ce468188a622121f7c3f308fa188c7c383ef1c49180e227887c8003120c00081448a9f0234494449788620fbe2168107199900063938000867702dc7d0400180020fcc4a3847f08020cec081899918fe3f0486e8a1318a618242738d7505e23b9c1f787f88677251c000840107e611fc4db8e07133231fc629860905e20cec3fc440188c626721f7c4612076112c1d4839b1e9d0cee230911b016f189c88c40018e4e02dc19d89470002078424b86ef07de221a05bc94703c2120c00080b70dde0f9205bc9470676000424b8103059a153c3a78a1313323da4220844907f21a043018dfd0b1212dc1208fd71fb602dc2008e970f911d3e3a7843708021cd43a08ba70d5225123a7cbbb08ca38fc6fa8fd721960eca24bd0dd13762662000c33b0aca00044a78ba280030cec08185651f8e251c2c78129034a106c2418b8707ca0e2c2a881e1128210dc5cd8ba315921cdc3a084ad17621aa449e824300021afc3a784971956247c6048fef127d224e7b586fe86770cec393c3c911150cee2418b8707ca1bbc7e3894709062e1c1f289b7020607844498877110e3ddc236848b0e6a2e9c7be892118521a142b386091cc631fc219866107f22fc4393804906763ecc503489383c226dc4498f771efa3ba27bbc4ff09f200542d28c7f1cc643ea774c16f086e2e5c58d87410d5206041504d91868231b409349bb859a11041fc867d214619fa4ccc10308fe31fc863842e91273f1c44949479076120c4ae483ba08a0f344dd472786821b54252849d0c4e181433043ef933210dc39b872707de213a200c947223e10da1f7cfdb10fa220c41d887710f2174c808830f080218241f78c7e928f1d04354886110963644464489391261f2684f88508f8f1f1c3e4493d924e24f448f885f1eee231a48fc2bb181236046d9891e927b22d47748c09128e24f2612c54f181d27561e1852e8ff33f3c3fc8999110e11b44ea47f99f9e30942368db70f121e2c39686a90ff2122a612c84b10c221d4127c163049d2756245892118491fe624183c313aa302449547c98f921fe26c8c2d51eed0fb624183ec950b03f40838f6f18c63e3a52fcd9100f60042514c7f107821fa24d7c2b7217126b616b8f7692ab1ecc35a87b48fc3047433447c1850609f43e043ed87da1f845c3495394be28a40528a8491ef146c7c548d791ae23da4a3c75d057617341978946929f152c4a989b30bae26b22a5c9af12aa17344a7453f85ea14fc2a59078a26315dc28f47bb8fe215b43dd44198d622fc420c4bdd851e2f72693c4411a4d1f263ff85d70f9144be28f84a88aaf155c2a284a8a22b32141bc4d91a22a0042355cd910d5544b631c912b8c6212a2894c765224f0bec1bc45b58b6a27c2892c5ed177539d610086391ce927161e683c313891b4604f86d1171508b6330822d0cd1448e0398df5070e0322490c2e1124126f61e489bca24313f428184a8a23f0f0c4e54bcb85e22f2a88ec3f90861103e17d8d2b081d1ade21b86b701653f9630e8efc94433f94510469f94ae1a7c1e48f4ea237044c731511987e6176c0649117863e40ea88acc630ed5444e2b689c493330f244cc45c387f2170a888c6091295443e1448ff0a17f42fc3bf4945928a25b482a8994928b0b647bb8d7912893dbe0838f6ea21b175c7ee50a38aaa180a840c2071f253fd61c484a7094618f27cac2bb1fe936661e189a091d7113c22888ea998f366466386909677042459d4da187e611846d048d78bae173446b4f6f81fa004274ecca30af62b5a716c2cd1c5939be0fe8b1e8e3f3ec465146eb9d3a39bc851900321011a761668ed08ca3398c254414f994640820a6c14d029e1a721ccc0cd073118862798d8f1ede194221dcfb11e263e54733862120410e6607a80038d82000a151c61b1ccd06b615c83cd08a201dc29682a31c8e10ec1cc871f0d521bac0d642a385721cdc3a086e70d5206b60d682a31e3d06b603b852d03593bf62aa8efc988f13a432249139eae2eac39a846f08a2244a3adc4c30eb52f3e0228116809b1994843804d0cd51c761908414854b01d4152469b8d361c7250bc45309162f3c623474588de204a355c2fb076906560ca871a8b6b062c50b452f88de1aac7ab452588ea0b5c84a845905763a2472d83010a5e149437b8ba71b6e373c1aec4cf0b6a1d12186c30d06b9442e3a8871aa2130f7c4874e7386e6139c739510788a242d2549cec315263e241055105857e1722861d0c30cdd440e16082e308a6122c61487350e6e2e9c5d88e0b201619c42da84cf095a149c3a247798b8a2c8a32bc7790cad2f0e6c08bc31af13ace14d8eb2a2030b641828daea0af415c60450ff9b022f3c73c423982aa08e287ec27f147509261718bab174e0924378415782ae35cc84750f189ce43c287dc3f9095143e623e82a920f2044c34750f789860c8a87ac4f91c053af62e28ebca1e7118c6248678a1e30d14611804f074d30c63128dc5088a43bc63e86070af615dc7018c31095143be1048e16a1db3c0c1d285ed0536380c3138664a1d742242a3853b0193189c0644c6788c619f433c82ab0aa6) (q (ReplayFast.packedGroup 6 0xb1656c8b551211076623e85d10c6e076211cc64d17250006000879c83872a8c0c08a9882df449c50340fd88a226ea05bc56d12a1000600081dd11e200040f5891f016e05bc67c809d00be01740d98a5f1a4203f4185812107f601646ec84371ce21cec35980b300ea2e1c1b38775085e2c0421f84470d5505be478800103d6247c05b8139013a0c2c0d9892f060e07ac1628a2b013e398c0e18c1702de0424646812708660444681825d18da08e489641c38b6a078c60a81b9035e06dc25d8509056a129461b84db0212041c07e8caf0386082a515cc4b198e16d462c81e2925f3d3c5158a85167923c600081eb1076120c1f580b70a1e2e2409c80b9150e24d427984f511e224ba31ec63d0865247e00081eb123d24de47889369a5b283451a469385d241e20e1c0730d26070a0ecc1d904dd33462e988f8991b10cc2748cf52229318e60b816f021243024adc3f312b530de19a84db08652eee21f8c8c950b06dc631493b87f20e72288c4a10a2124e631c826e8c7b0fe431e4923833201ca47ac045009236322edc3f90bb51c361e189648da32fc46ba826e8ceb110421f8d271aea10ba087c10f1bb1176e3189076816f00040ee80b686d3023449c410d91ea023449d400f801e00247c4810c825704ac33541b3879a229a05bc00120ea0b140f580b7013e0c2c69681b309fa3c4c1b4867b1fca19921b4c4430bba19d472b9120836707ac83a809f1a5a1bbc7d88a650a16199425184dd0bda10cc1b48dd7060e3d8c07e8d5503650da6220843f0e1904ae1b98b3506f502de095800103d641d404f848306d2398c5dd80b707d613f46a740b7800241d40f5809f06d2398c5dd812b016e0c2c33285df0bb6448426e883b1e021b421b4cfcf124504ae7e3800103d641d404f8cf9058a120c4918e63177613bc1b483b907d60d948908f990c3a10fc22384690866122c076873b02561a942ce8521207e06dc03f8a8486d300040f59075013e398c5dd830b1ec605bc61b91210c3a3c0c1b481e3037206dc83f4c3790763f9c69e4bbb86163d8c334866b02de0324588c4c51601248e000907503d633e404e809f09060fa44e28cd117162a1c2458935186e0c2c39d8bbb1ec62cf4352816f1aa22c44277817f0b3a28ac294811b157a248a532c62714c92cd601290049603426469a8ad5830227c60c38ad48b6b27c42da8a1d03062c02587cae715f32be40c38179161d2be659a817d15f1354659e8b1103022e226a7c1111cc6176a69ec15515cd2c862c88b209a6b426c5794d2d9f6219a43b0862701923bf4789819b209d348e69f842c8da30f443684cf9827200021b4c3691e0104ae49a812b11dd3346236846f103532ae24e8cf898ff1284252850a98d734d42194c63830a2b9a61bc9390a5e23ca08fc335023e19a2481c761120530a6064866897bb315c7ad4bbb811a15b447a4931879a0f0c49848f1811a23c25aac2bf11090fbe2ed83ee958b173444149bb878215aa000c00110f5261623f81031795238e2318d228a9f153c471494786e600941bd494588fa374249fc4411ca124f63cd830f0f3124a60738f368fa3060c58d47cf8f9e0eec3e847bb89ce136c1bd453f872e1e6a000c0010f39055659e8179162104563dd87f68003000424181150a7e0552490cf611c4923862fd91168b1b0fcc2168053190d14fe23083f3125205120aac483028a24840f081151242238400083f301ce040c63f8fc1182e055429f858d04020a3471b458d89ce0b2431e8ee7094e081411f84150b1a054c696835f037216ca29fcc7f09ce120c1f28feb13320d046ba80831e9d05561f98c7f02063f042738d210592437429f862d1ed2013c6358c631ee6055489884a8924304544908483028a000423083f3125311fc88d83f301ce040c63f8be519861c3c7e04921890604540fa81450002120c4e282f107d23a9c23f83f3020631fc6298fc11796025c4cc84e702a6017c6a88ac515cd238624188e102890fbe31186610a0a0fba470c11500020fcc07389a30536040c63f8fc119a2049a3fcc2d905a623822ccc2d305aa2492200c3cd0b3104562418145022a1fe420087410d521cdc5d88001114222a471988ab05422eec2fb85e504ea09fc434810304020bb473a826c822b120c0a28fdb0ff2100439b8bb10e6a2e9c00088a1115238cc455891f124222b47fc8dff0c120454434492188fe0bd434680871e1215dc7b0491f912a0f0c24187e4822b080417681151a9d1fe62418145000210045ee87410d5238f4434440188021f2622788a08d3b11947ec44018d3a10040008437079a228416488a9114e0784768884111560b542e68e5a8d3b40dc21b4401800210047e391251fb510062418145080200043e48895224a1a741e689b7115622b445381e11082302414d8fdd0dee17145d38f3c8d3b122c236869c8f932d5434ec9b711591006393843680031e7443d800108020f341e188a910aa229c44a89850df22ec46ed869d11551006241840102891d3e7338c208c4311444334401800222a442a874f11561f24450846307e60b341428401114e0a8437e86fb18fe1a9435186090c411f2621b8d3d0e7222b43518eb71b151d3e22985750eb90006000874f07720f0c3e48855101e225415b86ef1156114c85f90c31b6622823e4c3c3079a0ee442a88a7112a) (ReplayFast.packedGroup 6 0x2152176c45310bd042e3ce87ff1a9e0bb4085881d115206cc41b481d9a6622a441b903721b6207241bc2891fe52076456828918b11ffe17682d50216241445489311fb6207441b8633114611ac3ff49318ea640dc7f9892b84fe21a2493c4511135241617682cb1da220de414892f0dfe1cb468688a6903b1f2416a87b90fff313c3f6c2b910511ee623688ac8803113c459435d8ffe1ee44a887ec85db0b541768d4f08d629f2176c2f903dd042e3ce835d1a9e0bb420088370a6e44940858b57126228ac4938839103a212a200c90510aa2d5c200490590aa0b546a78537224a042c5ab88c511322714437845110390d76176835d12561e443c9878f125e1bdc5d38b59120a1eaa495c35d05da24ac42049058bda0b2c14d89049257215414d82cb0bda1004482c0871e4a3b7c1d24401880222b21aec35d0f39207630c8ffa86bb0bb41ae8837053617b4422881d1dae25d4788884b145624ac85a435d85da0d7442a44ad8e5a3de21aec2cb05aa0d7476b89b71e4e20bc4518f25089a0ae423589c518850d761ae88a3095a163e2268f26895b11ac16a84ad105e0ae462744ad88d617b414d82d51b9625d47888feb0916310c39a82b9174e20d46be882086bb43b445342ed86ba0bb42568d4f0f2620dc1e682d5188a217a256c35d05da20dc16a885f08a6369c48242ed8b1e0bb4455879d0576114c6a7846b079a36c485c84ac8b1f163c17c81f286bb30ec1ae883685db0b2414d82ed040226947608ec486bb211414d8c6706b912b6169883886bb212442582d908da114c72d90691fc612b437b8ba70d0e3fe4289835c8be70a6c2f98fa51a7219ac33282051a3530ee61d8d4f08d60b5453eca7d115530ee3ce88551876229c14d8c679d6a1dba61dc2f903e622b463388a308da2b644df86f7174e35f47fc86090536269461d845310e530ee14d82d518860f2461d4c67853611fc0818ad9137e1bdc5d38ff90c12321c56c846d05aa3f1c62183c9137e1bdc5d38ff90c1230ee455888b1d7a396a5abc2f50bb110065ab8401089a14845e946359d5635a2317c6350c5e382450a424d88c243420b1c1fb02c6367c077824c981b0a540934a158762303418f90d6941728545058af103062b4a615c2ab19d130860048005022d30660e88efe94670b3c15a4a15946605f40c48a1494672c740bd8a32976b00bc193474f996632c430247498e922b9a34ec1231f0241ba345c63f1dce139c7e045f78a9a0ac476890f3055215ec34584db0b6517d61559050840f081c06f8d948bc70ac46af808709c243ca145c28b04023f4c2848f0709b62ed224bc3f3181611f4610874f0c5a178c24b458387b23a0a2a0c58318ce15042a985e31cce30622e3c465051a08047a882cb05e617dc2e345839cba319c87985f50b06306224bc111092d179634e85410aa61d3c7b085e521d11a762328ffd1cba1a742fb85831841302e2fa91168b8f17942e38e671816405c0b58e008b8f119461d90171cc9053e1798d09029e171c1558c2b1cce405c2544c2b8bba30aa0a7c4a30b06053a6bfc5410aa63992374c193125e1ba47aa430f861e2ca262cc60f1afe3bea3dbc01117d23662319c63318b10bfe15882ff18fa18d43db4ead85b23e9a372c6e50d8d378e2198d270dc219fa38fc0dd01c600422c0c3a50bda0a6c2a1871f0cc910ee179843b087e378c34685810e3d25e66e286250c0e0a54222843f0b06160469e84a90bd225e433c46f387e21bcc6c04e9d82a60042372c3f10dc91c06144870085fb0a2417e4e9588b6104a524c14914913a4e14486b49a97380c33f492d85aa09dc0fd892d1a952a160cb82eb2101267e1be84dd06e9194e3118cbe85ff0ac4542849d133d083e15b82ff0ca6165c10747b78c5e399470187b6933f15ec60c4689856226744cf8fb10e3e10fc34449158c0e245474a89729b970b2c2f683a5051e080478c46898bba1a242bd84a889cb372c2c384e51769176616485ed074a3ec42a185d89a67267c1588d5f010e13847004c61833a3182085c20105da3e4c0cc82c91d86042a646c2b3055a08ea085c28f0bda3b047a6857d021634ca136cc0f2112151c29d857c84d719a4136826b09f23a4a4f1c46b13c50cbe646832e97870b045e14e7585a6310a738c4bf098640aa70bc3f91c2d285e1e18a1698c30bac6304c05980a1e52728c3c1086d363e15c88008a5b0f042968d8e9c7f3c840084e378782229a703c3bb07861f8a6fbcdf71f9d15d61e685750e99381616090fe9bef3e747ed4dd980ee20026e8d0430f5536662318e0494cb36643ec410d821a1fda06dc01b01b528a6532850e907720ec826422f938a28a210fc22f043d362e2518e9c8e3b039438e4d5586c643626a8c2e51db12f1e25a8bc696ab0adc5aa47f985ae1fe26a7c001114534f630f90ee9a0719647fb44b185d63cfa189c4b1062533e62618ef6998f0b5c75648d185aa0b6416b88d0991b0c0c6bc4c5985620b2c5428e01088219ec2a38e031ec23a3a60ad11f0fed0fbe1f78e20950b0b2c700867c87df437c2bb83ee9457114441f495185aa25424ddc52920d125462999068925f0b5478f491f8ad622b2484c83920aa20da478d00911091ede16585f70cf51dd68758c0e8d57114c7ca463788a23fea2e8c7e90a661eda2b6cf030be212a20d0c3870341))) (q (ReplayFast.packedGroup 6 0x1ce43a08ba70d461aa4258424187720bc423f810318a634844c280e30c7a08741138d27086610c46fa824107f20c6473e84bd07591c6e09c871b024a08741158227170e07dc0e685b1140d1c6e09c81f70e362e1c5a485b1172e062c0c0818714622c6c3418aee8e370f5c5c340e99d6203a44c2463d8476090431e423b80be049a0aac2cb02aa0804080828d1e163964638819d02d61c7c11d441d84fa1f3a0aac1551d3204e42f6853911460a6c38d8fdb083a309c1178c1514ca0b647888e3b0c321f3a613c4830bda0a6c61381f6883b1c6c81b871b02aa17b414d8483083a309e788890d87ca2e1a38dc13902aa17b41658f1703ed14e614d847f020634845e580e31eba08f20aac53902aa161e81b879c8787228c2358fdb09121c6c1e1858682ab14e40aa8139114610dc62a87798e821aa439a8ba71fb61de46be88631d3e42d4486477991923a7c443471b8e6a2e9c3cb87ab1afa34c43eb44b18962232474f886305023e32258cd7d10c634c44384155883a04e447185391fb6055413a81250962305453282d908da28ec15c877889631c6c1068d21130a004c1788c53012e025438f8103083604a45508abb0962289a0aac41d0a721c6c1788c53012e025438f8d21130a040c093855d004605545c5ce071fd61e6a0aacae7039e055238dcd2105e2314c04b80950e3e040c165848307ca1574093871b0fcb16bc33d471b85960bc410e81cb056914e629c841c8d73120c289c22f0fc9133e0908b8b0e3d12c6066803701e21ae435f441d827207da1c0c57904020a3c2588e451c12340469b406989121cd45d582e3184e38ec70c8f4b0a26133c30a841d0e36341c034838098cf17344384c41879a1fd25f7cecd110d2f0e45b8ecd10d52e2e0b68056917b22f46cf88728e8b11ac3a24b6f97a22fba59dc1d11e612b5e25885f10bc23ca46808e090af234da4f1c46d13c503860708e90956b17c4733808695570d445b84a01945e280420f8a2294c311046d2497d85660ab44be417f963605fc518497d9fa63a324aec11912f924a655d841f16d923862da8d1f03c51fa62418347208a2572346cb67083e2ad211dc2f11922380411d4657a01a231a01dcf4f007518f631e842e8c67014c32b403b96de2a1c530803b171503a61f980e88aef23141e687f689cb128424e864485330ba4745829915ae15dc2bd85a71d0a12a2232c4651bae13946bf8ad687830f04451451d8d1a206a1e0c3c10a3a04fc3194779904237fc41846338216210462086328d1b200440c881710222f0c4034633827e00041c580850f1a3764534451d878204fc28e4587913e226c6ff88668a3b161c4208c670782147444a80010c663a64237879d1d521b343c488ad1c1628ac3048b3a8c67408c0008fc70c6611bc3ce8ea90a5e0f24363888b176220a44558779204d18ce81180010fd1147614b82e920ea11f461a86330aee15ec2d485a30d1a225423e80010a3a1fa67e3846f1f6e1a463d488e10f3d161e1e0813f18ce21042c386911f9e238c7ed46918fd2271429745879082319c24185870d2224a441d895c8b0f0f04633810b1082161c47187c91555161e2c3884091c31e3c70287a68b0f11f47dc869107e6118407384130b0e2f941c184028d233f1c3ce81b30a5d04be16f846f025e37cc366844f0f1222dc6e988b08b0f0fcc23e88e11ec2161c3484aab85be3edc6f9810d022a2aaa3afc75f0e99368669b84a89b332e5c5a481811635365640a85750f19363e68d88149af713e47044d33816e2052620c45113aa1e724ddce9f115124ae04687f4878321041e08c6710f624ac4dd81ed1a9d26ee4dd8a4588a622aa4ddcad90c0124ae62a87c91f6e1e740f6891f88de12243a086a9125e20a2475c2b90c0123a622988188edb363c627456b889e20421e0c8a3114e24ac420810b10f61db41e0856b0ffe2914455456b853617b44718e311fb61ffc48f43c187820b544dd43c187820a6c2f688e31c6223ac2b543c1878223a22b5c56b10351db640782d512ea1db4455905711591db64558da1148a1db48348ebf07721714290848f01da310268dc8010e9a206247cc453089e23e2685c3cd0a5d24ae4518c67125621ec674c5c1115524ae633887b1256229a659c44f116124ae420846f115224ac47188a09257113c73c80b70e8222b4354898912560a824ddc80d13762062633c10b101d3166403880d04fe0f047f94c4384023e92243c2db01de121a34dc0e3024d149e229846f142e0b8c1f88a251c7637cc68385310a4e185430b808b0d35310614d86230866199c6fa8d2707660eb4013900e8cab0b5c620456d8536437c7188e210aee15b2309c4f30c260a0432a4c3f88a6180261dc44f10852f4e61f8aca96af0a34084863904de13ac21945378a6e372a549c2b9089e18022e0c4531a15082e2e0820a942b39ac0cd8a9292d70f344b549598f8a0f244ac4657a1e233c473445239052148c455462d914e228441488ab10d222a42e686570e991476600862d1ec20e1450a85fb004e0202272c4e50a3a3542085c10b14fb04e443d40e182620382515c8a91af621a24d2cb59114d25463d287a90e9a1e3a498c2e116b2364c460410b826e042a482c27f1285161e2c384e30859207616485f28fff38dc44a455988ca15645e9476b83321daa085c8410216) (q (ReplayFast.packedGroup 6 0xc320c2c18508de05b40138fc709121cd45d5818b110a0a5c10d82e7043a08044c48d69119508767e38657128a18b210dc8bd052e0b0c10d418b830a11bc7e384890e6e2ec40b680270316087412181e50c59087614b82c308de3f1c24487371762087480585c5043e04d44ab421f98ce21aa10ec82104370804101c1351e85062e411900b158a21f20c2c0331032009c0b68185114600cc40482c3052e062c0e5c2011e8d062e40085750a3a251440a4185806623e423584890e6e2ec4019880903ca363a0b6c2f902d905fe6ec8a091199055623782d711c61f24099c48914761d0415c86a91c7a2082078c46b1b3e03bc3648cc70e5610847ef405188d6032c028860309121cd45d58d9f10c5014602882a10dfe12b443540cb8ad612243a086a905422022013c027052e05b205fc2db01de30cc21c8a1a80a3262c6cf403b97a205d426f837a804f00cc2418bfb004e00ec071814505ce23840e4821f01960614399867a8077049c0c5848300662fec0a281cb0076041c0bf402782da0b9c01380e311c2072410f9032804f120c0c5815500662fec093803b004e0fcc74d85fb00a2078c2da8fcd0a1233d421f84dd19b501461f990011e0e10fc7e681848077308479688e10406014408b4027890600cc5fd821d024e05b417381330316055410d8223020e009c0f185b5097633dc28480f103b5009e0e2848317a207440ba80bf093a137c7de837912ba009c1f5883b0075088e61088e100a205fa10ecd130eb608f20c2c1851a5a28720c2c185176e2b720c2c185141a2bca10dc1cf013223820e5c28b040214e209ac2011e16318438f4133826a038c0aa848300662fec179813311c104d60c58155090600cc5fd82f30269062e0f2816d890600cc0a24155890600cc1008bfb02aa304c145853882ab07940a2413582663cec2da4133839239ec59d41319fa61432078cfbd191900ce09b803281bb178455a4033827207dc2bf8032806f2e2c21b403380660a3401b812101ba03c411e8d630cd503c60198201006e0374146810118e205ac69d82610cb203865a48aef030e2e5a06ec201051a04840808c7102d634ec06e823d004635841208cac81bb0804146810118e205ac69d85b719a61dda01bc0331a76080414681011e1604e417880372116049c06e80e30e3e2f2c748819d088e01cc06580850cd600741c081f6806f00cc100828d020231c40b58d3b006e049c31d80e3094204d2065c23319a900de081869b048100ce019829b006e038406586bf019600dc019813905360bc4241866b0cca07dc282897d0fd60f94078821f061229947f5841c81e30bc45678127194a169c0ed40cb806e00cc0708e990536120c2f885e101e22cd46b0813107ca1e0c065816d170d04c6098850506e208bc5c341318cd2311c58040f18272055401b80331d3203842f885e10906119c14d82f103ee03c406e80e3023208cc1118e91192212a415a84f9033a19a427384ce81e317c42f085791d320a6c1788acf024e03fc09980d301e236a40ed8c471e0a05d2078c2f1046208840ad8c911a81038614d848302060904071823b07ca2e2c5c3403382aa00dc098811d024a048c01980e101e23ac420a818b1796111421f84128317120c002831d07ca0cfc5c383d102db3fac3f140e185e2314c25882f10396086a019c1310246049408e8275006e04e4178821d0456089c648803304820f0c75885fb0bce03845e584a9088a10fc83782b5064e0674008816d0672015a019c5c50272055404284831f9e001c00280330712130c0c583c3063a0f9419f8b8707a230545328e0713720b644b043c391460f0c2c3418b88fe3c743458c8682630554098818b048203c431ec0e71d35161e3bc84368317038c11e8023211e049c08180f0826304c40908235206504c601b8131006e062c12081550272120c45189e31f9e02141dc83e509161de475885fb01c2056c6d49033023615746758bca8317055401b82f101c6062c45189e30d7204c40aa813909063f3c04283b907ca122c02f8779063a2bf411882210b6214e60e685b4831711fc0818c53047626641f98fbd0c7904c62c38b86806f00dc09885390536062c35fc121047a008c35f418b831600dc0988539053640cc35fc15b1a3e13943334131806e0a6c09885f102b604d4189cb4915de061c0bc8b971bbe2c6a09ac15b206504c607180050012001c24180370626228c14d813502622b3c2ae8023067e2d245bd8ac915de061c20f8b9719422e9209ac13905e2062c08d8025003e04d421f8447133607da0c5c037000a0a6c0bfcb49146205fc0c5817509be2e5a189c29b05e2040c629824101c608ec09389992082009422084491d960ebc0638e2f0b5619a2120cd21130903a622988c6806f03a40aa8037062603c64f1863f11463f1c450848917462e9439a8ba701e2173430788ca806f03a4178810318a634844c28241024a040c1788c531a422614071841b071604a401b43139d62039c3818cc3082a11146898bcb023a3b8a078c8c91afa21c201bcaa9159228c45d180cd006e03c435f870706262da468984b1839e425a120c0e3024e08ec112823c81d31c6c1dc82411d62039c07484b1062a3cd46268445200637ec08d805f179512c6393879c84831c6c2e2815502723f1c7918fbd0482228c4f184890e6a) (ReplayFast.packedGroup 6 0x5b423584890e6e1d045d886a9125e221444388f105822894298806882db02fc013816d05ca0804106884105360f042358fb709121cd46b4813f0f5505b6106802710820b7c1e08fb7143603bc09f879481d3009c05f80e9122a03a40b680271082247c411416d8402083405f829b004e0f041618fa504060b9410087351ad220d2074c20d004e21041e082df01d102de05f858f026602fc106802710820b7c14d83c1083602dc62a8ed7044e372c3048bc31e1a087c0778862816f20a409980bf041a009c1e080b71081051e4e68daf13a102de16f846b1436122407787410d5224bc4408863016e39b44434133841a02fc14d80270782106c097cf27087e25d41d285ed0cca19ac00e8cb5186a16b43aa855f094e14646a88644817f0834013810b017e203a078c0270216200205fc0f108a602fc45540f1841a009c1e0846b09121d043548841039602fc522813f041a009c1e0846b09121cdc5d888411f6e0b0c09780bf01e234e42e2878f20161fd205fc20d025e04cc7a485210ea617e4165802710820b7c07383c1083605b405f8193125e0ae437486f70de2051c77540bf904202fc418418b925e218a099c297025e17e431e412f841a009c08583c108d604bc0998811102e20047028818826704bc7e3818b041a009c420812f078211ac24487370e822ec43548133118e17044414133826620cc4158e331045062e09f812f1f8e062a10dc84109121d04354892f101104be10680270216203c3e4820d004e0f04097884108d612243a086a9039720a4099c92f10f504be09f820d004e0f04420813303163f6c3ce902308ca0234097418b804e21040a7cfb70f3904ce0788439089e1004619886a81e30b7c50d8fb7207103a650d80ef121500ce16f90391435009e10d80331d32009c0f38033004e039c0a7818b05ae03c43a9828d15b204cc78f86f71756123c0768d29217618240e5845301d23fb4461828920d9072e01980f10316053c3a988eb0267072c4188221105903c60c582d7029e08c40788f1f0dee1be45d58bb1117a04cc2298da71b3e22e2078c18b029e03c2118cc55006508761e3888a81e320c4410882d04fe03c20c5c14f0066009c09f818b0ea61a0410e901310fd08760198027027e062c3a988230e6e2ec44d3874d1101062e0a78027027e05b64418863017e21fa0a7c03308de039c471814f05ae05b445584531b4e41643a086a91faa0a24460416d95b220cc417846f07e6172475786f91762416c2e28cc31129053e118802780663a64013413390e61d344374033905204cc019816d0ad6053c01981e51012062c40b829b1dae089c888881a831700cc0f288090572062c0aac1551035062e0f28809128a0bfc3a2880705a643f20a7c03302da15ac099818b101200cc40a81551036053c40b821d102608868879012843b26242f28c58831705b40998033102a04fc3c683cd086e1cec3528221031505b609982cb02da087414d85ed21da372c76b82270cf6139429d8240843f11bc244894b0e6a22fc4d58874843b05b410f82d7057204cc13088b3043a22dc197886b04020a341758d690dee0bf210ec94505fe0872130c16d1526087e09981e5043e43b46e58ed710fe2fbc431421f83ca21f4301821f1106251417f887f1e1e218a120c66b0b3e3c62119cecd1301089e16585ed0cfa110433d86631d1e43d20b6c16d152622820b6c8a1026605b4453844f044e08c609f887a844f11bc3ce83cd09161cec35282218bda0a6c1d285210b3a13bc335416d889e05b40c5821f910e220c1718e3b1bfe286c304886301da34a20b6c46f0266053c0b682d7152622c44598f1f0dfe1cb472388970bca171c10ec8af017e21aa0b6c133029e062c0b6887c831704fc013416d8266113c0a7846f09121cec3528027027e2204441818b10fe3c3c43185c702d9062e09f846f089e122439d86a50bca05b62968878829f0bcc14d85ed1e4e053c1d2843f1dbe1a3a099c829006604cc407415588da0b643b6413382aa079c7e3813302aa05b416081e50c021e5a0b6c7a9027e23ac44241559f8e11bc24487410d521cdc5d8813302aa254409f8acb110905567e3846f09121cdc5d8813305821d344a8813f0c022202099c829043611bc7e384890e821aa4565813303ca21ea099c21b08de06cc29188a68197424445340518ff20c02013c02702da01440738f490bf213047e240518f3a22a410d846f019605b416581e504461cd45d38051004e062c4348d79052e079424181b3115a0a042f283e91679032e10d846f004e05b4165818b01961004438888305b609f409940cb84360144013816d0596062c10f815510f50146013816d0596062c01980cb08de014414b81e504461cd45d588bb044208744364223886e12241e68cb284431cd45d58d9f10d101464518051043e21c413e8882843f0a241408862843b0a045a442039ef220aa0c5c201051a080a065c0330ad6032c0f2818b1026205c8098739102a201c35186128197228c23580cb102e0a24404421b8066203a0e5c4531065062e14b82c30396009a0b6c16d0f390616237869082db06140b680270066062c07382c3052e3d0c1008e9b04420c4a0c5c0e700b21a04404846f110a122439b873b17621c6441182c1142e402c3388879110617142908e4b208221dc20b84f70792))))) (q (q (q (ReplayFast.packedGroup 6 0x31a0ebc2e71abd068e09b809703e5057e04b8095017e120409b812f08c6057c11782b10bc6021c6af8d970cee151c2bd8c5b11ee3ffc08c83a682bf07cc2f180870b422e1a07fcc070f4d03e67f589590fce41743fa40c79e9e081a04bc137017e0254241857f0a25025609c812f026e02fc00a8483012a439410d90dc812b005412682cf026e02fc17a812f012a025c0638d5f01f20e9c7c48f6918ea0a2c4a0862e81f300540978137017e09341678095012e357c063846105ea1204241810101f203445f986411cee0a2c73f82b51d92316c0d1811d1dc2001c0af8a02818f1dbc2f784ff063e15242648d6b0829025e04a813703e5025600a824d017e04dc09784830afe357c87882cf05ea120407f83a7012a025c5f4818b05fa095c6398be7010e2f9473b81d705e20fdc12a80c718e90bf67af8086849b02fc0978137049a07da178cecb17c9097e17a907b04be021a173cf590edd0a2e3208643141d062e2308413082a0fdc1908bca81ff118407f80f901a2062c64882b5089206745f48cd9064210542b98f331f0a0eb400f8fae81bf046407280df179509362a685e2840f1f643e290550fa5062e230844b070a093205fc139025e02fc451847f0206321c14588ad040e0b9c81b8fcf0c1211b400a848b090a0bc439b862b1762220c411818b1bb60bf2178c4851ff60b7443142e7851604bc05f81371146081c7e78015058a11fc0818c870c1222b417387f514ca3fe43c28bb10ba219c2173c28b025e02fc09b88a3040e11fc0818c870c1222b47e784850f2d081e09780bf026e228c10387751766039406f898503e50a2e09c812f026e02fc1738461002a120c451847f02060fcc2178c8705fe0a2c10d8a130d3a1a2c6008111207635d41d4839b0d3d086e10d82ff07e611fc081842f1332013c04d82f102220e140358be71f090bc610d83f308fe040c21784611332013c04d831507ae3a0210dc3f308fe040c21782f118a62664027809504350bfe1f9847f020610bc64384e718020e0c6248111207626641ce8c5105523472103c47f0206321c1f9842f08c610a417f8a13040e266402780710f6d0bfe23f8103190e0fcc231868b0826039406f8bcb03dd0b9e451846108fe040c1f9842f190e0cec1c1842885333824375418b8e1a253485a86ab08a225a205fc18b017e40dc14540bf817e062c413883508a204e400a881f213e208a05fc139017d080e7e7846b113a2b8444d40bf817e062c00a8299040621ec80c89272169080e1018886817f04e40c580bf08d604bc00a829905160b9c7e782fd142e227c85a887885fb221485a88ca85cf0af423590890c1209b417382fd10f2218c228903c85fb04cc31090b485cf227c443887508a239d214cc853109e441c430418b905204e414580bf002a062c42a88ad10f64064454812f204a0af41e483b905b23c7c37c8bb11156114c0d6d0c31115062e09780bf002a06b40c5829910f50b960a48aee8317221c101846b204a232c229818b091506b6430884f05b23c7c62286f710be2e9c8128d3110b902fe05f8137045e04a409c828b05ca21ec0d68899220e20ba0d6c015035a207c8508826835b06b444a42e5979a20d446281ad113d0a2e09b879c81e337443f740bf827204dc09480150f3a06cc05f80f10516005443d82c390aa0a5e80c88a885172f344308203a03a232205fc10b10f60adc10183010dee2e9c05f88ac81e304bc09b80f1027221a40808207052a1e740d9801505160a5c417829911010a5e23582971052424445540c788c2001c00280e5064209340938449003e017c06383ae852f04bc0d98137002a120c2f5871d17961114605903b02be0c541f58ae7052e20a414cc2d911263c7a14bcb8d109d0a2e3ce81b308d6120c4308835118a424446585eb0e3a2f2c2228c0b2076057c18a826187d6407a120c4e7192908c64b587c484372fa479a40f18272089c43d82b701e222b20ecc771140d072e2f580610b060c541ec899f0aa60fd2097c8a1027221ec41481d90216072c10d89b7189604ba0fdc2b70e821aa415089bf050a211a097c12f05421be4420859910d207ec15341d9826e072c10d90dd02061e74113857f136e06cc7f9827503b204ba113c01510a908861428ff08437086c53e421f85a636c210dc8a31ef21d04354891911463de43a086a90396005440f8f1f05a621347768e9f10b9072e0e588a084070b5416c884a839704e443d8015089e215415b87b9115a0b64627418b8e821aa448c416d910e35f443141339afa0c0c82a412f84ee0a1443840f184ee3ab2074cc41118502fe4d2884080d309f443a40279a02147a00ac015089a01a405f820d004e042c79388e8802b083400a80e900d2009c1e0846b0216086a00ac13f041a009c1e0841b017e03c408582e9025e03a4034829b08d6122440c87371762402c6ca85c50532409c48a8ef51b320054405412f853604ba078c20d004e0f0423584890e6e2ec409980e900d202fc14d810b1082206c69990110c122b9440c8b231016171484340e980d2083407840b7936a3b344c14069816e02fc0348e991f8d01a60b6806901d20834013884105be02fc1e0846b1436122407680ef0e8225cc354818a82db083403480bf027e009c42082df07823edc50d80ed12e600ca034c0e9016e083401388410782) (q (ReplayFast.packedGroup 6 0x409c57285c50bde177c304809120f641d46c582991bee40dc24587350e6e2eac5d8900b11790246455845320161dcc5d58ba71eae382c0f2884a806f025c0d3846f0196013c0078f9d115500ce445803308a6025c00a804f032603842378091006e1cdc5d880e9079214bc0c240e98f261d743d340e18066114c0c9809708de013c14e90870b8a402c3be872d006f122c1e4879c806702440c98097009e00cc3cc88912046222422881e5006d00ce0708015032600cc42f87a9118e0f2421b81490e761b8c08140338122064c0278015204603a41e4803310a6016c03b86b6806703a41e4800f08c6013c163867d0b8a408c00a8f9f02aa10dc39c86a30065055604280ff149103a60278015058e06a43c940e1809e003c04b8193012211bc7ce87a90792016c48e815e8123064c04b846f01c2024444690910f31024600a800f01c219b40488193012e11bc241852b0f4a0f240e540e1809e003c00a80e110a222344488f9d058e118c287888f1b860552070c00f002a089c074850f02ae03840a484f715e5038646084f501c103a61138193009e003c00a84831f3a03a40e5c15704c1024642d885f10a20f1c048415589e603860a48af2801f003c4144033850e3eea007c8a10066055400781ab0bae00542b28ba2801f003c00a80e10582201423790ff10b9038600a885e806700cc0d1804f204e055400a829d0a0a240c26280e08347068c0d3846f019606ae0aa88aa834f064c3ce41a382aa064c0078d95103106160f2884082ab06ac11340338066003c0aa8185111e3734405846f21fe22420c2c185006600540aa85650792025c23781a317c2231c2e98ba28347005442f8e0510b906160aa80330326003c0c2878c82ab064c02781550f32068c81180852046222403b8a68834700544288799009e0b1c241888d079a3e7c1304155809e064c24181552046068c0d383c91219069e0279023090624f43cd83bb07ca2d7a0d1d0231ce20c8a0aac1930fd100de41e8feb0a5d00ce02781a7032600cc01b88a3053a41d422782f9001e00540aa81a308de122439b8bb11b6622440e582e483472f34350881882ab217c3c98851100a21841e48154806f064c0d380331ef21cdc5d8804f089e064c007801513ce00dc05f87a91f6e057e0f28848806f3de439a8bab1b3e113c42f8793109a0b047db8527108237044304033809e0794019804f053a0b1c00a8f9f1ec6068a019c44f009e408c0f281f9001e057c61880370e7607ec35981fd0f4200cc3c8415f889e23ec244873b0d6607ec0af81fd9f6e20fc6fc883c82bf0af43d087910f360fc40a4815e83f71cec359880b101a37e43c641f9801e00544208793100a275442941d7980a219a0e5cc771ad635cc6878d67024e199c2158a208357013c163801503533e7c17241a7835200540c9804f053a01346f68d7317362bbc81981a7208229a20d4c04f03260fb484682c7053a2d2400a8f9f03e22bbc0d1817902d62c6a0d1c3132065064e09f804e8323215c4308def1b01057e0c987350e6e10f437381ab071e06a208fc627023d055623790910a5e440a04dc46d01350536235907c825f3de44e04103850e064207cc96d1b66277a063d0c3137902fe48d8f7881370b6451d409189ea1d7a030c8731b6621aa027c00f0906051443d809700c22254228804e811f0524430406180c2026c00a83dd011e17dc162809707ba17dc00a809110aa291416b846f14760a144544091a0f6215452282d708de28ec13b8868811f025c063806101360f7407c8841002a11bc456800f11a220a445488550572064c497905f20320a1437b86f9140a22ac4518cc71cde335c58f86e70dda0244047854d07e602fc2b8856f03fe3924361849b029a0a9476340f9a04a00541628c3f1155031e0f38060812b0a5c456406180c221ea037c50f172d0186030801500de02542288853018e1ffc21b4095809e01be007806f08a22032037c015001e2014037815480c3026c04a8097114e0b5c0278227056e031c18084370dee2eac5d3848f01da03e4456882908a60adc18086fb0d460ee437c8841043a22ac0c982a7125a018418a81cb03f221a41ba88a905de3cbc142820f0ee209ca07ccdd31081025604d8097114e025441440c7856e195204ac04f08a6089c00a8bd3086e0254456821d1156072c24b88a9114609442a08868812b0b5c78f86f7174e373c2b383b9043a22ac03083150396405c4cf82c318920444451404f88de12243a086a9009e025204dc09b10f502fe12486f103fa03d204dc82911422a4c04b406f801e2054406806f1ca1025e007880e812b0b5c00a8f1f103d01be00788010e6e1d045d886a91a36415449782a1100e200c1428979102d013e15b8600801f04e404b80bf05ea120409b812f002a025486e81031e5e0fcc217800f1ed2439c0278f730c86026c3fd806f08c628ca04ac0970216025405f8137025e0054451815f059e031c1178a6501f23e2410390370fea41741ae87bc81f3025409b80c7045e0ee405f88a302be04bc00a84831d920e9c08e863303ae03e472a837a818f025409b80bf1146057c00a82cf012e042c09781a3018e3e24103846b1f9e122c39b8bb1040607ec478420784be357a063c137017e228c0d1809502be3f3c2358085002a120c76483a70202122c3a086a91282) (ReplayFast.packedGroup 6 0x3e007884080c311b416c9070801f051c0fc80610146003c08580331a9e21ec15b81030df21bfc5d8872d216e40bc7bc808708a61aac4508895026e222a043c0a30066353c007810b02061bfc3968061216e11b417086f7174e1a1c80c8087018e11b415b91010066353c0008135012a409445540c79392444c61289c6810f028c6a78f79010e1bbc4f04087a16e04ba030c00f027203f40198d4f08d6047c007810b029e0afc2298001012201844df89af0df20ee45d880c701fa00cc6a780bf010d053e08f803300021bbc465411f801e042c07e80331a9e053c08f406181fa01820a7c2b705aa11ac06f8c4e828f04e4007411f801e04e404840df8002114444f400f81fa003a06ec001115902460008886801f003c019848303d60512007c00f11de0374048800f10060f345ac8f6b0f110376000800f103502463c6800f88de003c00a82c91082024416f80dd01be3d5c4898bab0d9a1cd43c48f79205e053c7668d93028e047c4608fa5134608044c3411f9eae2eac39a811e828f00541648001131e051c62189d6829f000446240df8f4a037606e8840801f2104007879d1eae1b343c480df1752053c6598453026b00cc6a789311efe230a08fcf7913b9037e00088c501bb1e747ab8bab0e6a3432043c001116d003e3ce8841035600047ab8913011a1b1c3668bb10f12021c22984d1114614bc4ed89671b0e373c15f800f0c2a185c2b7866f0ce217548858704810f3d5c366878917561cd4046891308de00040438ba91b0e27644e9860f1ef200cc4eb8e2d028d021e4898001113d01863d58001800201840fd857f0215000606f811f002a0bcc75380e101fa00040cb82c903f6120473d8087053603747528e91179604647598e671832076a043cd5f010e39dc21a40e185920a3463080e1040234147858e9c823f018442d80fd0066062c08f8061026a0bb46a7846b0462122c39b8bb120b6072c3a086a90e761a9462282a105a606b4776884c835b018411880870ace166c327896c8317018442f813581fa018442d811f01be0184019843b10ba04d41e68836826b01843c9411f80c204d442740df81fa018408581ca80c307ec08f8135006603f4030876f1dda15fc3448d5f16aa07f406f80331a9e02fc229860908d608340c588a11eb209d40d986f90dfe2ec4396848b205e0ee40d6903683671da4484418b8f22093c3ca40df8c1200cc08f868910e6093c424406183f607f4453811f03663bb407e80331a9e062c229820d03fe0adc2358481090644143ce83cd1b6238a424582d30a420184433820305fa1c7466c80de836703f40198d4f0316114c15b846b040e1e9442281b32171081e07e80331a9e062c229811f056e11ac3ce83cd1b6242e41698eed1071062e106811f006603f40ff88aa81bf037c0c541ff85ea3bb4166843b1abe186c0ff41ed8f6a07b4467419386d2064a101c03700d63e420c2c54f0fb1047e454811f03f606142318f830065047e07e820b03fa07ec0c282030afe00cc15b899d089a047c420420388d6080c7bc82230f3d080e11081fd826a21ea0fdc0fd039704d460941ab800200ca0c2c8ab01fa00cc00088a320ba22a20aad05d110504d601981dd01fa055409a8841021607f40d582e90906080c6fb80330bb2027411883e9040e2a1c0fd81cb0f5905560fe81ab026a042c101820e826b04e407e821b040607f40d590750066353c09a822f030a05543c6421b840607f40d5820f9f5a081c241822f07d202745c48a87041e203c046879c841f13cc423420b9a9e00ca103c483013a08bc1f48a87126a1fc2101c11103f907fe2408a1483fb04e442088ab08a606ac0fc81b30a5e203a0fdcd0b11a507e607e879c83db023447941cb811a1f120d5c1eb006503be0778f0d0f3d06a614a8e34834f0a540d1c57d0cd1064e49587be830b203c6fb852f030904d614986071b8a189421f81351bae1d8c33441859f3a30ec243883882ab1e843c881550f29058e5898b0306b2284204bcde7055e025c15486231c42378c69385e90cf9057e22290a482af03bc786415584f20b7c0b1414d90460524427413f81f631e2047c08f106904d63128c1b18fa13f4789411f85aa0532081c2b71b6903f607e81ed006503f609f887b114e03f4081811f148a03f4081811f08a2044444a411f88de0adc09a811f02aa055c3ff90b882af2124882883e82ab047c09a8d5b07720b5c15b8841043a22ac6048e5b0df2175c5d890c3114104de1dc90c2826b00cc15b86ef0ffe14d2088c6ef006503f645380fd19d2040a07ec855020611bc0888e470e821aa408f884101fa00cc4dd85811159047e0ef8032822300cc44a846f10aa449486788a91142443c73c4103826e203a030c7370e822ec4354905500c103a627e811e81c30a3409a40cba04a1d2a04bc61d1c2d003e0d2800e812308341e0404f81aa082a01bc07b0ed500ce414800f806e025c23781930356114c00780330f3a40dc5708226806711bc3d38a171135003e0d582c108a6064c0d1800f0066013c37583d72186152429e877d0e5a0244349901311450246007803303460f5c0d582c108a6430c3be872d0ee6064c02786eb0a9219b401b8097002a404c45181110b762e9c23788ad1c1628ac08486090522330201bc04f053a003c7ce8033012e11bc0c981a7006e))) (q (ReplayFast.packedGroup 6 0x36143b08911188e050c24c81a304721d24587818702f22c241a48b048347219484c827904fa2522095c077002a117c6ce829907be141488488ff020216cc29d81a31eda19ac334812b0e1e0a5a0d1c8ff093204946e381d906f50686127889683172a8c4ff8359153d04e619f800b001a0ff2080c2990a9a0ae42d9407780ee14ec2a381a7002a117c03b85ab09f2380c65b8d3c80ef0a5414c810100ee3ec415f899d0886395c25484f90345040614c81e7002a040c1f08cf30cfe16cc32f82a680ef0afc14c80772046342476882ab05520ab469b8139095101de03b81010bd207940d34139835207ba080c29903ca16cc67982951e220f9203bc29903ca16cc03b87e50cf20ab482740778532095c221851f033e117c0d984410342128c24f81e50b66021460785370202056403b8295027202e40c58a3f147a061c52042578532068425181e50b66303c29b867f1bae0ab428f844904ae04061f282b3028a04840808c790ab90ace1f282b3057a05140808c0c857b31b47be834485670de48028145052a040412442578532375c0f285b3181e14dc1ef825684d728844454257893e0c8c0ac8295010a0acc13582570f2e1e6c3c9879f05060c3a159c08504d60a4e127889484d7298c5298187148d079615f829909fe16c427c84a903ca07bc15e8d0108be147c223849483cb13fc27c82bf09520a646eb902b03ca0c1c14984430cb209ac159851e857f177469e84410cf10af60f782eb033e147c22186790cfe197c32c82ab1db90ae627c84ff05323dd476885dd055a368215acd9d00290a9e32c82ab055209aa14cc0150b4633cc14c8ce71b3a05040f74227844e222a14cc5e9219908be6798014841317a467941cb864e172c19240c78b12130c642840307060c9a043c0011166175c4634001810e050c00040878002031c09d8086818f25ec4a782bb018d06ae42d829913e6175c4f54147821218c41048c87028d062e0d5818a80ef028c1278077039506ae04681aa844f3a5c113822f14450a9646385d311690a8e2508dbe8533173c2e989ec8207117c00a4077836601dc081425784ae222214bc3df0a0a0dcc3348761200d0a2e1369046850f093c43c42738d6a1ea2136cd83005e40a2130c84f109a218442f82dd2129097e51b85911471095e127879884a3298c52c834b14b5093e03b8828849b154c4bb4249804a323a11fc699064a0094093423996522ccc1aa8b3e84632ce41188b530b2e2d32118cb39046216545a542318b262ce2117c34f1459089e1ad8aaa80af015c52f42238266355a110c11321c505f657f817d02a9087e1548ed283fb353411f84bf03f908765958b370726295210dce1302322eca015c02b19c9083e2138ff5089508361ea8134841709fc3088f52840f3a843c540dd81ba021a101cb0b1562107c59241ff9ba2227a01bc09d006d07f6017832a83f73e5c88e8dba83f30dbc62e41eb89d6334a000c00112e1077e00083d28397000448b41b380021e8a0d6c001079d06ae000893283170004476416d830e06045694155963a2bc40bc8b4e826f05543cc81370f35055644a814f877e222a0a3c5650b8502d603580b51ef504de1df879c8143001c00281df014104d622f84948267140c28281410216050c0fa412f8146075a085c10b0221047e22f8f1282230bcc6ae410b85463792081c001138503f60008141114903e62a68f751776432c76340df824a19aa06ec0dd11aa173446c40dd8b9e3342063c2d706021be45d880f913c902fe11c85c50c9619345ca40919cae12a2043c8d711f9018630f9076806711cc22b86f2802b0004452400f88e63562000c033001e00540f080610002021c0488d7d01ba1e2a048c033002a003c0cb80bf018e21a2030c09108a600040198015001e065c07e80bf018e021c0ee8863110201843cb4091800200cc00a800f032e03f405f80c7010e0774442886311021e5c2ac82dd0c320f3431b88788003037c04882bb08a600cc00a800f032e03f405f80c7010e11ac00087ab10ea087c46240918066005400781dd0121037e0198015001e065c07e80bf018e021c23581dd0002232c44388750216156406f848b0e8203763548e3c818f0b2472c40bf806603f400a800f03ba304a04dca8501c100ce019885480c30b7430c83cd1ff500ce07e8061017e003c01981dd018e021c235800101ba114c04d848881bb22140998872818f021c235800110ea232c22984890e6a1d045d586a91b3e41545e640bf818e02fc03080dd052a1ff403080bf01ba0a542368b55110a1a042448737176219bc2e28b490cd608541098aa9215e2bba06ec08701ba406468b88c681bb055444240bf80c20004465808720ba232414a80010ffa221a030c0c701ba0184019800f03c21e74043803300021bbc4e2843701371cd43a08ba70d52047c0b64061801e00cc0ee80330dde1e74019808701ba026c43d82d92032018413689c5086e1d043548f9a80c3003c493806103c2230204dc0bf02063f1c04d8033001e04440ee887c822300cc00786a103ba221205fc103000222dc46580bf010d040e0888102821700042bb409b856e0a0c04d41039fb6040c23684890e821aa4085811f856e3c52085c0c710f5040e007803303c2120c1f48001182a2e1a063c03303ba003a04acecd0f99021e01980fd1a9d) (q (ReplayFast.packedGroup 6 0x125409286d1086641243188201015e42145e38216815f08040848477024a1b442178449086618e4318904905c21064057824d0cfe085c15582a9098609a47a28bc8815f080408481250da241240a0847705c2125409d83e7047e3674042830d015e0562100c10908ee0494368842f089210cc3189049028605041708495024210645ec8d03064a159425e820105b63a8c1ae83db05920e040428393061a03fc144828687031e6c41485330f510b2e165839c85b7042414686d1086618c4098814116ae11dc24a841907ce0b6c1268bd485b7042423b842f089210cc318828d024241241008bd9064a3ed425e82a91d963d143c342d3851a05040909031047a0aa4341878681630b4c86240af871e1e7402c82f307720a4c43d82d70fda0e04059405b80b60236830801480b70bcc1ca80af114621ec42082d708e60cbc1dc808d00b602c2057c39505e600541ed83b9012e312c43d889510820b5c43488a904fe02bc1278d9d05b622ac22c858b1cc240d442a40af84fe0234057439d88be352a1cac38f0f390e4e5a88b2d04562cc21c7c3e100290b9e02d82e687031acc37e8300860b11c416c83051b6d05f60be8ada86f7101c6a4436988ba3322088c4d90a1e142c6bb801d02210d765b18b8f04562dca1adc299029e22621acc245159108b65188b69045a2dea1abcc6517d60ed21aacb5d144e08b45b6435388523612088ccbf022232c21a8c2990f390d3e5da8405093a0d1c0058340869b362410d434b9b0a33846b28766854b0a9442f421d88ee2f448008900834709f41448870825f08740d1812e868f127c18f838884472e5c1118b86828b0d2c220845b068e05121a5cc1f06932da45c3829714610d1e4cc8a1282631104084843f002a10c4315845d051a116c11f842f16ae124c1a381a9051a08045f88787055204c21a3c01502120b8219ec097053d0cee5188b7b04ae2e5a198c12503510cbe1ef8014812336ec0484325880617f2191c92917090c865468a73083e2a0218ec65b053d0c4e5418a8104722a22188ca7f150208ac544430f820e4122186ca6314b208ac52d4309a0523fa474a430788ee3002181c0c912010bfe61c81ac85fb2acc597841f168d0ba61748b7685eb0f7c47f42f382860052178cbd1140d0b06160882885df31a4487422184422df2176c1231eb10ba64af8ba085cf1a9c15042e597fe39da170c4411a4e35d448042df912a229c84a88aa85bb0b5c16dc8a111521ad445542d596ee2e0c1138b64858f116c39f42c39f8631e414f40c788ee031c6c642bf8d1a2d6a15ec8a91142258c45541df868e077a15cc34706210ace1a38330835b0d1c0d642ad89ea222a153c3591115016e02d888a85330f2c445429786ae222a147c3551115095e1a9888a84a30d444454239869e222a116c34d111508ae1a5888a844f0d24445422386b6222a110c4f11115079e0f38b708143028404c416389ba058a0fcc4b903f108665d6852483db1e0c80d81a8818f116c23b90d307e640a42738411068200140634193832607b204bc0151bd2194c23e8223092a025c09985a519621b3a04bc6230cd2047410c8221002a188c330847d044612546f48653012e16a43a74223802a194c23e86230882349c2168053199a04cc3f04221802a37a4329847d0c460fbc22d8e4f07e632c411042198432005210dcc8707e6348a10cc623043208b4099865309b215b46f48cbc83eb03f40fa42199bce0aa41578219053608da10ccde705520abc2b686530c46086478d82230cd1086611586610266136460e42178cfe2dac33c42098c3a44720f3cabf083e2e520f2ca611d8e0ecc2188383225502a650c80a913f628fa0ebc3f3195e112a0d9c9370fe506a654d837d1115069e1de888a83470e54593418b88920fec491801082ff2fe46a1839b1801058e1b28e1c80c32b5c14780c91d6a01841c0415f92763822054c0a9014e27d20abc37b044d04be10e8a4f07222942095c47707e62164662895a820315441ed902c81f32e8c5cb8649174903c63328bdd0cd1032e23a82e317562e9c7a58685202a03b430490d3114503262208cb6818311dc6ea4077802a117c09580c100ee13e432e8c8119e619f42d58e0302be125203bc0c1053a03c40958077002a05046ce8499024a048c04280cb043603e4064818b14422fc4080812f03ae04e40a485c5042e0ffc6798dc715bd05264148157049e052443c41578f2e05260a4821882731e4c1278852825f06843cf410193ee298c0c18162819704ac4458015018203c4092812b0202032c2d78c0e8203117c07c8a9b1442124419e84a5094604e207cc3231be20822060c0c10b62005406084f909fe117c14c8495088e16b4077c45f01dd03c60958015204a0f6c07c8e4081df33cc33f85dd055a44ba064c12b1115030600a812b1eda19ac33485e902020f6c19180c10eb2046c13540c180ee0054334866b0bd205fc0958f6d02020f6c19184911b3a03043048143028204ec24c80c91146361400a8d9d1116068c12881a701de04bc16d815681df03c417180ef03ad069e0d088570faa3eac3ed41a382b20942064c12b002a117c24c82990192189c29d867f055a147c224842f199e36420bfc2b1194505660bf878c8203005433585e91b3a12640ac812b00ee005433585e91eda0404191866911fe) (ReplayFast.packedGroup 6 0xf342d6826d089a037404b866b0b8a02b43d487971fba1eaa056c1430242388c05085ad01ba19ac0d08253079a046c17082091f5236a469084bd0b8a09b41c780fd01820c0c27381fb010a113417985211156025c16086730ef61acc05688791fba227a056c059049e02cc056814f0112448c2ae40dd85c209b422681430236030471181210342094c1e680a102760bcc2908255047a03744b78805213a213a07fc2d71d2503760a181211c4602841e681a104a6046c0608255047a03f406e87c702c903761e682f30286048471180a10342094c08d80c104aa08f418184e705c209b4221838f0b5a016409d80fd03fa09dc0a38c4b021e36ec2ae8085059e07bc85889e901120a3405780dd0ba6173c07f815913dd09de11e8ef104ee0a3604380ae84ef08f413b85cf015d09de13b82a5168907f60fe80870ba631bc2e7814f139d09ee389830284ef09dc4cb8285130509de13d8277136505965a2816515ed095625e8bd884a70fcc1ec421d82360b8433a826c83fb2e0c5c9828f16c906860a182e1004a12fc0afc37904d9050e2d6814301420b8411f826d01920e3c1f58d4d024e042410e8a02828716b40d44135821218c406040a1814216b4092811d0342050c05082e10352057c092811d0342050c0d484bf02ae094c05083cd024604ec17980fd05c209541468bd1026a38542b18d130dc2145c28c8325074a2394195809903b607ba09ac2e11b760b241fc8135040a10c477383a503f90956092811d0342050c0d484bf04a602841e682f305c20a7c0a38dbb09520b3c28c82550181094e092811d0342050c05082e1052a0a6c0fd80c11b8e04e20d0c0a1024a068411f81a905c20e3c6f841a18b5a028617080a102fb0934136413585c23f22050c13b05e60b840508135012e0a5443d87f905bd04e632e82f102ad02861708135014103fe0d080ff0ba604e20a1cc371e81028608e812502760bcc0be81a902ae12fc2ad851702860a345e880a105b610a41e040a18ac20b2425f8ccb19120cac0fe80a1177e07d20a1c12502fa06a425f855b0a32332c2b0812302760bcc07e8d6f074a0cac04c8143037a094c14f43eb805e2ff21f4c0fd03ed0f96170840287c32e445c0823916e9007625b801d0cc90f7e5978b33044e2ca2035c06b16ba2d6c11c8b6080d701ac5b6822b16f901ae113828f16e10056035801482ab055400a436986d20052088c1110029087610e801487bb412400a430386060052080c10100290bd617a801485df0bbc00a430f861e00521edc90100290b1e163801487b333bc00a4307860e0052184c309002901860308014818f031c00a40cb819600521ebd09300290f565eb801487a733b400a43d19d2a00521e7d0530029032606480148397072c00a428b85160052060c0c1002903be0778014879b23fc00a420d841a0052099c133002904d609a80148217042c00a411f823e00521e5ccbf00290f268258014878f324c00a43c3921e00521e0d0d300290efe8418014877b379400a43bba0c600521dacdab00290eb63628014874f244400a43a5a05200521ced02d00290e5634a8014871f390400a43819b4600521bccc6900290d7663d801486b71cc400a435197b600521a3c72f00290b8623b801485b7116c00a42d388f20052165c47b002904f609e8014827704ec00a42ab87b60052153c3d5002909b624a801484d7124c00a425989220052126c45d002908fe42c8014846b005422d840e8467241c00a4215846626c204ac0950fbd07fe5fa8cae83570124678412b86b604ac3cd41a786f209aa0c8d0af1a8a19aa0beccab192d05b667f8c2880e30bec85781a880d701c40358bda82b31b2c70c415587f62402016c02d047505160ff80ff02b2361c63780a70f39050e00a814303e904c62b28ba303560ab45cb412b834e0d6c3d240af82fa05b40aa400181fa000400a8131015e042486990491b0618e41a0800b02560e6c183412b9b0640a41368477025500066258131015e176c20c8109002a04ec23b8143028a049416981210da210cc3048639032239042878ba315522d245cb82150c9e08d4000419187ce08fc5d1808701ba253c15282bb0b9e06420a2c109028a0964126833b045a0a461248fe084b30514098810904b20a4410b8695140d0a465fa8433045a12e4671425984b23b3a126cbf112720d020a2c13108321d5c0028145042d08fe7018cf2846b0934679421794622da41538b96828b1a547f0833b02832fc4503413182120bcc00a847710b2030418184950c7235d40a0845d02620d040a2800518da072c0d4420186a2229a095c699064e0d1c20240af802a10640848477015e080422d814110b2321c6c686310c722fc41a080050256049c07385f5042e17fc53c8a02842f19fc1ce824d07cd04ae1f984770212321c22d828d0d3a048c09582c6840302bc20c810904020a341488d471bfa32040a082170866321413542178aca117c6fe8d4708ee2fc410b843118560fe4870867e842f0d04005845f08ee30bc1668429071239040fb4201815e10640848127178208041358bf104de18e41a08c6d046a280a100c201042e10cc5e38302842f12dc5f886d509ba09bc63685070c620b2c681420188ee08045f886d504de31b45ea8d02840312dc219842f0c62340c2208216815f11dc20c810905c2)))) (q (q (ReplayFast.packedGroup 6 0x2e1a06fc0251c1e339419385ef01bd08ae4e5814f0fed0876170834c83d707dc85681f483bf040c84241cb9daa0c220e3c5a7004e02440f740efa10a03ba0e1c4c321ee0c9c0038005219239341f241a189ce36140d08341000a072a0d6c24d07360d4a0d0c34f0d3103d607a8a5c830b2e1c518825116f505965cb8b69051e2e1a0aacca307950526081867e8287000c3c140f594b608e453140eb934209f41448283131a271c4b2826f0bea196481840dd849e04ec5d740db873a0bcc20540d9849a03361d7844704d903161c78101088e0f5405ec0bd208100fe1aa803f143e089c51140b5808a3084031406589b62e92021c4db0b6201945c2806501fa136c2d885ad09be136458c8b79173a09441138a2f16ce04941a18043076e046c1c78ec7151a400c1378185038e0784492406589b616c4064823300ca228a036c11b05f901965bd8b87083e0944564811b146100fe1aa8251052e2d6a01ec2eb20e61e1c0754027895215e4013401ba17a2ae2001c0fd0236005c02083dd02aa00f4001801b06da1574050803f15c6061c6aa403f9a26353403d83688037000c01e801b002e046c07e804107ba07e40008d4316de2b340c38b08800700f400d8017023603f402083dd03f2000c0368d4313e22c4a001c03d023603f400b804108660f740fc8155004a048420d8d53008e2dbc0318011048601940014019842625b2001c019157e2a8c574803f019a000a00cc019030e2a5a00cc4cd0032061c5564019807e0a7a001cca90032000a01ec11b01fa005c020803d0036046c092800116de2bea036c11b01fa005c020803d86da0c0a00dc0fd002e0104092801b007a2cba020c02500920d8c031403d804a0b8401e806311ea01240fc818116e100f60c08d548037005c08d8125065a0f740fc801b1566060455f401b802e046c19683dd03f2135c02081210836006c199824502c21c5436080f5019a070a00dc1251691005e08d812516d207ac00b803d016a061400d806d04562b2412290a9167d01b600d8125023607ac01e80b5030a005c062824500da2ae2062c01b024a046c0f5803d016a061400b806d165d006e05a803d002e2da408d81250242106c1b381550aba019400d8ab9048a2cba00dc04109ae0acc3888359153a2acc00d80cd0d2d02d60f58b1a80db09ac036403d83d62c6c08d803d159101b606e8428807b005c5b481210236049409d80fd083600f40368001155209dc05a87d3177223740458262816b16c4040c50f14520074635406d807a005c5b4811b024a048420d836706e205542ae806504ee2a740c08aa2802f07ac5b4811b024a048409d80fd08360284040821d002e2dfc5868aa115762af40a184af007a3cac1cb80da802f087402f8081014207ac5b4811b024203f420d80d900da005c5538ac3173200f4257839101b5005e090811b16d2028410e824b01fa04845b481eb0142020410e805f01b201b405a80170b262e6a05ac03d09a60e2c1cb8391016a3dec5528a8b00ca006c06681c70d2e1b640b34017883603f409d812116d207ac0508081043a017c06c806d007a134c02e8125018a005c126893f06ae05941784017802e2262062c4d3038e059c36f81ac802f00f400b80b514e22a2c25780da802f005c25584b3095e2a2c575809d03c2358200bc03d01b6290c5388017013a0ae40e280c481b7006c06686bd057101b654c8b15162e006c257859307220ae438487510e421c140ef81a500da0ec41498a4a81b3087402f8081014207ac5b4811b024a048417980fd03422a645578afb162a2c5c00d80cd095e0e4415c87090e161d4435d870501b6069403683b11496052406c41a18102046c09281a11686091456141a1824a046c10e80a116d204841258245153a06845a0424b952a2b040d0c01b095e164c1c882ff057106161258245048e2b1a0a1cb0d17022a8455d8abd150600f426980cd038e1b6c07a4081823609ec0a1808101422da45c38b9b072222642cb8b96821f0b841604081814207ac08d812502760bcc07e82e1079a020404b838f04da110c226827b0cd607542e282f1021e0c940c9810d1fba0612087c0a105e603f47bd8397139626847ee89c881030e6405080fd01020e747bd8397113502061cc83cd014207ac09082530236049409d82f301fa169c0ea8303073a0bc40248ccd1ef615741cb82a514d2043c69081a1010215942a58b82873302840f5812502760bcc07e82e10b4e09b422181d5064a07bc49181b716010c9600390b103c201b2178ca7504c729ec0c08a8883d7046c5b7800104c60d9c060811b16de18c412e826300020d9c090810f0aba305c17584eb05e603f417081eb051a0b06221826c854b294c599808114f5098e08d8b6f0242043c000855d05e603f421983db1de613a4131825d0c6211240e7828c853f033464182b2851b42c40d8808503ee0a9c70483d284ef006c1cc425585c209b2040c3b9014e02841d8853e80db0204042806d07a5093e003800b00c507f65b481fd16f5037622480dc83fb08ac5cb41fb81fa0f9a0d0c285120905f63f68f1481ff1e9c3cb87a901fe1e7a059c24d17790286170817d05e621ec05980a1079a0b5c16f416585c2046c389842e82870b840be40dd85c235d471540b181621eba059c13b101d02b607e879c8143028417980fd05c2) (q (ReplayFast.packedGroup 6 0xae0f38189144500a6092801b055619ac01480251b3500a6000878303f9006e000801b0056023c092802900d609c43344029803600ac07e808f018a13fc17985a70052129c0aa8137170d00a62d684ff09f2071c223802880570004015901b030900ae00d800102ae06a402a8d8519c2432433086690b6615446ee8a068037000400d81250056015480d81a919c243242d985511a26281a015c01b024a061200dc2f30035009e0ab811b03ce0c8c11c8b7a8037000401781ed005e00fc09083df00d6006c26f802a803700bc01f811b004e03641ef8b87000203f4451803b04de0afc05f8227029e006c4bf8289132100ee013802f00d6036401f812102360f7c26d850d096a0e5c075402f970e03f4017803d17f200ec0ab80251c1e0c9c0318aef0986011c77180af2132084c3e2814f12c900f60178b870002009c01e804301fa009475d831307760ed40318047008a228c038860901fa03d405387d9027a1fda038c2fd03ce08e40c08b06808700bc01d403d805e055c01dc043193100be07e800100aa326c0208a031a860bec0738d65024d00ae28684b703be3ce420a82d5010e0a244a74027805e007c07e803d0076009c07e802f02763cac189801f005632ec801807103c206ca038c02f003e03f465d900303c200bc092803b004e03f4000806b194e228c015801f02763cac65d80470776046c189810d0c1e01c2042c7cb0a9d01c62d98ba50402053201dc02f003e03f401d803d8106018a01dc03b01fa0eac06d403b804e00ac0218c99073900be01381848057009c015802f017a0612015c0fd0106386c01f802b02ad00be0138101011e0612013c001004e03f486a40278002009c07e8083067d009e2a8800119c2406c2d9400185c20e3c017802700760004056829301fa00040428a6880030fcc0178027007a0004170807107a2046421781a1190d01c617083f305b635c411f8bf91782130c1638cdd000e419c87c81c303ae083c063403d804e0f5c01e82db1dca0fcc001809100e2094c83781a701ca2fc411a8a02812301dc1eb82e109fe086c2b9828a80e3009c1eb803d01222fe417080710682189c3f08c8681230fcc17080050b1a0b1c176832680e300f4001802700020f741d6830f023a05d4501403d87ae009c017803b9c1e307c19d802707ae3494017c027005e000c10b402f8b62009c0018348805b1f043e682790f8500a627c85b10582071a013c2e1065e009c001811d047e0e3c06080290a0a0df4315803a80530bcc43d832f079a04ec013823f00520234016827505b900b613a88111032206c16c86b5102d00a60138029065e08fc13a813b01fa00b4408809d065e0f3415086f917622a3c49b8e33032500b6013832f047e09d41e68255089a0b5c15e402981fa00a404b82f3065e08fc1e6813b189600b2014c2f3065e009c11f8275027603f41e6802f052a1eac3cb82d900522554408402985c600a2017c027023a000c197802f07ae14141be80c10077353409c402f865e03f41e682f3027600b63cf80ff0059009e170838f004d00b63da87b101621eca014c7a704e61e7a013c32f005e140407e80a105e6009c12a8443011a169c0f78e571241009e197800300e20dd419b80290076009c01681e111c100b6197802f000601c41ba8337005200ec013813b01fa0bcc17b84fb0a020cbc12a84430b4e07bc04881e30eca06bc0da8e7a80530cbc179802f09f6140407e80a104aa04d422181c6804f0cbc001807106ea0cdc017850509f614041e680a105c200a411d802d01c600f40a382550886009c0b981e2807b0cbc01e402981fa04ec197800300e202641ba833705e600bc28280a1021210ac01d80b30052078a059c0b30f3604bc05fc0bf051209f43eb40bf8fba0a043e640b38152237c2d38e25034626a40fc8f4e80e300bc280832f047e000c1958d4d000a0924084803d8076078a017c003065e0b840ab81a9005e049c084842500e200f40189001140501c61978157085610940d483cd05c2130c263831b1e2202fc11e80872002282a01ec2e1065e057a017c32f000606a401e80c9005d00f61eb8cfb1e2100be001832f035204640ab83371e820284170802f049a0c5c059871f07520794038803b140500be08c82e10862000c19781a9047e08ac304802f1e820cac24f8233007a312c001832f02ae0cdc7a0813b01fa05cc0f08085028a29a201ecc4b014200f4832423380060cbc0d4823f1a9a14440468c63140508ae261832f0f7632142db8bd905620f3431d40ab92a6029c05589fc843329344fc818314d5080631f84e10c760bac645414d8c7e138431d85bf04d104de09b822a827b1f2c455413783f2037c1dc880f026e0804455813d029a21ea100c13d10f60b6444a82cb077e228422a8fe31d123f7474986f70a4217144548ba71d7214143048eef0b6507e606f879d05e604dc44a887b029a0864455414d80ee0ad417a88a90fda1c0445140df914e1e741e28894811f0bcc0128125011e07e42c4866a811f049409080fd01be050c100838f088e0324012831f1c720f442ef8ebb05f62bbc047866909f235ec0e3408f824203241e8838f1c7203f41eb88a3059609341e186090cb20c4c0a68233021a0784047423380ee03f43e5819303c20b14182414d859603f43cb854f03c20532100c0fd0402) (ReplayFast.packedGroup 6 0x228c01f84b90002142478384db009328c40f1811d15da05ec101404185e600040fa83e903a2398a01cc01b030a007e009801b003e0a9c116401f80020a9c25c850b09be425a009c01b0026007c0ab83a3034d007e08d800311460494009801f00362c040238cbb054e0dcc5778317075600e417e84e91de6340425487471a6d00e602382f30002000c451801b030e079c1f4874709d21942009c01b00820494009807115aa4262009c01300360a9c1b9831700820bcc0008003114604941f4808515de13a401c818700d900e600188a30236079a009c01b008204840928001000603f4179838b00921e941568061008e32ec0048013004a0c341c98aa315d208440fa83e902761d1c0e781a51cc60c4403380790d5a1abc01c86d302a20f8c2558ab7095205ac5e7406181fa000402487a5055a01ea024c0fd00360104127813b175e0124030407b803601c602081251a6a4262030c12501fa01ac07a831315de00940538bed15f101260208125160203f402080471a2a07f2020c157054e0cea00dc07d00e213ac03d8041003601240008061140d01f6179801b00f60c5c0248001054e02141f4407b803601241a88447079d018626e836106a20d741c19121192d0126000804905e60fa2024c01b054e021c02484dd0aae0e72024c08700f601f403f801b054e0184024801100020bcc090800302761dc40d5837703d606fc157893f0dad018604380610035021e020807100360d84126807f00f60e7c0ec82e1066e38fa038c0870042021c689801b062e0a9c042833900e1021612684a90aae063a038c08700360214038822905f60c64153829b023a389c179824d14c233241618010810f006c1538085066201c2042c2a7049a13741b084bb09520e0c24681c107a901c607e801b00e201241b1802300060d1424e806902b501c6179801b054e09340d48e0d062a0c5c18c82fb1a26344420682c9035e29846648ec70766446c1bf84a909c6139c19a83391146300c7df8e8705a200040fa87430dea40840e98fc301da083403887a5046201dc04a87b080e302a40388077010a11cc05b8e530dca0852042c8db0c32239a03bc27d00ea0c0437b8bab1ca6201a03ac2bb10e501c6055821880d306e40db835c805312a4731815a803703f400d8ad10051006e00d8069000600a6014801b042d01a65f88783140d006e014901b00d200042878001003501a60148e1f073900be000850e805300a480d82e100d100a607e802900e200bc03a824d0766043c67040758e4a3384170824d0192112a017cce105c205fc1d1839b00023334029800519c201045f88a03035a0c1c65c830b065218a43c082c918560cf2014c04117e2281c03a839b072a131c01882fb02b6398c25484e7060e0bcc77c800117e207d41a59021177e096445190cf073610142018fcb04ea207407c88c9005e00a4756899480eb093403a8077098e3444040cec704d901de020814080eb01045f88e27140d01c625f86e080d30e3c64e404181fa010201fc375007d018e5e88f7d0ee1018615381a880b703f400080de80b30dbc047850e80ab0494137404d86e23622021c199033a07c201ec0010536143a01bc2a706da33ec0934033800207ea00dc003077203f4019801b02220134116827519720c2c5fb8bf11a5e058c70f819703b6087c03a887b01fa0b9c3ce401b8006006c019c2170cbe0204015cd3f0459006e10b812500990066533882514b5003e05180430325000600c800f0a0a0cbc000801b06fa39cc7d1401b801e006c14d82fb00320cbc0928edb052a2f442828a0680370064007850500ee0bcc19780011e2219a43b084c300663b6c4a382ef06f209b4223802b003630f477981c9188e327c2d981e11c8633f4167402b89860de46958e271a220ecc67e401b801e00641978f1109861414019894705de3b6c02c86690c121d84015813b05e6006c05680a3006e00f404e8aef008629dc84c404381460214086403d8c1200ac00c800f0a0a01dc09d82f3003602b4197800103c215e42d98e110c8a340417581db011220a401e880d0e7a202201ec03d0f9622b201ec887050e056201bc00f00320cbc78884c30a0a00cc4a382ef1db6046c33486090056032403b813b05e6006c05680a3062a240c7e1855d006e018443d87cb00d2426201bc03703dd00ce00780190a0a3c4433480010ee20d8c2738c23068a049c0068409140500ae00780771155003e007801900560cbc1d388aa801f00ec00d803d003200ac16983bf065e02341dd80ad057622a400782bb107e210c1f880330e520e345c3403d803200ac16983bf011a04ec4088347102e38cc3bf86a91812200a015c02b00770bcc43d402f85e6220a015c01b115a22a41038db880530aec463401b8002228a00cc01b0b62000400d82ab00321e0c86482168033000445181fd00560cec014800100360aac0128bf9064e130c151811b0242049407c8aed05d208f400c82fc805704ec0158029003616a41698bff05e6016c19d812511be0e4a015c01b05a60cec01482ab0002009419385a905ca0f2a014c001005200ac3348d85067500ae0148217052a0a6c14e80290002006c45182ab17f200ac330802f064e1274272808d02e2281a017c66117f200145ef8a06805743245fc831d09860c9c09d8c2103ce2bb401582571401))) (q (ReplayFast.packedGroup 6 0x2b2023c02518ad010e04580ac80830094225403d800203f40f94021804a09b200ac0070006069c03185b5000203f4056803b0046001c00181a700c600cc19b80090846025c074826b1972281c0dc81b7002a008401e804104be29bc0c18b20808302b451a8a91014a29b2004c02500660be4334866102460474092829b034e018c004825301d20824020811f004d010630284c5140d002607e80010cd20a6c0928661197200242718b97140e06e43e8825e80130d140028d2b140d001e0198365000e002401fc4330026228a004c025000e00cc27e850306e20d9409984ef04d60ee401d82f900461fac32e80090896316c01f86b1004e047c13e807500a21bf4352859b0b3a159c2908e56807f16f432e8127019e04cc27e87eb00120be46e4864501ca039c00c912905d6078c12e816901fa304400c828d17d10026012800101fa049c30482f9089210bc451801903ee047c01f86f5001100fe3fc827d00ea0c1401f8992801306448194007804a03f4000803309fa0dc41b2813304d600ec17c8023023a04640038109020e094c7cc81752242002432c87eb084e112c1c385171ede08bc0f1828304fa07dc0a982611285008607e80250041002600080fd004a00cc1b28f9922420dc427e850304d600ec17c81ff085a07dc08f80f103c6066c0a98d110372062c05d851e800f00ec08c811d00660dc413580231692001c4d18a312066000407e803b05f207dc00c81970eca06d4610825b03d1001e01280fd00020be401984fd0a0601040038009013230840218dc90afa3294132811303d5010e01280fd00021994069801903ee0e2437a811f1bd5010600080fd015a012417c803309fa0dc402080fb0022011c00c81f700861bd408f81e304b630440de81bb146229bc52b828312de14a44b240479a3e1d9437a8018808302b400080fd05f2228c076803309fa0dc409987f9022e0104079804714ad0126056800101fa0be445180ed006613f41b8813301063b540828a570ff2011e0fb811f00ed011617c8026808303f4025403f8002231484a88ca807b000428d85848073007c0078c2300a633341e5401f803e0cea01ac025079d003e01283cf001d00c61718634805b040c077402b80020442014c5b906f5009e00083e8804b0bcc01282cb101d009600088a7015a009c0128ba91081009e16988ac804b0b4c456887b05c2228c76682e308d221a401286f717562e9c72f812d1b9e382c04480ed0ace18243b38771002500967e8817d056e1bd442a40238002229a010cbeb0895007e08d800e8037047400740178056003e00d800f002e050c0fe401780361c4c00f8001001e006c00b88a3009a004e5d2801316f5007e007816501fa003c0008b870256093406d80cc801f03f400d800f0002023c0018783170e2dec11c806e801f006c01280010242049468a8047003e2c041a18c7f001d007e1ca8bf9098e0bec00782050bce3f2a00dc01f030a0d2400d82231461007e00f8a31172e095c5bd8bf10fa1007e00f832d045a000401088a3002636245d240218002143c21983dd0cba0a4200fcb7b003e00145fa401f803e2dec6728fe107360c1c80d401f800203f41f38001045a143c80d82e10412003a00dc6d52036001411f8fe0802b10a45f14013883e2b22007c01b0026003c153801506e600fc0348d62802b003c153824d002600547138080802b0084009400f802603f400d800f044a08b417d8d130276317c04e80e10676350c17d813b01ce03f411280010a1e00f485981cb024d003e009800100360054007803f00d6143c6b18f6513463f9a007c0150026006c6a182fb1a26433c126813b01fa0bcc000826d047e0b4c71c88a30a1e00b418983e1004e182431f86f5001e045200ac01300360054263803105f6350c689839b01ce0b2412c8023005a00a400f8125006a100c6d6401f803e0cea01ac0fd0002000c34185f30a1e13b2016c13b01fa0004088809f06761bd400181250d0602d44518bc505fa080c0c081e680470bcc00081f51cce0ef200fc0010222143c10e8e6302aa207200ac0130036007c00a822d0276071407e80010046000c0928683016a32ec451803503fa307402684cb00ca0bf4101824702ce1b745bd8ac90e2e135200ac01b003e004c07e82f30002005408881a7004604940908cbb008a36f41f48d2b0dde19ac20a8130803f0bcc00cc00103e900561758015034e1a0c0f5401599be07aa009c0010026007c092801909be0054287801d0a15005600f80130032377c09d80fd008e0edc26f812105e60004153805f002a0fa42ab8a5f127e04fa00ac015175d006600f80130036006415380fd01ba00041538111009a0bcc0fa80fd0006228c092813b03d60bac05a8aed05fa05e410140198002010401c84db00b204ec179800107d207d407e8003114604840928049037e06f41ea8385175e046c5df832100aa0c8c17e8019046e029c016404981fa036c1d8403985e600041f480390952155c25c839c808303f428a8723073900e624f84a30706398c2a28d190e460f4a00fc01301fa0bcc000801b049a007c09d803f097200e418c83cf04aa0b4c03084fd2242012432e8645008207d41f482eb20e6398c04280e10362075406880568093004c01c801b003e018489080410036007c12682550092228a030c24d04aa) (q (ReplayFast.packedGroup 5 0xe455800d001e000c00588ad004620a402481dd1081003e166882880070004011800f0006228c239887b1082012403288ad04fe0f24434400f800220a400188a3001e3b34434887b0136406442a400f90520b341e388ac8007000443d882905ae0b3400183c7115a11d4007820b10d1003e0008829059a000c1e388ad08ea065c0e28023013604241758855050a26b415b84f31ece378466b86f70dfa010c304860d0c1615a47b886e308660584049818d0062052c0ca400380020b340118129108202e402488ad1896052443480030a8615540df827f00ae3d84855804a801b0bcc43d81a50089002e1ad88aa801300040338220800f191c000c13b00010016153802f0071000645480010042093402d8b86800300ec00282a7001e046c0038017054e0be400780070036007408c826b07420e6c01580010cca136c0268e631a6e067c01e400187360e841d182a7003600740288329072a016400484df004e087c0004009803a00b40238025095236a469b40078036007c3ac8668800b00ec17c8033000a0d7c1b5836d000e00640e880090cd2047401f4009801219ac14d816e8013196c2da4007806600141b6836b0076008c00380090cd619a401b8ca50b69002614d82fb172e2e7c12f859103122bd2003c03306da0dac1af826b000e0024335866902da00dc28b84270081002617c8f7d023a0a6c1ed80270032013c0de81cd02dd001e019835f05f2228c003811d052a004c01380190cb60ef41c0806100d61912003c03306da0dac33586690ec200dc2da826702ee0ef46234005806600ec17c8023000e002400a8027000a069c092805f00322e5c0088b9f001600340e781b91601004617c80190cd6074400880630dea34ac58040118cd62c44085400b800e2e5c0118b9f001a030c01d82f9004600cc0038027000a069c5cf8b97001a06f40dc8019032e0494005844900e6157406a81cd1601002e01d802305f2001c00a80330012009c00281a70242046c5cf8b97001a06e400c83bd024a19ac3b0805f00ba002c00890b1160213a48538b97001b16445cd400b81ae31e46238bbe800b00ec01182f9000e00540198009004e09ac5f18367184609042738771001600340028053023e00640148123052a0a6c32d84151b9201bc1de80010c8a1394154806b02ba0152014c00b0cd6049c014806d00df30b4020406d877a2efc78580f68003000407e81ea80d700046b6406980020b7a033c2990159019683580ac80c700045e24061800232aa02cc0fd0131015e00090e280ab000407e862880a703f40414025804a33e2028c025080501360128c5a8097295c05640499752) (ReplayFast.packedGroup 1 0x13b101e001c00080030cda008c179887b05ae0aec0348fd11d261bdc45080cb115a001401a802f0011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23166 : (runProg 6 (evenMask 217) (s23166,get4 s23166 0) p23166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h64 h76 h78 h80 h84 h103 h108 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4157 u14 14) u39 39) u78 78) u103 103)
  have u81 := (R (R (R (R Z4158 u14 14) u39 39) u78 78) u103 103)
  have u33 := (R (R (R (R Z4159 u14 14) u39 39) u78 78) u103 103)
  have u97 := (R (R (R (R Z4160 u14 14) u39 39) u78 78) u103 103)
  have u20 := (R (R (R (R (R Z5080 u14 14) u39 39) u78 78) u84 84) u103 103)
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have u88 := (R (R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108) u128 128)
  have good : Claims4 f s23166 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5058 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1281 93),(R (R Z6772 u44 44) u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2157 u44 44),Z2995⟩,⟨⟨(R Z294 u78 78),(R (R Z5144 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u20 Z1422 20),(R (R Z7138 u44 44) u108 108),(R u20 Z1422 20),(R u20 Z1422 20)⟩,(R u109 Z2424 109),(R Z3209 u125 125)⟩,⟨⟨(R u76 Z544 76),Z5433,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7587 u64 64) u128 128),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2666,Z3619⟩,⟨⟨(R u20 Z998 20),Z5656,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z7799 u44 44) u108 108),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,Z2828,Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5090 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1342,(R (R Z6847 u64 64) u128 128),Z1342,Z1342⟩,(R Z2212 u44 44),Z3030⟩,⟨⟨(R Z352 u103 103),(R (R (R (R Z5165 u14 14) u39 39) u78 78) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1468 29),(R (R Z7265 u44 44) u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2508 113),Z3331⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5521,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1756,(R (R Z7629 u64 64) u128 128),Z1756,Z1756⟩,Z2734,Z3691⟩,⟨⟨(R u93 Z1088 93),(R (R Z5717 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1962,(R (R Z7830 u44 44) u108 108),Z1962,Z1962⟩,Z2869,(R (R Z4762 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z5107 u14 14) u39 39) u78 78) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1359,Z6895,Z1359,Z1359⟩,(R u109 Z2314 109),Z3049⟩,⟨⟨(R u80 Z394 80),(R (R Z5187 u14 14) u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1509 29),(R (R Z7378 u44 44) u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2555 113),Z3427⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5588,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7713 u44 44) u108 108),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2768,Z3764⟩,⟨⟨Z1140,(R (R Z5789 u39 39) u103 103),Z1140,Z1140⟩,Z2044,(R u113 Z2939 113),Z4826⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5126 u14 14) u78 78),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1403,(R (R Z7015 u64 64) u128 128),Z1403,Z1403⟩,(R u109 Z2360 109),(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z495,Z5257,Z495,Z495⟩,⟨(R u29 Z1568 29),(R (R Z7530 u64 64) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2612 113),Z3510⟩,⟨⟨Z936,Z5615,Z936,Z936⟩,⟨Z1847,(R (R Z7748 u44 44) u108 108),Z1847,Z1847⟩,Z2784,Z3829⟩,⟨⟨(R u88 Z1231 88),(R (R Z5821 u39 39) u103 103),(R u88 Z1231 88),(R u88 Z1231 88)⟩,Z2076,Z2976,Z4859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5062 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1293 93),Z6800,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2179,Z2999⟩,⟨⟨Z300,(R (R Z5148 u14 14) u78 78),Z300,Z300⟩,⟨(R u20 Z1431 20),(R (R Z7152 u44 44) u108 108),(R u20 Z1431 20),(R u20 Z1431 20)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u76 Z548 76),Z5441,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z7599,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,(R Z2676 u84 84),Z3635⟩,⟨⟨(R u20 Z1005 20),Z5669,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7807 u64 64) u128 128),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R Z2837 u103 103),Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5094 u14 14) u39 39) u78 78) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1347,Z6861,Z1347,Z1347⟩,Z2232,Z3034⟩,⟨⟨Z360,(R (R (R (R Z5169 u14 14) u39 39) u78 78) u103 103),Z360,Z360⟩,⟨(R u93 Z1484 93),(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3339⟩,⟨⟨Z724,(R (R Z5534 u39 39) u103 103),Z724,Z724⟩,⟨(R Z1762 u97 97),(R (R Z7690 u44 44) u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2748,Z3710⟩,⟨⟨(R Z1116 u24 24),(R (R Z5731 u39 39) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1968,(R u88 Z2876 88),(R (R Z4766 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5113 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1376,(R (R Z6958 u64 64) u128 128),Z1376,Z1376⟩,(R u109 Z2322 109),Z3054⟩,⟨⟨(R u88 Z398 88),(R (R Z5191 u14 14) u78 78),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u93 Z1531 93),(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2574,Z3463⟩,⟨⟨(R u20 Z894 20),Z5598,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1819,(R (R (R (R Z7717 u44 44) u64 64) u108 108) u128 128),Z1819,Z1819⟩,Z2772,Z3773⟩,⟨⟨(R u88 Z1175 88),(R (R Z5794 u39 39) u103 103),(R u88 Z1175 88),(R u88 Z1175 88)⟩,Z2048,Z2952,Z4835⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R (R Z5130 u14 14) u39 39) u78 78) u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1407,(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),Z1407,Z1407⟩,Z2382,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨Z505,(R (R Z5277 u39 39) u103 103),Z505,Z505⟩,⟨(R u93 Z1583 93),(R (R Z7546 u44 44) u108 108),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2616 113),Z3531⟩,⟨⟨Z979,Z5623,Z979,Z979⟩,⟨Z1854,(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),Z1854,Z1854⟩,Z2789,Z3860⟩,⟨⟨(R u88 Z1241 88),Z5845,(R u88 Z1241 88),(R u88 Z1241 88)⟩,(R Z2080 u103 103),Z2983,(R (R Z4868 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5066 u14 14) u78 78),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1321,(R (R Z6811 u44 44) u108 108),Z1321,Z1321⟩,(R Z2184 u108 108),Z3006⟩,⟨⟨Z317,(R (R Z5155 u14 14) u78 78),Z317,Z317⟩,⟨(R u76 Z1445 76),(R (R Z7162 u64 64) u128 128),(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u80 Z2470 80),(R Z3263 u125 125)⟩,⟨⟨Z555,Z5457,Z555,Z555⟩,⟨(R Z1735 u33 33),(R (R Z7611 u64 64) u128 128),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R Z2680 u84 84),Z3644⟩,⟨⟨(R (R u20 Z1015 20) u24 24),Z5677,(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨Z1936,(R (R Z7819 u44 44) u108 108),Z1936,Z1936⟩,Z2841,(R (R Z4754 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5099 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1351,(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),Z1351,Z1351⟩,(R Z2238 u108 108),Z3041⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5174 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1490 93),(R (R Z7331 u64 64) u128 128),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2530 49),Z3385⟩,⟨⟨(R u80 Z755 80),Z5555,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1789 u33 33),(R (R Z7704 u64 64) u128 128),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2752,Z3739⟩,⟨⟨(R u88 Z1124 88),Z5737,(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z1973,(R u88 Z2885 88),Z4773⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5117 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1383,Z6984,Z1383,Z1383⟩,(R u45 Z2331 45),(R Z3074 u64 64)⟩,⟨⟨(R u65 Z446 65),Z5234,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1553,Z7495,Z1553,Z1553⟩,(R u49 Z2587 49),Z3493⟩,⟨⟨(R Z908 u17 17),Z5604,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1825,(R (R Z7722 u64 64) u128 128),Z1825,Z1825⟩,Z2776,Z3813⟩,⟨⟨(R u88 Z1181 88),Z5801,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R Z2054 u39 39),Z2961,Z4840⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5135 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1411,(R (R Z7046 u44 44) u108 108),Z1411,Z1411⟩,(R u45 Z2394 45),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z534 u12 12),(R (R Z5289 u39 39) u103 103),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1593 93),Z7554,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2645,Z3589⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5633,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1863,(R (R Z7776 u44 44) u108 108),Z1863,Z1863⟩,Z2805,Z3868⟩,⟨⟨(R u88 (R Z1250 u84 84) 88),Z5866,(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,(R u45 Z2084 45),Z2987,(R (R Z4879 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5071 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1329,Z6831,Z1329,Z1329⟩,(R Z2188 u108 108),Z3018⟩,⟨⟨(R Z348 u103 103),(R (R Z5161 u14 14) u78 78),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1452,(R (R Z7220 u44 44) u108 108),Z1452,Z1452⟩,(R u49 Z2492 49),Z3320⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5477,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1751,(R (R Z7616 u44 44) u108 108),Z1751,Z1751⟩,(R u113 Z2714 113),Z3656⟩,⟨⟨(R u93 Z1076 93),Z5708,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,(R (R Z7823 u44 44) u108 108),Z1948,Z1948⟩,(R (R Z2864 u24 24) u64 64),(R (R Z4758 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5103 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1355,(R (R Z6880 u64 64) u128 128),Z1355,Z1355⟩,(R u45 Z2298 45),Z3045⟩,⟨⟨(R u88 (R u80 Z387 80) 88),(R (R Z5179 u14 14) u78 78),(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨(R u29 Z1502 29),(R (R Z7363 u44 44) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2551 113),Z3413⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5564 u39 39) u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1801,Z7708,Z1801,Z1801⟩,Z2760,Z3760⟩,⟨⟨(R u88 Z1134 88),Z5759,(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2030,(R u113 Z2927 113),Z4810⟩⟩,⟨⟨⟨Z141,(R (R Z5122 u14 14) u78 78),Z141,Z141⟩,⟨Z1395,(R (R Z6994 u44 44) u108 108),Z1395,Z1395⟩,(R u45 Z2337 45),Z3080⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z5245,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1557 29),Z7516,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2602 113),Z3500⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5609 u39 39) u103 103),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1834,(R (R Z7731 u64 64) u128 128),Z1834,Z1834⟩,Z2780,Z3820⟩,⟨⟨Z1193,Z5812,Z1193,Z1193⟩,Z2069,Z2969,(R (R Z4851 u39 39) u103 103)⟩⟩,⟨⟨⟨Z270,(R (R Z5139 u14 14) u78 78),Z270,Z270⟩,⟨(R u20 Z1415 20),Z7120,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u109 Z2411 109),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u76 Z539 76),Z5296,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1606,Z7580,Z1606,Z1606⟩,Z2659,Z3615⟩,⟨⟨(R u20 Z991 20),Z5645,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1868 u108 108),(R (R Z7780 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2817,Z3876⟩,⟨⟨Z1254,Z6729,Z1254,Z1254⟩,(R u109 Z2121 109),Z2991,Z4886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5059 u14 14) u78 78),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1286 93),Z6793,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2170,Z2996⟩,⟨⟨(R Z295 u78 78),(R (R Z5145 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u20 Z1424 20),(R (R Z7145 u44 44) u108 108),(R u20 Z1424 20),(R u20 Z1424 20)⟩,Z2435,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u76 Z545 76),Z5434,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7590 u44 44) u108 108),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,Z2668,Z3620⟩,⟨⟨(R u20 Z999 20),Z5661,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u109 Z1905 109),(R (R Z7800 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2831,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5091 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1343,(R (R Z6849 u44 44) u108 108),Z1343,Z1343⟩,Z2229,Z3031⟩,⟨⟨Z353,(R (R (R (R Z5166 u14 14) u39 39) u78 78) u103 103),Z353,Z353⟩,⟨(R u29 Z1474 29),(R (R Z7272 u44 44) u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2511 113),Z3333⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5523,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R Z1759 u97 97),(R (R Z7631 u64 64) u128 128),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2736,Z3694⟩,⟨⟨(R Z1091 u81 81),Z5720,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1963,(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),Z1963,Z1963⟩,(R u88 Z2870 88),(R (R Z4763 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5108 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1360,(R (R Z6910 u44 44) u108 108),Z1360,Z1360⟩,(R u109 Z2315 109),Z3050⟩,⟨⟨(R u88 Z395 88),(R (R Z5188 u14 14) u78 78),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u93 Z1527 93),(R (R Z7379 u44 44) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2556 113),Z3430⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5589,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1815 u97 97),(R (R Z7714 u44 44) u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2769,Z3765⟩,⟨⟨Z1146,(R (R Z5791 u39 39) u103 103),Z1146,Z1146⟩,Z2045,(R Z2942 u125 125),Z4827⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5127 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1404,(R (R Z7016 u44 44) u108 108),Z1404,Z1404⟩,(R u109 Z2361 109),(R Z3100 u128 128)⟩,⟨⟨(R u76 Z499 76),(R (R Z5260 u39 39) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1569 29),(R (R Z7532 u44 44) u108 108),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2613 113),Z3512⟩,⟨⟨(R u20 Z941 20),Z5616,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1848,(R (R Z7749 u44 44) u108 108),Z1848,Z1848⟩,Z2785,Z3830⟩,⟨⟨(R u88 Z1235 88),(R (R Z5827 u39 39) u103 103),(R u88 Z1235 88),(R u88 Z1235 88)⟩,(R Z2077 u103 103),Z2978,(R (R Z4860 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5063 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1304 u81 81),Z6803,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2180,Z3000⟩,⟨⟨Z302,(R (R (R (R Z5149 u14 14) u39 39) u78 78) u103 103),Z302,Z302⟩,⟨Z1440,(R (R Z7153 u44 44) u108 108),Z1440,Z1440⟩,(R (R Z2459 u16 16) u64 64),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z550,(R (R Z5446 u39 39) u103 103),Z550,Z550⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z7604 u64 64) u128 128),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,(R Z2677 u84 84),Z3637⟩,⟨⟨(R u20 Z1009 20),Z5671,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1924,(R (R Z7814 u64 64) u128 128),Z1924,Z1924⟩,(R Z2838 u103 103),Z3886⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5095 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1348,(R (R Z6862 u64 64) u128 128),Z1348,Z1348⟩,Z2235,Z3035⟩,⟨⟨Z366,(R (R (R (R Z5170 u14 14) u39 39) u78 78) u103 103),Z366,Z366⟩,⟨(R u93 Z1485 93),(R (R Z7291 u64 64) u128 128),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2522,Z3341⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5542,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1763 u97 97),Z7692,(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2749,Z3719⟩,⟨⟨(R Z1117 u24 24),Z5734,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1969,Z2878,(R (R Z4767 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5114 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1380,(R (R Z6964 u44 44) u108 108),Z1380,Z1380⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3056⟩,⟨⟨(R u88 (R u80 Z399 80) 88),(R (R Z5192 u14 14) u78 78),(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨(R u93 Z1533 93),Z7490,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2575,Z3464⟩,⟨⟨(R u20 Z898 20),Z5599,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1821,Z7718,Z1821,Z1821⟩,Z2773,Z3774⟩,⟨⟨(R u88 Z1177 88),(R (R Z5795 u39 39) u103 103),(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z2049,Z2953,Z4836⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5131 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1408,Z7025,Z1408,Z1408⟩,(R u45 Z2383 45),(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R Z510 u78 78),Z5278,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1590 93),(R (R Z7547 u44 44) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2617 113),Z3534⟩,⟨⟨Z980,(R (R Z5628 u39 39) u103 103),Z980,Z980⟩,⟨Z1856,(R (R Z7758 u64 64) u128 128),Z1856,Z1856⟩,Z2792,Z3861⟩,⟨⟨(R u88 Z1242 88),Z5847,(R u88 Z1242 88),(R u88 Z1242 88)⟩,(R Z2081 u103 103),Z2984,Z4872⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5067 u14 14) u78 78),Z35,Z35⟩,⟨Z1322,Z6812,Z1322,Z1322⟩,(R Z2185 u108 108),Z3009⟩,⟨⟨(R Z323 u39 39),(R (R Z5156 u14 14) u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1446,(R (R Z7166 u64 64) u128 128),Z1446,Z1446⟩,(R u80 Z2476 80),Z3317⟩,⟨⟨Z556,Z5460,Z556,Z556⟩,⟨(R Z1737 u33 33),(R (R Z7612 u44 44) u108 108),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u49 Z2682 49),Z3645⟩,⟨⟨(R u29 Z1044 29),Z5679,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1937,(R (R Z7820 u44 44) u108 108),Z1937,Z1937⟩,Z2843,(R (R Z4755 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z5100 u14 14) u78 78),Z87,Z87⟩,⟨Z1352,Z6871,Z1352,Z1352⟩,(R Z2239 u108 108),Z3042⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5175 u14 14) u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),(R (R Z7346 u44 44) u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2532 49),Z3395⟩,⟨⟨(R u80 Z757 80),(R (R Z5561 u39 39) u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z7705 u44 44) u108 108),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z2754,Z3756⟩,⟨⟨(R u88 Z1125 88),Z5750,(R u88 Z1125 88),(R u88 Z1125 88)⟩,Z1974,(R Z2887 u128 128),Z4781⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5118 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1388,(R (R Z6985 u44 44) u108 108),Z1388,Z1388⟩,(R u45 Z2332 45),(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u65 Z447 65),(R (R Z5239 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1554 29),Z7498,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2588 49),Z3495⟩,⟨⟨Z926,Z5605,Z926,Z926⟩,⟨Z1828,Z7723,Z1828,Z1828⟩,Z2777,Z3816⟩,⟨⟨(R u88 Z1182 88),Z5803,(R u88 Z1182 88),(R u88 Z1182 88)⟩,Z2056,Z2962,(R (R Z4841 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R Z5136 u14 14) u78 78),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1412,(R (R Z7061 u44 44) u108 108),Z1412,Z1412⟩,(R u45 Z2395 45),(R Z3183 u61 61)⟩,⟨⟨(R Z535 u12 12),(R (R Z5290 u39 39) u103 103),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1594 93),(R (R Z7556 u64 64) u128 128),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u20 Z2646 20),Z3591⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5634,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1865 u108 108),(R (R Z7777 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2808 u39 39),Z3873⟩,⟨⟨(R u88 Z1251 88),Z5869,(R u88 Z1251 88),(R u88 Z1251 88)⟩,(R u109 Z2110 109),Z2988,(R (R Z4880 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5072 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1335,Z6833,Z1335,Z1335⟩,Z2189,Z3026⟩,⟨⟨(R Z349 u103 103),(R (R Z5162 u14 14) u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u76 Z1455 76),Z7240,(R u76 Z1455 76),(R u76 Z1455 76)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3323⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5489,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1752,(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),Z1752,Z1752⟩,(R u113 Z2719 113),Z3665⟩,⟨⟨(R u93 Z1077 93),(R (R Z5709 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1951,(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),Z1951,Z1951⟩,(R (R Z2865 u24 24) u64 64),(R (R Z4759 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5104 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1356,(R (R Z6882 u64 64) u128 128),Z1356,Z1356⟩,(R u45 Z2303 45),Z3046⟩,⟨⟨(R u88 Z389 88),(R (R Z5180 u14 14) u78 78),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u29 Z1504 29),(R (R Z7370 u44 44) u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2552 113),Z3417⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5565 u39 39) u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1811,Z7709,Z1811,Z1811⟩,Z2762,Z3761⟩,⟨⟨(R u88 Z1135 88),(R (R Z5764 u39 39) u103 103),(R u88 Z1135 88),(R u88 Z1135 88)⟩,Z2041,(R u113 Z2928 113),(R (R Z4818 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5123 u14 14) u78 78),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1400,(R (R Z7002 u44 44) u108 108),Z1400,Z1400⟩,(R u109 Z2356 109),Z3082⟩,⟨⟨(R Z483 u12 12),Z5247,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1565 29),Z7519,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2603 113),Z3503⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5611,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1837,(R (R Z7734 u44 44) u108 108),Z1837,Z1837⟩,Z2781,Z3823⟩,⟨⟨Z1200,Z5813,Z1200,Z1200⟩,Z2070,Z2972,Z4852⟩⟩,⟨⟨⟨Z283,(R (R (R (R Z5140 u14 14) u39 39) u78 78) u103 103),Z283,Z283⟩,⟨Z1417,(R (R Z7121 u44 44) u108 108),Z1417,Z1417⟩,(R u109 Z2412 109),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u76 Z541 76),Z5302,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7581 u44 44) u108 108),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2660,Z3616⟩,⟨⟨(R u20 Z992 20),Z5650,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1869 u108 108),(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2818,Z3877⟩,⟨⟨(R u29 Z1255 29),Z6737,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2122 109),Z2992,Z4887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5060 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1287 93),Z6795,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2171,Z2997⟩,⟨⟨(R Z297 u78 78),(R (R Z5146 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1426,Z7150,Z1426,Z1426⟩,(R (R Z2456 u44 44) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u76 Z546 76),(R (R Z5435 u39 39) u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z7591,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2671,Z3632⟩,⟨⟨(R u20 Z1003 20),Z5666,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u109 Z1906 109),(R (R Z7801 u44 44) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2834 u103 103),Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5092 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1344,(R (R Z6855 u64 64) u128 128),Z1344,Z1344⟩,Z2230,Z3032⟩,⟨⟨Z354,(R (R (R (R Z5167 u14 14) u39 39) u78 78) u103 103),Z354,Z354⟩,⟨(R u29 Z1477 29),(R (R Z7273 u44 44) u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2512 113),Z3335⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5524 u39 39) u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R Z1760 u97 97),(R (R Z7632 u64 64) u128 128),(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2742,Z3696⟩,⟨⟨Z1095,Z5721,Z1095,Z1095⟩,⟨Z1966,(R (R (R (R Z7832 u44 44) u64 64) u108 108) u128 128),Z1966,Z1966⟩,Z2872,(R (R Z4764 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5111 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1368,(R (R Z6925 u44 44) u108 108),Z1368,Z1368⟩,(R u109 Z2318 109),Z3051⟩,⟨⟨(R u88 (R u80 Z396 80) 88),(R (R Z5189 u14 14) u78 78),(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨(R u93 Z1528 93),(R (R Z7380 u44 44) u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2557 113),Z3460⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5590 u39 39) u103 103),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7715 u44 44) u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2770,Z3767⟩,⟨⟨Z1148,(R (R Z5792 u39 39) u103 103),Z1148,Z1148⟩,Z2046,Z2946,(R (R Z4830 u39 39) u103 103)⟩⟩,⟨⟨⟨Z194,(R (R Z5128 u14 14) u78 78),Z194,Z194⟩,⟨Z1405,(R (R Z7017 u44 44) u108 108),Z1405,Z1405⟩,(R u109 Z2363 109),(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u76 Z500 76),Z5265,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1580 93),(R (R Z7538 u64 64) u128 128),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2614 113),Z3521⟩,⟨⟨(R u20 Z945 20),(R (R Z5617 u39 39) u103 103),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1850,(R (R Z7751 u44 44) u108 108),Z1850,Z1850⟩,Z2786,Z3847⟩,⟨⟨(R u88 Z1236 88),(R (R Z5835 u39 39) u103 103),(R u88 Z1236 88),(R u88 Z1236 88)⟩,(R Z2078 u103 103),Z2979,Z4864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5064 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1307,(R (R Z6805 u64 64) u128 128),Z1307,Z1307⟩,Z2182,Z3004⟩,⟨⟨Z308,(R (R Z5153 u14 14) u78 78),Z308,Z308⟩,⟨(R u76 Z1442 76),(R (R Z7156 u44 44) u108 108),(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z551,Z5451,Z551,Z551⟩,⟨Z1712,(R (R Z7605 u44 44) u108 108),Z1712,Z1712⟩,(R Z2678 u84 84),Z3639⟩,⟨⟨(R (R u20 Z1011 20) u24 24),(R (R Z5672 u39 39) u103 103),(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1925,(R (R Z7816 u64 64) u128 128),Z1925,Z1925⟩,(R Z2839 u103 103),(R (R Z4751 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5096 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1349,(R (R Z6863 u44 44) u108 108),Z1349,Z1349⟩,(R Z2236 u108 108),Z3037⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R (R Z5171 u14 14) u39 39) u78 78) u103 103),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1486 93),(R (R Z7313 u44 44) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2527 49),Z3372⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5543 u39 39) u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1765,(R (R Z7696 u64 64) u128 128),Z1765,Z1765⟩,Z2750,Z3733⟩,⟨⟨(R Z1119 u24 24),Z5735,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1971,(R u88 Z2879 88),Z4771⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5115 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1381,Z6969,Z1381,Z1381⟩,Z2329,Z3061⟩,⟨⟨(R u1 Z408 1),Z5213,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1535 93),Z7492,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2578 49),Z3465⟩,⟨⟨Z900,(R (R Z5600 u39 39) u103 103),Z900,Z900⟩,⟨Z1822,Z7719,Z1822,Z1822⟩,Z2774,Z3810⟩,⟨⟨(R u88 Z1179 88),Z5798,(R u88 Z1179 88),(R u88 Z1179 88)⟩,Z2050,Z2958,Z4838⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5132 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1409,(R (R Z7026 u64 64) u128 128),Z1409,Z1409⟩,(R u45 Z2385 45),Z3158⟩,⟨⟨Z512,(R (R Z5287 u39 39) u103 103),Z512,Z512⟩,⟨(R u93 Z1591 93),(R (R Z7550 u44 44) u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2626,Z3564⟩,⟨⟨Z981,(R (R Z5629 u39 39) u103 103),Z981,Z981⟩,⟨Z1857,(R (R Z7769 u44 44) u108 108),Z1857,Z1857⟩,Z2796,Z3864⟩,⟨⟨(R u88 Z1243 88),Z5848,(R u88 Z1243 88),(R u88 Z1243 88)⟩,Z2082,Z2985,Z4873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5069 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1323,Z6815,Z1323,Z1323⟩,(R Z2186 u108 108),Z3011⟩,⟨⟨Z340,(R (R (R (R Z5157 u14 14) u39 39) u78 78) u103 103),Z340,Z340⟩,⟨(R u76 Z1449 76),(R (R Z7181 u44 44) u108 108),(R u76 Z1449 76),(R u76 Z1449 76)⟩,(R (R Z2482 u108 108) u128 128),Z3318⟩,⟨⟨Z557,Z5469,Z557,Z557⟩,⟨Z1749,(R (R Z7613 u44 44) u108 108),Z1749,Z1749⟩,(R u113 Z2708 113),Z3647⟩,⟨⟨(R Z1065 u17 17),(R (R Z5684 u39 39) u103 103),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1940,(R (R Z7821 u44 44) u108 108),Z1940,Z1940⟩,Z2846,(R (R Z4756 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z5101 u14 14) u78 78),Z88,Z88⟩,⟨Z1353,(R (R Z6873 u64 64) u128 128),Z1353,Z1353⟩,(R Z2240 u108 108),Z3043⟩,⟨⟨Z380,(R (R Z5176 u14 14) u78 78),Z380,Z380⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7355 u44 44) u108 108),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2549 113),Z3397⟩,⟨⟨(R Z776 u77 77),(R (R Z5562 u39 39) u103 103),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1799,Z7706,Z1799,Z1799⟩,Z2757,Z3758⟩,⟨⟨(R u88 Z1132 88),Z5752,(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z1975,(R u49 Z2895 49),Z4782⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z5119 u14 14) u39 39) u78 78) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1390,Z6987,Z1390,Z1390⟩,(R u45 Z2334 45),(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R u65 Z452 65),Z5240,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1555 29),(R (R Z7500 u64 64) u128 128),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2589 49),Z3496⟩,⟨⟨Z927,Z5606,Z927,Z927⟩,⟨Z1830,(R (R Z7726 u64 64) u128 128),Z1830,Z1830⟩,Z2778,Z3817⟩,⟨⟨(R u88 Z1184 88),Z5809,(R u88 Z1184 88),(R u88 Z1184 88)⟩,Z2067,Z2964,Z4842⟩⟩,⟨⟨⟨Z247,(R (R Z5137 u14 14) u78 78),Z247,Z247⟩,⟨Z1413,(R (R Z7100 u44 44) u108 108),Z1413,Z1413⟩,(R u45 Z2398 45),Z3201⟩,⟨⟨(R Z536 u12 12),(R (R Z5291 u39 39) u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1595 93),(R (R Z7560 u64 64) u128 128),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u20 Z2647 20),Z3613⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z5636,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1866 u108 108),(R (R Z7778 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2810 u39 39),Z3874⟩,⟨⟨(R u88 (R Z1252 u84 84) 88),Z6720,(R u88 (R Z1252 u84 84) 88),(R u88 (R Z1252 u84 84) 88)⟩,(R u109 Z2115 109),Z2989,(R (R Z4881 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5088 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1337,(R (R Z6838 u64 64) u128 128),Z1337,Z1337⟩,Z2205,Z3028⟩,⟨⟨(R Z350 u103 103),(R (R Z5163 u14 14) u78 78),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u76 Z1458 76),(R (R Z7241 u44 44) u108 108),(R u76 Z1458 76),(R u76 Z1458 76)⟩,(R u113 Z2506 113),Z3325⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5490,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1753,Z7620,Z1753,Z1753⟩,(R u113 Z2720 113),Z3668⟩,⟨⟨(R u93 Z1082 93),Z5713,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1956,(R (R Z7828 u44 44) u108 108),Z1956,Z1956⟩,(R (R Z2866 u24 24) u64 64),(R (R (R (R Z4760 u14 14) u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5105 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1357,Z6887,Z1357,Z1357⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3047⟩,⟨⟨(R u80 Z390 80),(R (R Z5181 u14 14) u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1505 29),(R (R Z7376 u64 64) u128 128),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2553 113),Z3422⟩,⟨⟨(R u80 Z813 80),Z5569,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7711 u64 64) u128 128),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2763,Z3762⟩,⟨⟨(R u88 Z1136 88),(R (R Z5767 u39 39) u103 103),(R u88 Z1136 88),(R u88 Z1136 88)⟩,Z2042,(R u113 Z2933 113),Z4823⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5124 u14 14) u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1401,(R (R Z7009 u44 44) u108 108),Z1401,Z1401⟩,(R u109 Z2357 109),Z3087⟩,⟨⟨(R u76 Z488 76),(R (R Z5250 u39 39) u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1566 29),(R (R Z7521 u64 64) u128 128),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2604 113),Z3505⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5613,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1844 u44 44),(R (R Z7741 u44 44) u108 108),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z2782,Z3826⟩,⟨⟨(R u88 Z1229 88),(R (R Z5819 u39 39) u103 103),(R u88 Z1229 88),(R u88 Z1229 88)⟩,Z2072,Z2973,Z4856⟩⟩,⟨⟨⟨Z289,(R (R Z5141 u14 14) u78 78),Z289,Z289⟩,⟨(R u20 Z1418 20),(R (R Z7127 u64 64) u128 128),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u109 Z2420 109),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u76 Z542 76),Z5310,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R Z1628 u24 24) u64 64),Z7582,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2662,Z3617⟩,⟨⟨(R u20 Z993 20),Z5653,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1870 u108 108),(R (R Z7797 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2820,Z3878⟩,⟨⟨(R u29 Z1260 29),Z6746,(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R Z2133 u97 97),Z2993,Z4896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5061 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1292 93),(R (R Z6799 u44 44) u108 108),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2172,Z2998⟩,⟨⟨(R Z299 u78 78),(R (R Z5147 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u20 Z1428 20),(R (R Z7151 u64 64) u128 128),(R u20 Z1428 20),(R u20 Z1428 20)⟩,(R (R Z2457 u16 16) u44 44),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u76 Z547 76),Z5436,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z7598 u44 44) u108 108),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,Z2675,Z3633⟩,⟨⟨(R u20 Z1004 20),Z5668,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u109 Z1917 109),(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z2836 u103 103),Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5093 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1346,(R (R Z6856 u44 44) u108 108),Z1346,Z1346⟩,Z2231,Z3033⟩,⟨⟨Z357,(R (R (R (R Z5168 u14 14) u39 39) u78 78) u103 103),Z357,Z357⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7274 u44 44) u108 108),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2515 113),Z3337⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z5531,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1761 u97 97),Z7689,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2743,Z3708⟩,⟨⟨Z1114,(R (R Z5730 u39 39) u103 103),Z1114,Z1114⟩,Z1967,(R u88 Z2873 88),(R (R Z4765 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5112 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1369,(R (R Z6952 u44 44) u108 108),Z1369,Z1369⟩,(R u109 Z2319 109),Z3052⟩,⟨⟨(R u80 Z397 80),(R (R Z5190 u14 14) u78 78),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1530 93),(R (R Z7381 u44 44) u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2558 113),Z3462⟩,⟨⟨Z883,Z5591,Z883,Z883⟩,⟨Z1818,(R (R Z7716 u44 44) u108 108),Z1818,Z1818⟩,Z2771,Z3769⟩,⟨⟨Z1167,(R (R Z5793 u39 39) u103 103),Z1167,Z1167⟩,Z2047,Z2950,Z4831⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5129 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1406,(R (R Z7020 u44 44) u108 108),Z1406,Z1406⟩,(R Z2381 u78 78),(R Z3102 u108 108)⟩,⟨⟨(R u76 Z501 76),Z5267,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1581 93),(R (R Z7545 u64 64) u128 128),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2615 113),Z3528⟩,⟨⟨(R Z962 u17 17),Z5621,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1851,(R (R Z7752 u44 44) u108 108),Z1851,Z1851⟩,Z2787,Z3854⟩,⟨⟨(R u88 Z1237 88),Z5844,(R u88 Z1237 88),(R u88 Z1237 88)⟩,(R Z2079 u103 103),Z2982,Z4865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5065 u14 14) u39 39) u78 78) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1316,Z6807,Z1316,Z1316⟩,(R Z2183 u108 108),Z3005⟩,⟨⟨Z314,(R (R Z5154 u14 14) u78 78),Z314,Z314⟩,⟨Z1443,(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),Z1443,Z1443⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z554,Z5455,Z554,Z554⟩,⟨Z1723,Z7606,Z1723,Z1723⟩,(R Z2679 u84 84),Z3642⟩,⟨⟨(R (R u20 Z1012 20) u24 24),Z5676,(R (R u20 Z1012 20) u24 24),(R (R u20 Z1012 20) u24 24)⟩,⟨Z1934,(R (R Z7818 u44 44) u108 108),Z1934,Z1934⟩,Z2840,(R (R Z4753 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5098 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1350,(R (R Z6867 u44 44) u108 108),Z1350,Z1350⟩,(R Z2237 u108 108),Z3038⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5172 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1489 93),(R (R Z7325 u44 44) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2528 49),Z3378⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5548,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7698 u44 44) u108 108),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z2751,Z3735⟩,⟨⟨(R u88 Z1122 88),Z5736,(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z1972,(R u88 Z2882 88),Z4772⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5116 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1382,Z6982,Z1382,Z1382⟩,(R u45 Z2330 45),Z3067⟩,⟨⟨(R u65 Z441 65),Z5233,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1552 u78 78),(R (R Z7494 u44 44) u108 108),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u49 Z2586 49),Z3488⟩,⟨⟨Z901,Z5601,Z901,Z901⟩,⟨Z1824,Z7720,Z1824,Z1824⟩,Z2775,Z3811⟩,⟨⟨(R u88 Z1180 88),Z5800,(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R Z2051 u39 39),Z2959,Z4839⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5134 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1410,(R (R Z7030 u64 64) u128 128),Z1410,Z1410⟩,(R u45 Z2386 45),(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z531,(R (R Z5288 u39 39) u103 103),Z531,Z531⟩,⟨(R u93 Z1592 93),(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2628,Z3575⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z5630 u39 39) u103 103),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1860,(R (R Z7775 u64 64) u128 128),Z1860,Z1860⟩,Z2802,Z3866⟩,⟨⟨(R u88 (R Z1248 u84 84) 88),Z5852,(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,Z2083,Z2986,Z4875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5070 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1327,(R (R Z6817 u64 64) u128 128),Z1327,Z1327⟩,Z2187,Z3016⟩,⟨⟨Z343,(R (R Z5158 u14 14) u78 78),Z343,Z343⟩,⟨(R u76 Z1451 76),(R (R Z7208 u44 44) u108 108),(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u49 Z2491 49),Z3319⟩,⟨⟨Z564,Z5476,Z564,Z564⟩,⟨Z1750,(R (R Z7614 u44 44) u108 108),Z1750,Z1750⟩,(R u113 Z2713 113),Z3649⟩,⟨⟨(R u93 Z1070 93),Z5705,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),Z1943,Z1943⟩,Z2852,(R (R Z4757 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5102 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1354,(R (R Z6877 u64 64) u128 128),Z1354,Z1354⟩,(R u45 Z2297 45),Z3044⟩,⟨⟨(R u88 Z385 88),(R (R Z5177 u14 14) u78 78),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u29 Z1501 29),Z7356,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2550 113),Z3399⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z5563 u39 39) u103 103),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1800,Z7707,Z1800,Z1800⟩,Z2758,Z3759⟩,⟨⟨(R u88 Z1133 88),Z5757,(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z1976,(R u113 Z2921 113),(R (R Z4805 u39 39) u103 103)⟩⟩,⟨⟨⟨Z139,(R (R Z5120 u14 14) u78 78),Z139,Z139⟩,⟨Z1393,(R (R Z6991 u64 64) u128 128),Z1393,Z1393⟩,(R u45 Z2335 45),(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R Z455 u77 77),Z5244,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1556 29),(R (R Z7515 u44 44) u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2591 49),Z3498⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5608,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1831,(R (R Z7729 u64 64) u128 128),Z1831,Z1831⟩,Z2779,Z3818⟩,⟨⟨Z1190,Z5811,Z1190,Z1190⟩,Z2068,Z2965,Z4846⟩⟩,⟨⟨⟨Z263,(R (R Z5138 u14 14) u78 78),Z263,Z263⟩,⟨Z1414,Z7101,Z1414,Z1414⟩,(R u109 Z2409 109),Z3202⟩,⟨⟨(R Z537 u12 12),Z5295,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1604,(R (R Z7565 u64 64) u128 128),Z1604,Z1604⟩,(R u20 Z2648 20),Z3614⟩,⟨⟨(R Z988 u81 81),Z5644,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1867,(R (R Z7779 u44 44) u108 108),Z1867,Z1867⟩,Z2815,Z3875⟩,⟨⟨(R u88 (R Z1253 u84 84) 88),(R (R Z6724 u44 44) u108 108),(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,(R u109 Z2116 109),Z2990,(R (R Z4882 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z5089 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1341,(R (R Z6841 u44 44) u108 108),Z1341,Z1341⟩,Z2209,Z3029⟩,⟨⟨(R Z351 u103 103),(R (R Z5164 u14 14) u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1461 u84 84),(R (R Z7250 u44 44) u108 108),(R Z1461 u84 84),(R Z1461 u84 84)⟩,(R u113 Z2507 113),Z3328⟩,⟨⟨(R u76 Z599 76),Z5518,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1755,(R (R Z7622 u64 64) u128 128),Z1755,Z1755⟩,(R Z2731 u125 125),Z3679⟩,⟨⟨(R u93 Z1083 93),Z5714,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1957,(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),Z1957,Z1957⟩,Z2867,(R (R Z4761 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5106 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1358,Z6890,Z1358,Z1358⟩,(R u109 Z2313 109),Z3048⟩,⟨⟨(R u88 Z391 88),(R (R Z5182 u14 14) u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u29 Z1507 29),(R (R Z7377 u44 44) u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2554 113),Z3424⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5571,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7712 u44 44) u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2764,Z3763⟩,⟨⟨(R u88 Z1137 88),Z5778,(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2043,(R u113 Z2934 113),Z4824⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5125 u14 14) u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1402,Z7014,Z1402,Z1402⟩,(R u109 Z2358 109),Z3093⟩,⟨⟨(R u76 Z489 76),Z5255,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1567 29),(R (R Z7524 u44 44) u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2605 113),Z3506⟩,⟨⟨(R Z934 u81 81),Z5614,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1845,(R (R Z7747 u64 64) u128 128),Z1845,Z1845⟩,Z2783,Z3827⟩,⟨⟨(R u88 Z1230 88),(R (R Z5820 u39 39) u103 103),(R u88 Z1230 88),(R u88 Z1230 88)⟩,Z2073,Z2975,Z4858⟩⟩,⟨⟨⟨Z292,(R (R Z5142 u14 14) u78 78),Z292,Z292⟩,⟨Z1420,(R (R Z7130 u44 44) u108 108),Z1420,Z1420⟩,(R u109 Z2421 109),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u76 Z543 76),Z5432,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R (R Z1629 u16 16) u64 64),Z7585,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2665,Z3618⟩,⟨⟨(R u20 Z997 20),Z5654,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1871,(R (R Z7798 u44 44) u108 108),Z1871,Z1871⟩,Z2822,Z3879⟩,⟨⟨(R u29 Z1261 29),(R (R Z6757 u44 44) u108 108),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2156,Z2994,Z4901⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23166 ok23166)
