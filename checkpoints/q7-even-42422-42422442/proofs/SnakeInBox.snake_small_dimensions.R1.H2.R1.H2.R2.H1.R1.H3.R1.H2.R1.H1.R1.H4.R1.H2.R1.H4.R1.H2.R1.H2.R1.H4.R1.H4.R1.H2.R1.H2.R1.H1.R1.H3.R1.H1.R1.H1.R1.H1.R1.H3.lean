import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37573 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 134153572876356) (lf 57349)) (node (lf 84122707067016) (lf 9371909843336049639448) (lf 84122707067016) (lf 84122707067016)) (node (lf 9076653869361651826838) (lf 2080894) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523604055) (lf 1108013062084804712) (lf 8523604055) (lf 8523604055))) (node (node (lf 84122371432581) (lf 3293509) (lf 7674674293757002055728) (lf 84122371432581)) (node (lf 3288653833) (lf 9371729702649489375262) (lf 3288653833) (lf 3288653833)) (node (lf 4362592287) (lf 1071941932861472780) (lf 4362592287) (lf 4362592287)) (node (lf 6912794663) (lf 7305703361494888349704) (lf 6912794663) (lf 6912794663))) (node (node (lf 783705509597364358) (lf 5829855753602429288464) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524510375) (lf 117659287601196) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638077577) (lf 1098963531296833558) (lf 15638077577) (lf 15638077577)) (node (lf 1144046262788374702) (lf 8707908114877520871436) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 86321931657349) (lf 7822338300747308433424) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282388627) (lf 105565330604086) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 1130537658029604902) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975260727) (lf 8707754996888236507156) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1409359877) (lf 3277079) (lf 135255768875116) (lf 1409359877)) (node (lf 103914386137229) (lf 7527046286976412385308) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288719513) (lf 1130484879457419272) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709958095056) (lf 78074452492296) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 24740957921293) (lf 3359067) (lf 8560226100085774745656) (lf 24740957921293)) (node (lf 3154485291) (lf 7822338308443889827870) (lf 3154485291) (lf 3154485291)) (node (lf 17114325167) (lf 1130511268139532302) (lf 17114325167) (lf 17114325167)) (node (lf 1908967) (lf 8781713103371979554824) (lf 1908967) (lf 1908967))) (node (node (lf 10035389090457605750796) (lf 85771570872336) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8781505959783715651726) (lf 8855256906177794457646) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 16845930564) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722695729) (lf 91268994875406) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1237015) (lf 6346382606463792283672) (lf 1237015) (lf 1237015)) (node (lf 134702591025331) (lf 9371909859828724056118) (lf 134702591025331) (lf 134702591025331)) (node (lf 999917328870719638) (lf 1130534360165761072) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310421719) (lf 8560027923010472411158) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13221601413) (lf 3457321) (lf 8560081973902582349860) (lf 13221601413)) (node (lf 8191210140077751713934) (lf 100066027552796) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548467) (lf 936833943771676680) (lf 1548467) (lf 1548467)) (node (lf 1990887) (lf 7674521149379438624776) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787525) (lf 3228009) (lf 112709673787525) (lf 112709673787525)) (node (lf 90673421184014633310388236) (lf 7084333445201925619756) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 106115490054320) (lf 1130494775867523092) (lf 106115490054320) (lf 106115490054320)) (node (lf 110016382146554406048989228) (lf 8707538819708075819020) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 936845489248256136) (lf 94567664025616) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7583703085) (lf 131953073193006) (lf 7583703085) (lf 7583703085)) (node (lf 53331750395921) (lf 1269888) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057660081) (lf 7305703364793423233038) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118207768879239) (lf 6715398552731947221016) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002839869819446395028) (lf 9371900858127027437632) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 1130534360702631992) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 114360215797796) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 7674638259462424887334) (lf 10134560903)) (node (lf 1026919682631049348) (lf 139648446742556) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4362575925) (lf 1130484879725854732) (lf 4362575925) (lf 4362575925)) (node (lf 16443613413) (lf 6493992579054663139336) (lf 16443613413) (lf 16443613413))) (node (node (lf 17043571204103) (lf 3211639) (lf 17043571204103) (lf 17043571204103)) (node (lf 8707655931444491223180) (lf 7822239236948668891180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 179227241136199) (lf 137998642446356) (lf 179227241136199) (lf 179227241136199)) (node (lf 1957999) (lf 9076536751577721241612) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 7822230214356251344912) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030833297) (lf 7896071253637961613364) (lf 132503030833297) (lf 132503030833297)) (node (lf 16309199059) (lf 90170356400164) (lf 16309199059) (lf 16309199059)) (node (lf 16577880243) (lf 101165002326036) (lf 16577880243) (lf 16577880243))) (node (node (lf 13745439023113) (lf 105563317338136) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730988573316399126) (lf 117661435084876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321741) (lf 1107993270875504708) (lf 6510321741) (lf 6510321741)) (node (lf 70926084087873) (lf 101166881374256) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 155655) (lf 3178765) (lf 130855172161606) (lf 155655)) (node (lf 101165338624136) (lf 6346391615862070296604) (lf 101165338624136) (lf 101165338624136)) (node (lf 3825655861) (lf 139652204838996) (lf 3825655861) (lf 3825655861)) (node (lf 17114603743) (lf 1108016360619688046) (lf 17114603743) (lf 17114603743))) (node (node (lf 684626317392527492) (lf 3227975) (lf 8560181059691454447664) (lf 684626317392527492)) (node (lf 7046750217) (lf 98966650126366) (lf 7046750217) (lf 7046750217)) (node (lf 8523341879) (lf 1130538755796418572) (lf 8523341879) (lf 8523341879)) (node (lf 15638257831) (lf 9076590792574226530312) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187857) (lf 7822104113566684741648) (lf 1187857) (lf 1187857)) (node (lf 105015240155279) (lf 8855392013067104190508) (lf 105015240155279) (lf 105015240155279)) (node (lf 127556637982856) (lf 11006148635) (lf 127556637982856) (lf 127556637982856)) (node (lf 62129856946281) (lf 5534689832924518449166) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108257235077) (lf 116557896908816) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638579237) (lf 112162400469046) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 137999850405926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798700558169410289718) (lf 91269531746326) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 135256305746036) (lf 2483134469)) (node (lf 990895282651873420) (lf 9371720694350722990108) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526453) (lf 738675560167014408) (lf 12953526453) (lf 12953526453)) (node (lf 15101313232) (lf 6789041405042750504968) (lf 15101313232) (lf 15101313232))) (node (node (lf 42333143932933) (lf 3375457) (lf 1062963869859545168) (lf 42333143932933)) (node (lf 15772000427) (lf 117658348077086) (lf 15772000427) (lf 15772000427)) (node (lf 11806208975238779568176) (lf 1044920335231418382) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1974505) (lf 5534662810227242549260) (lf 1974505) (lf 1974505))) (node (node (lf 97316511015053) (lf 6641539514444890226704) (lf 97316511015053) (lf 97316511015053)) (node (lf 3288719405) (lf 7822284274044454305838) (lf 3288719405) (lf 3288719405)) (node (lf 114912724033677) (lf 13959913552) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454063665) (lf 127552879132686) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47830836387863) (lf 85772107743256) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916265447589) (lf 112163071557696) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 1130538758212337712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372058511608756486326) (lf 6789194535126662774806) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 7231862348606289805445) (lf 3408175) (lf 7305739405685070168100) (lf 7231862348606289805445)) (node (lf 29140078338053) (lf 105563585773596) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564851) (lf 1130533257969762312) (lf 1564851) (lf 1564851)) (node (lf 7852597349) (lf 96766150443016) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049477) (lf 3244397) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 95669054717996) (lf 97318390292621) (lf 97318390292621)) (node (lf 1459212463857246212) (lf 1130504671472320532) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 132507057873069) (lf 96766418878476) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 9371720687753653223440) (lf 10134659219) (lf 10134659219)) (node (lf 4362477585) (lf 116559910174766) (lf 4362477585) (lf 4362477585)) (node (lf 1513271052884082704) (lf 747687708499165220) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 8892402629997261095088) (lf 8560117990604973473806) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118209782145171) (lf 95667712540696) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772796967) (lf 8855446067257749012544) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827027) (lf 101165472677944) (lf 1827027) (lf 1827027)) (node (lf 70927023792239) (lf 134151425392676) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 7231952430489609371686) (lf 11208351879)) (node (lf 100617059360903) (lf 131951865233436) (lf 100617059360903) (lf 100617059360903)) (node (lf 4094074909) (lf 747682759690207244) (lf 4094074909) (lf 4094074909)) (node (lf 16443547813) (lf 8707601867903835865096) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961376916589078724614) (lf 3449251) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1433647) (lf 105564659515436) (lf 1433647) (lf 1433647)) (node (lf 15503909063) (lf 1130494776001740822) (lf 15503909063) (lf 15503909063)) (node (lf 13503521126143666995246) (lf 7674638245168773726220) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 46732801187861) (lf 7527091316375616405520) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080961229026328720) (lf 112162266251316) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1089988771796639890) (lf 1130504672680280102) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 64328208916533) (lf 135249863294996) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1677910025) (lf 112160387203096) (lf 1677910025) (lf 1677910025)) (node (lf 105015777091735) (lf 139651667968076) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241755165) (lf 1130533262130511942) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 127555160834096) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3244303) (lf 129756331606096) (lf 1138821)) (node (lf 1302683) (lf 7526983236581629083676) (lf 1302683) (lf 1302683)) (node (lf 3825655833) (lf 139652339056726) (lf 3825655833) (lf 3825655833)) (node (lf 17114587295) (lf 5239505895649074839560) (lf 17114587295) (lf 17114587295))) (node (node (lf 9597722763) (lf 3457357) (lf 9003056039848619868208) (lf 9597722763)) (node (lf 3825508361) (lf 8855256897381701435422) (lf 3825508361) (lf 3825508361)) (node (lf 12953575607) (lf 1130485979371716622) (lf 12953575607) (lf 12953575607)) (node (lf 16577781959) (lf 8560117987306438590472) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175854089) (lf 5829873768000938803216) (lf 26939175854089) (lf 26939175854089)) (node (lf 131403384971431) (lf 9372026947921477763116) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980235) (lf 16845684774) (lf 13758980235) (lf 13758980235)) (node (lf 70926084202601) (lf 8781316789903305113614) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 117110136348821) (lf 1179664) (lf 117110136348821) (lf 117110136348821)) (node (lf 64325255864341) (lf 117659958689846) (lf 64325255864341) (lf 64325255864341)) (node (lf 7986667591) (lf 1130511270421233712) (lf 7986667591) (lf 7986667591)) (node (lf 16577880279) (lf 127553416003606) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630814725) (lf 3408159) (lf 6789149506826970382372) (lf 4630814725)) (node (lf 10551960982613777399830) (lf 7822203199355556839452) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516157) (lf 792718755695558664) (lf 516157) (lf 516157)) (node (lf 942181) (lf 5534689829625983565832) (lf 942181) (lf 942181))) (node (node (lf 86321394720907) (lf 3514795) (lf 86321394720907) (lf 86321394720907)) (node (lf 1417261) (lf 7896161313535881281566) (lf 1417261) (lf 1417261)) (node (lf 11806492703664705568816) (lf 1107970730014720014) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15906726091) (lf 5534689831825006821388) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316510998665) (lf 8855148803294062952464) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362477615) (lf 112161863598126) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132676) (lf 15838961772) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192107241) (lf 9530507278) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84023517546404981246148614) (lf 86871619387416) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 116561118134336) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510256153) (lf 1130511270958104632) (lf 6510256153) (lf 6510256153)) (node (lf 16443580601) (lf 7674674279463350894614) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2617319431) (lf 3375413) (lf 9002839860469435924516) (lf 2617319431)) (node (lf 99517413499013) (lf 7822338307344378200092) (lf 99517413499013) (lf 99517413499013)) (node (lf 1466539) (lf 1130537656016338952) (lf 1466539) (lf 1466539)) (node (lf 7315693637) (lf 114358336749576) (lf 7315693637) (lf 7315693637))) (node (node (lf 6346382602072256233604) (lf 3285391) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 7527082324569524437036) (lf 130304007577765) (lf 130304007577765)) (node (lf 15369609413) (lf 936833944576983060) (lf 15369609413) (lf 15369609413)) (node (lf 132507057627309) (lf 130851279847436) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161207443) (lf 7822203192758487072784) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 131953073193006) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027432081) (lf 891802896575283236) (lf 14027432081) (lf 14027432081)) (node (lf 1990771) (lf 8781713106670514438158) (lf 1990771) (lf 1990771))) (node (node (lf 118209782145159) (lf 98966247473176) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424767508503) (lf 116561923440716) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728715) (lf 936856485035114564) (lf 1728715) (lf 1728715)) (node (lf 1148555360443678942) (lf 101166210285606) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 8707691956389057855526) (lf 13356032135)) (node (lf 126455515504774) (lf 7527046288075924013086) (lf 126455515504774) (lf 126455515504774)) (node (lf 12953559197) (lf 828747552983023628) (lf 12953559197) (lf 12953559197)) (node (lf 7449944167) (lf 6789149491433807593480) (lf 7449944167) (lf 7449944167))) (node (node (lf 96216999387275) (lf 3359103) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026184060943) (lf 9371810775139363586092) (lf 61026184060943) (lf 61026184060943)) (node (lf 15637995717) (lf 1130504671606538262) (lf 15637995717) (lf 15637995717)) (node (lf 140203907735783) (lf 7231952416195958210572) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83418980840614172431630340) (lf 9371765723749927010320) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 131953475846196) (lf 1466419) (lf 1466419)) (node (lf 7852433429) (lf 1130512369261789222) (lf 7852433429) (lf 7852433429)) (node (lf 1675403389523623988) (lf 8707601874500905631764) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 3825410069) (lf 131951596797976) (lf 3825410069) (lf 3825410069)) (node (lf 100617327796375) (lf 139652204838996) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 1107994370387132486) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 108863999754296) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3178773) (lf 13959692368) (lf 1204363)) (node (lf 10478164980977407000588) (lf 86871887822876) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362543129) (lf 698134917183275016) (lf 4362543129) (lf 4362543129)) (node (lf 8657838175) (lf 6493884492663606050824) (lf 8657838175) (lf 8657838175))) (node (node (lf 7453250302387237781643) (lf 3195219) (lf 7305793459875714990136) (lf 7453250302387237781643)) (node (lf 7046897713) (lf 105563719991326) (lf 7046897713) (lf 7046897713)) (node (lf 12819292335) (lf 1130494775464869902) (lf 12819292335) (lf 12819292335)) (node (lf 1908841) (lf 8560226073697495678984) (lf 1908841) (lf 1908841))) (node (node (lf 44531361882121) (lf 7084252365015470014480) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384938639) (lf 7527091332868290822190) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388921869) (lf 16845766704) (lf 44535388921869) (lf 44535388921869)) (node (lf 70926084202545) (lf 7305586271203111387150) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7822230220957885309074) (lf 9371900831738748370960) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568025198314593337364) (lf 8855392018564662329398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164807) (lf 1044931880975925296) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783927) (lf 10067378198) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 8707610890496253411364) (lf 11074084997)) (node (lf 855771350710796430) (lf 98966515908636) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516139) (lf 882790748243132424) (lf 516139) (lf 516139)) (node (lf 1892581) (lf 666607520231620616) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093899) (lf 3309923) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926672416781) (lf 117658348077086) (lf 59926672416781) (lf 59926672416781)) (node (lf 869299194305118384) (lf 10403086356) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1941613) (lf 6493929530858903093260) (lf 1941613) (lf 1941613))) (node (node (lf 792713258540826760) (lf 6641602564839673528336) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 62126769446959) (lf 112161863598126) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854107422429315212) (lf 16375832692) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192074417) (lf 6789149494732342476814) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 87421443301511) (lf 94568200896536) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702322458773) (lf 1572928) (lf 134702322458773) (lf 134702322458773)) (node (lf 189122443116568) (lf 1044936279022436408) (lf 189122443116568) (lf 189122443116568)) (node (lf 135256306679992) (lf 96768029491236) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 4764852231) (lf 3408183) (lf 8707908128071660404772) (lf 4764852231)) (node (lf 98967590576260) (lf 116558702215196) (lf 98967590576260) (lf 98967590576260)) (node (lf 2056363) (lf 137997837139976) (lf 2056363) (lf 2056363)) (node (lf 15906709733) (lf 134149546344456) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304812884133) (lf 9371756731943835041836) (lf 130304812884133) (lf 130304812884133)) (node (lf 125908377247941) (lf 1130534358286712852) (lf 125908377247941) (lf 125908377247941)) (node (lf 8855504637150434525356) (lf 8560027917512914272268) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 15944596496403) (lf 6715425569931664982032) (lf 15944596496403) (lf 15944596496403)) (node (lf 132504104607919) (lf 7527091336166825705524) (lf 132504104607919) (lf 132504104607919)) (node (lf 16174948497) (lf 1062939680268189732) (lf 16174948497) (lf 16174948497)) (node (lf 16577896691) (lf 7674521155976508391444) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026202252887867526) (lf 100065759117336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 139651667968076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1663131) (lf 1071964473856475204) (lf 1663131) (lf 1663131)) (node (lf 9408965512754617893054) (lf 129753513033766) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9739988966106397196292) (lf 3178821) (lf 8560226090190170095654) (lf 9739988966106397196292)) (node (lf 3825524773) (lf 7084333437505344225310) (lf 3825524773) (lf 3825524773)) (node (lf 864795044384964764) (lf 936833944040112140) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7986864231) (lf 8707610875103090622472) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938911371) (lf 3473791) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122169894) (lf 8855355984270085161004) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15637995657) (lf 1044920335768289302) (lf 15637995657) (lf 15637995657)) (node (lf 140203773452463) (lf 8560181039900245147660) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108257235091) (lf 8855301925681393827856) (lf 117108257235091) (lf 117108257235091)) (node (lf 11289920813158069854226) (lf 117659824472116) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 134704470319253) (lf 1130533259983028262) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443547829) (lf 6789194534027151147028) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715094462613) (lf 8265096191712208519192) (lf 101715094462613) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 139652339056726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 1130533264412213352) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 135252279214136) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90117) (lf 3227913) (lf 135253084520516) (lf 90117)) (node (lf 101165338640532) (lf 131951596797976) (lf 101165338640532) (lf 101165338640532)) (node (lf 9076653868811560468630) (lf 8855401042256591503444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054815) (lf 1130537662727225452) (lf 6376054815) (lf 6376054815))) (node (node (lf 9731907717) (lf 3342661) (lf 8560118009296671146032) (lf 9731907717)) (node (lf 7046832167) (lf 7084360459103108497438) (lf 7046832167) (lf 7046832167)) (node (lf 8523358271) (lf 1098963530625744908) (lf 8523358271) (lf 8523358271)) (node (lf 16040927463) (lf 7674638242969750470664) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206245908618) (lf 6641512492847125954576) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 105015240155303) (lf 131952938975276) (lf 105015240155303) (lf 105015240155303)) (node (lf 127557309087940) (lf 1130537656955863062) (lf 127557309087940) (lf 127557309087940)) (node (lf 1144046262788341934) (lf 8781695091172493295628) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 99516339658901) (lf 8855355968876922372112) (lf 99516339658901) (lf 99516339658901)) (node (lf 16308953267) (lf 7822284278442500816950) (lf 16308953267) (lf 16308953267)) (node (lf 990909030104334484) (lf 1107976778201088038) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975031351) (lf 8781541973183208931348) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2483101701) (lf 3424537) (lf 15838740588) (lf 2483101701)) (node (lf 846763051944411276) (lf 94568469331996) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526455) (lf 698140414741495816) (lf 12953526455) (lf 12953526455)) (node (lf 123709958095056) (lf 6051171642093026263048) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 42333143965709) (lf 3391835) (lf 8707800052675719594040) (lf 42333143965709)) (node (lf 7181017131) (lf 8855355976573503766558) (lf 7181017131) (lf 7181017131)) (node (lf 17114325151) (lf 891797947900542990) (lf 17114325151) (lf 17114325151)) (node (lf 16175145189) (lf 1062924287440945160) (lf 16175145189) (lf 16175145189))) (node (node (lf 10035389090457605750792) (lf 9371648630159615164432) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8781505959783715618958) (lf 100067235512366) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947084) (lf 13288824902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 70926084186193) (lf 101164599672846) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 17044108140563) (lf 6420169582758764707864) (lf 17044108140563) (lf 17044108140563)) (node (lf 99517816152213) (lf 131953610063926) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951382) (lf 1098975076504469552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805995245751) (lf 8707601875600417259542) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11074183301) (lf 3375405) (lf 8707655926492527198244) (lf 11074183301)) (node (lf 1351717) (lf 7822239228152575868956) (lf 1351717) (lf 1351717)) (node (lf 1548459) (lf 1130517864806744072) (lf 1548459) (lf 1548459)) (node (lf 1990891) (lf 675614719486377992) (lf 1990891) (lf 1990891))) (node (node (lf 95118293082253) (lf 3309929) (lf 95118293082253) (lf 95118293082253)) (node (lf 90673421238059478307651596) (lf 95669054717996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1613893) (lf 792718756500865044) (lf 1613893) (lf 1613893)) (node (lf 13429734148749316948012) (lf 8781325796003048243212) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 936845489248239752) (lf 7822194185559232315408) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 35737416605713) (lf 1425454) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843418129) (lf 1048699) (lf 62127843418129) (lf 62127843418129)) (node (lf 132506789224625) (lf 7674638246268285353998) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118209782161559) (lf 7527055291976643887128) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857884217955877012) (lf 8855401031261475225664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 1130537659237564472) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 127554355527716) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11208302727) (lf 3473723) (lf 8560081975002093977638) (lf 11208302727)) (node (lf 1368103) (lf 8855392004271011168284) (lf 1368103) (lf 1368103)) (node (lf 4362575917) (lf 698140415009931276) (lf 4362575917) (lf 4362575917)) (node (lf 15906676933) (lf 6789140484234552836104) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 3252619) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707709976289488486540) (lf 100067101294636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 179226167271430) (lf 10403102742) (lf 179226167271430) (lf 179226167271430)) (node (lf 69826572574767) (lf 6789149493632830849036) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801155093) (lf 98965710602256) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607889) (lf 105565196386356) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 792724804284579878) (lf 14295916691) (lf 14295916691)) (node (lf 16309182643) (lf 107762072190996) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759301653) (lf 8855301930079440338968) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107957927) (lf 8855446073854818779212) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 138001863671876) (lf 6510321693) (lf 6510321693)) (node (lf 3162371) (lf 107763951239216) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155659) (lf 3195149) (lf 135253218738246) (lf 155659)) (node (lf 237595) (lf 6420178592157042720796) (lf 237595) (lf 237595)) (node (lf 31339772813337) (lf 8855446079352376918102) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101321375) (lf 1130538762373087342) (lf 15101321375) (lf 15101321375))) (node (node (lf 1138699) (lf 3260743) (lf 9076689893756261417008) (lf 1138699)) (node (lf 3825606693) (lf 9371756724247253647390) (lf 3825606693) (lf 3825606693)) (node (lf 4228243487) (lf 85221547442188) (lf 4228243487) (lf 4228243487)) (node (lf 16577847527) (lf 792708309798223880) (lf 16577847527) (lf 16577847527))) (node (node (lf 9346855575561) (lf 7895891089861657165840) (lf 9346855575561) (lf 9346855575561)) (node (lf 131404458762415) (lf 116559775957036) (lf 131404458762415) (lf 131404458762415)) (node (lf 127557309087880) (lf 11007123492) (lf 127557309087880) (lf 127557309087880)) (node (lf 70926084202605) (lf 81373390077966) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 117110136316053) (lf 117657408552976) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579221) (lf 7822338321638029361206) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653250196) (lf 828759098861748272) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13798732086115580952630) (lf 101165136543766) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 4630618117) (lf 3473693) (lf 16375611508) (lf 4630618117)) (node (lf 8117414155484147122316) (lf 6641611578635998052380) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12416622745) (lf 747672307484549128) (lf 12416622745) (lf 12416622745)) (node (lf 15101296848) (lf 7674485120582419595272) (lf 15101296848) (lf 15101296848))) (node (node (lf 42334217805837) (lf 3408225) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452171) (lf 131951999451166) (lf 11745452171) (lf 11745452171)) (node (lf 96718788228421268288241712) (lf 1071941932995690510) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925227) (lf 78074720927756) (lf 1925227) (lf 1925227))) (node (node (lf 97316511015049) (lf 7084261372214724771856) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737416622125) (lf 8855301942174068244526) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323533) (lf 16846028880) (lf 130306155323533) (lf 130306155323533)) (node (lf 70926083956785) (lf 129751902421006) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 47832447000599) (lf 86871619387416) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447573) (lf 7822338327135587500096) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510272597) (lf 96767426166832) (lf 6510272597) (lf 6510272597)) (node (lf 16577896681) (lf 7305703369191469744150) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1105927) (lf 3457327) (lf 8560118002699601379364) (lf 1105927)) (node (lf 55528894341157) (lf 7822284264148849655836) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564843) (lf 1071941932593037320) (lf 1564843) (lf 1564843)) (node (lf 7047258181) (lf 101164197019656) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093893) (lf 3309933) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739125925) (lf 9371729710346070769708) (lf 130303739125925) (lf 130303739125925)) (node (lf 1459221259950268420) (lf 882790749048438804) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 130307900154029) (lf 101164465455116) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 7084333429808762830864) (lf 12013707411) (lf 12013707411)) (node (lf 7583834161) (lf 8855401021365870575662) (lf 7583834161) (lf 7583834161)) (node (lf 1513271053890756624) (lf 792723704772952100) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1085498367919390896) (lf 9076689875064563744782) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 100615985488007) (lf 9371729699350954491928) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424767508531) (lf 123158187999296) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827019) (lf 138001058365496) (lf 1827019) (lf 1827019)) (node (lf 115457138711704186634616894) (lf 135250937036836) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 7305739406784581795878) (lf 13355835527)) (node (lf 127005875364007) (lf 9372026939125384740892) (lf 127005875364007) (lf 127005875364007)) (node (lf 4094009373) (lf 1130494775330652172) (lf 4094009373) (lf 4094009373)) (node (lf 15369543845) (lf 9002749773083725561864) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961448974183116652550) (lf 3187075) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026184060971) (lf 7822284272944942678060) (lf 61026184060971) (lf 61026184060971)) (node (lf 14430036103) (lf 792718756635082774) (lf 14430036103) (lf 14430036103)) (node (lf 13503584176538450182190) (lf 8560081960708442816524) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 46732801122309) (lf 100065222246416) (lf 46732801122309) (lf 46732801122309)) (node (lf 8855301943827497320592) (lf 9371864822732938641460) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1744981) (lf 882796796832153638) (lf 1744981) (lf 1744981)) (node (lf 1675403390463279188) (lf 9933160468) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 3825410071) (lf 112160387203096) (lf 3825410071) (lf 3825410071)) (node (lf 101717107859607) (lf 117661971955796) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 1071965573368102982) (lf 15101305045) (lf 15101305045)) (node (lf 3227907) (lf 130853695766576) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 130855843250256) (lf 1204357)) (node (lf 1269907) (lf 86871887822876) (lf 1269907) (lf 1269907)) (node (lf 4362543157) (lf 131956428636256) (lf 4362543157) (lf 4362543157)) (node (lf 1144037465621446814) (lf 5534653800828964536328) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 13624254603) (lf 3178833) (lf 9076843016143592292400) (lf 13624254603)) (node (lf 7046897701) (lf 100066161770526) (lf 7046897701) (lf 7046897701)) (node (lf 12953575599) (lf 10403037198) (lf 12953575599) (lf 12953575599)) (node (lf 16577781927) (lf 8707691939896383438856) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898505) (lf 6420169578360718196752) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384971407) (lf 139649520484396) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772246155) (lf 11811553307) (lf 15772246155) (lf 15772246155)) (node (lf 62129856913489) (lf 82472901722126) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136283269) (lf 139647641436176) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987297813) (lf 131953610063926) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839052823) (lf 891809493645049904) (lf 5839052823) (lf 5839052823)) (node (lf 16577880247) (lf 129752439291926) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 78582687194285503361908741) (lf 3440927) (lf 7231871364596804927524) (lf 78582687194285503361908741)) (node (lf 10551960982613777399822) (lf 8855220867485170778140) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499763) (lf 1130500272620437512) (lf 499763) (lf 499763)) (node (lf 942183) (lf 81372987424776) (lf 942183) (lf 942183))) (node (node (lf 95117487743115) (lf 3539297) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055131661) (lf 8855392005370522796062) (lf 26941055131661) (lf 26941055131661)) (node (lf 11806492703664571351088) (lf 85221681659918) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 16040943819) (lf 81373255860236) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697043081) (lf 86871082516496) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288719377) (lf 7822338317239982850094) (lf 3288719377) (lf 3288719377)) (node (lf 8117504253868195217548) (lf 16846258284) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192107217) (lf 6125057700878335901710) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 87421443301523) (lf 6420241640352802766872) (lf 87421443301523) (lf 87421443301523)) (node (lf 103915996881045) (lf 117660629778496) (lf 103915996881045) (lf 103915996881045)) (node (lf 189122443133012) (lf 891813891691561016) (lf 189122443133012) (lf 189122443133012)) (node (lf 16510779624) (lf 8560117995003019984918) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 4764803079) (lf 3391797) (lf 9076626836764408348708) (lf 4764803079)) (node (lf 125906229502117) (lf 8855355975473992138780) (lf 125906229502117) (lf 125906229502117)) (node (lf 1466523) (lf 1107970729612066824) (lf 1466523) (lf 1466523)) (node (lf 7852564549) (lf 127552476479496) (lf 7852564549) (lf 7852564549))) (node (node (lf 7526974222789667537028) (lf 3309935) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511117) (lf 98967589650476) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758931077) (lf 1044920335634071572) (lf 13758931077) (lf 13758931077)) (node (lf 130307497500845) (lf 135249326424076) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161436819) (lf 8855220860888101011472) (lf 14161436819) (lf 14161436819)) (node (lf 97318524526737) (lf 9372026949020989390894) (lf 97318524526737) (lf 97318524526737)) (node (lf 132505178579089) (lf 1130512369127571492) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986913395) (lf 82473304375316) (lf 7986913395) (lf 7986913395))) (node (node (lf 6715326495144419672198) (lf 7822230218754297856024) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633258007) (lf 117661435084876) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056403) (lf 1044942876092203076) (lf 2056403) (lf 2056403)) (node (lf 1148555360443678910) (lf 108862791794726) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 9002839861568947552294) (lf 7305658333200028598407)) (node (lf 126456052375686) (lf 94568603549726) (lf 126456052375686) (lf 126456052375686)) (node (lf 12685058221) (lf 882790748511567884) (lf 12685058221) (lf 12685058221)) (node (lf 7986815079) (lf 7231871349203642138632) (lf 7986815079) (lf 7986815079))) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049810447) (lf 112161729380396) (lf 61026049810447) (lf 61026049810447)) (node (lf 13356277897) (lf 882790749182656534) (lf 13356277897) (lf 13356277897)) (node (lf 132507192058031) (lf 7674674273965792755724) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 83418980840616371656237060) (lf 7527136352371890192400) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3691421747) (lf 1474612) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 936839992360697894) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 9002749779680795328532) (lf 16443662549) (lf 16443662549))) (node (node (lf 3825410057) (lf 1245208) (lf 3825410057) (lf 3825410057)) (node (lf 135801968418967) (lf 123159664394326) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832803997) (lf 1130538759688732742) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 114361557975096) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 80273610948740) (lf 3195157) (lf 130857453863016) (lf 80273610948740)) (node (lf 10478164998020038606868) (lf 9371657643955939688476) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115288719541) (lf 1130480481410842632) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321745) (lf 6789032397843495747592) (lf 6510321745) (lf 6510321745))) (node (node (lf 1155085) (lf 3211609) (lf 7674728341350577111096) (lf 1155085)) (node (lf 7046832137) (lf 8855301933377975222302) (lf 7046832137) (lf 7046832137)) (node (lf 12819292319) (lf 792718756098211854) (lf 12819292319) (lf 12819292319)) (node (lf 1621357445551800420) (lf 8707908112678497615880) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 44533509398541) (lf 85771570872336) (lf 44533509398541) (lf 44533509398541)) (node (lf 7010555477762724118670) (lf 100067235512366) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162629) (lf 12349300792) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856716849) (lf 8781325797102559870990) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230218758660702340) (lf 131951059927056) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593222676) (lf 116560447045686) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804653068487) (lf 1130531061630828592) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 6125057705276382412822) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 9002758795676143108132) (lf 13221568645)) (node (lf 999886538786652302) (lf 98966515908636) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 417835) (lf 1130511267736879112) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 82472499068936) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835723) (lf 3342691) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926403915789) (lf 131951999451166) (lf 59926403915789) (lf 59926403915789)) (node (lf 106115624304824) (lf 16845537300) (lf 106115624304824) (lf 106115624304824)) (node (lf 62129722466349) (lf 6789077436038792790028) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 936828446616682632) (lf 6715389541134645952528) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 62125695688721) (lf 9371864819434403758126) (lf 62125695688721) (lf 62125695688721)) (node (lf 8707854109071898083468) (lf 16510050422) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507191877809) (lf 8560036925811680657422) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615985504407) (lf 7822194189957278826520) (lf 100615985504407) (lf 100615985504407)) (node (lf 6936804533563976614036) (lf 139650862661696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778315) (lf 1130531062167699512) (lf 778315) (lf 778315)) (node (lf 16510681272) (lf 101166076067876) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 1044925282094219300) (lf 4764917767)) (node (lf 125356406571173) (lf 117658213859356) (lf 125356406571173) (lf 125356406571173)) (node (lf 2056347) (lf 698136016963354636) (lf 2056347) (lf 2056347)) (node (lf 16443580645) (lf 135249057988616) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980976582788) (lf 3195253) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130303739076749) (lf 7084369473998944649260) (lf 130303739076749) (lf 130303739076749)) (node (lf 117111747289221) (lf 1098963531162615828) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080994218401956012) (lf 8707601870102859120652) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 29139004465171) (lf 7084360451406527102992) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030849681) (lf 100067638165556) (lf 132503030849681) (lf 132503030849681)) (node (lf 1080987069898653840) (lf 1071946881670430756) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16443662547) (lf 675621316556144660) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551489900678) (lf 7822239225953552613400) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407855638) (lf 8855392030659290234956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956932425629850) (lf 1130534361507938372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70927023743073) (lf 130853024677926) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 84122371432583) (lf 3195205) (lf 8707908129171172032550) (lf 84122371432583)) (node (lf 2617548809) (lf 95668115193886) (lf 2617548809) (lf 2617548809)) (node (lf 1564735) (lf 1044920335097200652) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 9002758780282980319240) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911367) (lf 3506559) (lf 96217938911367) (lf 96217938911367)) (node (lf 91277957880799342247591950) (lf 112161729380396) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15638077637) (lf 1130533258909286422) (lf 15638077637) (lf 15638077637)) (node (lf 1144046262788374758) (lf 8707754992490189996044) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 99516339626131) (lf 105562780467216) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 131953475846196) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206597) (lf 1071947981182058534) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443416757) (lf 7305703368091958116372) (lf 16443416757) (lf 16443416757))) (node (node (lf 101715094462601) (lf 8855392002071987912728) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 1835104) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 1071984265065775208) (lf 6510338135) (lf 6510338135)) (node (lf 3514795) (lf 12349079608) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 13154385988) (lf 155653)) (node (lf 828746454143238280) (lf 9372026936926361485336) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515577) (lf 117661971955796) (lf 1515577) (lf 1515577)) (node (lf 8523603999) (lf 1099009161364930670) (lf 8523603999) (lf 8523603999))) (node (node (lf 10268778629) (lf 3162439) (lf 8707691961886615994416) (lf 10268778629)) (node (lf 3825524745) (lf 98966650126366) (lf 3825524745) (lf 3825524745)) (node (lf 4228309039) (lf 1130537656284774412) (lf 4228309039) (lf 4228309039)) (node (lf 16577798375) (lf 8560081958509419560968) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206245908614) (lf 6715299469142098378768) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 97318524477583) (lf 1409068) (lf 97318524477583) (lf 97318524477583)) (node (lf 114362498449544) (lf 1107970730551590934) (lf 114362498449544) (lf 114362498449544)) (node (lf 1144045712696983726) (lf 1044912087954685964) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525703317) (lf 112159850332176) (lf 117108525703317) (lf 117108525703317)) (node (lf 1089971177462849682) (lf 105565330604086) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1098999269653364884) (lf 1130538757541249062) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798732086116386390102) (lf 8707800032884510294036) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 135255903092846) (lf 4630585349)) (node (lf 990878240020267148) (lf 8855211860285916020764) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12416639129) (lf 10402988040) (lf 12416639129) (lf 12416639129)) (node (lf 15101313244) (lf 6124958618387998687240) (lf 15101313244) (lf 15101313244))) (node (node (lf 42334217707533) (lf 3490139) (lf 8707908139066776682552) (lf 42334217707533)) (node (lf 11745468587) (lf 112160789856286) (lf 11745468587) (lf 11745468587)) (node (lf 1581121) (lf 1130512367651176462) (lf 1581121) (lf 1581121)) (node (lf 16175145189) (lf 1071931486695702536) (lf 16175145189) (lf 16175145189))) (node (node (lf 10035389090457605734408) (lf 6346391609265000529936) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8781505959233624260750) (lf 9371765740242601426990) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 13288562758) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722499121) (lf 107761669537806) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 17044108140551) (lf 6715317487938654404632) (lf 17044108140551) (lf 17044108140551)) (node (lf 134702322573477) (lf 9372026953419035902006) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108003719927611542) (lf 1130537658700693552) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310323415) (lf 6789149499130388987926) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13221666949) (lf 3457325) (lf 792723702961012772) (lf 13221666949)) (node (lf 3557138469) (lf 100066027552796) (lf 3557138469) (lf 3557138469)) (node (lf 1548443) (lf 1044920334828765192) (lf 1548443) (lf 1548443)) (node (lf 133056612319460) (lf 90169080578056) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 112710479126669) (lf 3178861) (lf 112710479126669) (lf 112710479126669)) (node (lf 90673421238059478307602444) (lf 7822203208151649861676) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 55530505150469) (lf 1130500273425743892) (lf 55530505150469) (lf 55530505150469)) (node (lf 13429734148748914294828) (lf 9076473701182937939980) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 1204243) (lf 8855211853688846254096) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 139649654702126) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192721) (lf 2056320) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367919587536) (lf 8560081961807954444302) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 100615985488019) (lf 95667712540696) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424645268) (lf 117660629778496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056413) (lf 1107986673805738040) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 129753378816036) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13355786375) (lf 3506491) (lf 8707655927592038826022) (lf 13355786375)) (node (lf 3691372583) (lf 116558702215196) (lf 3691372583) (lf 3691372583)) (node (lf 4362575901) (lf 10403020812) (lf 4362575901) (lf 4362575901)) (node (lf 15906676901) (lf 7231862342004387381256) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603750411) (lf 3277175) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709974640019669132) (lf 9371765739143089799212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 179227241013254) (lf 738675561106538518) (lf 179227241013254) (lf 179227241013254)) (node (lf 69826438324271) (lf 747674512547692556) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29139004465157) (lf 9371756716550672252944) (lf 29139004465157) (lf 29139004465157)) (node (lf 864788446912544912) (lf 112162266251316) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16309215443) (lf 1130500274633703462) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 114359142055956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910037) (lf 105563317338136) (lf 1677910037) (lf 1677910037)) (node (lf 101717107957911) (lf 131955086458956) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820749) (lf 1044943975603830854) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 108863462883376) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1161938600137375748) (lf 3244301) (lf 13288603718) (lf 1161938600137375748)) (node (lf 253979) (lf 6715326497336932417564) (lf 253979) (lf 253979)) (node (lf 4362543159) (lf 9371954913417183887446) (lf 4362543159) (lf 4362543159)) (node (lf 17114587351) (lf 134150821511284) (lf 17114587351) (lf 17114587351))) (node (node (lf 1006739467) (lf 3293511) (lf 8560226095687728234544) (lf 1006739467)) (node (lf 3288637449) (lf 7527091324072197799966) (lf 3288637449) (lf 3288637449)) (node (lf 8523341871) (lf 698139315632504846) (lf 8523341871) (lf 8523341871)) (node (lf 16040911047) (lf 7231952413996934955016) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854093) (lf 83572547584016) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403519221903) (lf 117659287601196) (lf 131403519221903) (lf 131403519221903)) (node (lf 127557309071496) (lf 11006861348) (lf 127557309071496) (lf 127557309071496)) (node (lf 62129856946257) (lf 6493920524759159963662) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516339626117) (lf 123154966773776) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638464533) (lf 112162400469046) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1130504673351368752) (lf 1761367) (lf 1761367)) (node (lf 113039213249465437307715638) (lf 108861718052886) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 16509829238) (lf 2483200005)) (node (lf 1302559) (lf 7527055294175667142684) (lf 1302559) (lf 1302559)) (node (lf 12953526425) (lf 747682759421771784) (lf 12953526425) (lf 12953526425)) (node (lf 843877) (lf 8559928836122088685576) (lf 843877) (lf 843877))) (node (node (lf 81000833945388945089052676) (lf 3473761) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15772016811) (lf 1294366) (lf 15772016811) (lf 15772016811)) (node (lf 11806492703664705601592) (lf 1130534357884059662) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449976939) (lf 6493893502061884063756) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059465) (lf 86871082516496) (lf 114908697059465) (lf 114908697059465)) (node (lf 26941189365777) (lf 105564793733166) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306960629957) (lf 15570526312) (lf 130306960629957) (lf 130306960629957)) (node (lf 111225898279995991998988336) (lf 130851414065166) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 30238650327059) (lf 7822131139562495524888) (lf 30238650327059) (lf 30238650327059)) (node (lf 101716973625493) (lf 8855355995265201438784) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167513) (lf 138000521494576) (lf 5839167513) (lf 5839167513)) (node (lf 16577896633) (lf 8560081966206000955414) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1006706695) (lf 3506479) (lf 8707691955289546227748) (lf 1006706695)) (node (lf 55528894275589) (lf 105563585773596) (lf 55528894275589) (lf 55528894275589)) (node (lf 1564827) (lf 1130534357481406472) (lf 1564827) (lf 1564827)) (node (lf 7047258149) (lf 107761266884616) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835717) (lf 3162479) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511141) (lf 6715425585324827770924) (lf 103915728511141) (lf 103915728511141)) (node (lf 1459221260487139332) (lf 891797948303196180) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 132507057823949) (lf 114358605185036) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161191059) (lf 7527055287578597376016) (lf 14161191059) (lf 14161191059)) (node (lf 7583703057) (lf 117659421818926) (lf 7583703057) (lf 7583703057)) (node (lf 15101206733) (lf 828752501791981604) (lf 15101206733) (lf 15101206733)) (node (lf 1085498367650955440) (lf 8707908115977032499214) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 118208171532423) (lf 7084360455804573614104) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772698647) (lf 131954281152576) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056415) (lf 891820488761327684) (lf 2056415) (lf 2056415)) (node (lf 115457138711704186097745982) (lf 11006902308) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 7674674288259443916838) (lf 11208417415)) (node (lf 100067236438150) (lf 139648446742556) (lf 100067236438150) (lf 100067236438150)) (node (lf 12953559221) (lf 792718755963994124) (lf 12953559221) (lf 12953559221)) (node (lf 9003074085041038983332) (lf 738665114269679624) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961448981879765196806) (lf 3219847) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 26941189316623) (lf 7896071249239915102252) (lf 26941189316623) (lf 26941189316623)) (node (lf 126458200121478) (lf 1130500273559961622) (lf 126458200121478) (lf 126458200121478)) (node (lf 140203907735787) (lf 8707655913298387664908) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83418980732527781374738436) (lf 7822239221555506102288) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080969475564880016) (lf 116560312827956) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 7852433477) (lf 1130511269750145062) (lf 7852433477) (lf 7852433477)) (node (lf 1675403390463148084) (lf 6789140490831622602772) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 31337759285257) (lf 116558433779736) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802102669479) (lf 131955623329876) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305037) (lf 1130534361642156102) (lf 15101305037) (lf 15101305037)) (node (lf 3260675) (lf 135251742343216) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138823) (lf 3408145) (lf 134154378182736) (lf 1138823)) (node (lf 1269899) (lf 7822131141761518780444) (lf 1269899) (lf 1269899)) (node (lf 35737953542169) (lf 139653010145376) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843297) (lf 76974940848136) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 3211601) (lf 1044931879163985968) (lf 11476787339)) (node (lf 7046733833) (lf 9371765731446508404766) (lf 7046733833) (lf 7046733833)) (node (lf 12953575583) (lf 738675560569667598) (lf 12953575583) (lf 12953575583)) (node (lf 15503777959) (lf 9002839845076273135624) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398543) (lf 6641530507245635469328) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015105872015) (lf 98967723868206) (lf 105015105872015) (lf 105015105872015)) (node (lf 128656552321162) (lf 11812429872) (lf 128656552321162) (lf 128656552321162)) (node (lf 62129856913457) (lf 6493929531958414721038) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6641530511650192507012) (lf 8855391997673941401616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93089501971846011145191444) (lf 1490998) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7986667543) (lf 1130512369932877872) (lf 7986667543) (lf 7986667543)) (node (lf 17114783975) (lf 130851950936086) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 7305658340891777351716) (lf 9463472261)) (node (lf 86441664369572064459407374) (lf 95667980976156) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499755) (lf 828747552714588168) (lf 499755) (lf 499755)) (node (lf 942187) (lf 6493920521460625080328) (lf 942187) (lf 942187))) (node (node (lf 112709673787531) (lf 3162467) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941055082509) (lf 116558836432926) (lf 26941055082509) (lf 26941055082509)) (node (lf 106115691389105) (lf 698140415546802196) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040943787) (lf 7674512144379207122956) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559501) (lf 9371657637358869921808) (lf 114910844559501) (lf 114910844559501)) (node (lf 7583703087) (lf 7896125293534955274286) (lf 7583703087) (lf 7583703087)) (node (lf 8707800064226900869260) (lf 15973179502) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192107185) (lf 6789140487533087719438) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 100615582834835) (lf 6641602569237720039448) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702859460773) (lf 123158187999296) (lf 134702859460773) (lf 134702859460773)) (node (lf 189121772027928) (lf 1130512370469748792) (lf 189121772027928) (lf 189121772027928)) (node (lf 135256306679992) (lf 8781478923887937257494) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1543626759) (lf 3424565) (lf 828752499980042276) (lf 1543626759)) (node (lf 125905692565637) (lf 112160655638556) (lf 125905692565637) (lf 125905692565637)) (node (lf 2056371) (lf 1130538755527983112) (lf 2056371) (lf 2056371)) (node (lf 7852564517) (lf 129751499767816) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046280383705464964) (lf 3375473) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 8855247897879028072492) (lf 130304007577741) (lf 130304007577741)) (node (lf 15369674949) (lf 1130533258775068692) (lf 15369674949) (lf 15369674949)) (node (lf 1080994218402152652) (lf 9396289548) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7748434236364146507923) (lf 95667175669776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 139649654702126) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079633) (lf 1044925283906158628) (lf 16175079633) (lf 16175079633)) (node (lf 7986896979) (lf 6493929535256949604372) (lf 7986896979) (lf 7986896979))) (node (node (lf 7895918115861830975622) (lf 98966247473176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633159703) (lf 131955086458956) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728667) (lf 1130531062973005892) (lf 1728667) (lf 1728667)) (node (lf 1148555360443547838) (lf 114360350015526) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1122313) (lf 3522881) (lf 828753599491670054) (lf 1122313)) (node (lf 1035927981531652230) (lf 94568603549726) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12685058205) (lf 891797947766325260) (lf 12685058205) (lf 12685058205)) (node (lf 7047274567) (lf 7674593206973476683784) (lf 7047274567) (lf 7047274567))) (node (node (lf 96216999387271) (lf 3408255) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049777679) (lf 7822338316140471222316) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638077639) (lf 1130511268676403222) (lf 15638077639) (lf 15638077639)) (node (lf 140203907735727) (lf 8707691942095406694412) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86321931657363) (lf 105562780467216) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187603) (lf 139650057355316) (lf 3557187603) (lf 3557187603)) (node (lf 134704470319301) (lf 1044926383417786406) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662517) (lf 9076536755975767752724) (lf 16443662517) (lf 16443662517))) (node (node (lf 10330428896601853558792) (lf 139648178307096) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015642742935) (lf 131955757547606) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832738461) (lf 108862054072390) (lf 14832738461) (lf 14832738461)) (node (lf 3326211) (lf 127555697705016) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1089541) (lf 3277077) (lf 135255500439656) (lf 1089541)) (node (lf 10478164998020038606860) (lf 6420241642551826022428) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101717107974297) (lf 698136016694919176) (lf 101717107974297) (lf 101717107974297)) (node (lf 8657838161) (lf 7674476113383164837896) (lf 8657838161) (lf 8657838161))) (node (node (lf 24740957888523) (lf 3277145) (lf 8707746009480191049784) (lf 24740957888523)) (node (lf 7046897673) (lf 105563719991326) (lf 7046897673) (lf 7046897673)) (node (lf 17114325175) (lf 828747553117241358) (lf 17114325175) (lf 17114325175)) (node (lf 16175145191) (lf 8781695088973470040072) (lf 16175145191) (lf 16175145191))) (node (node (lf 44533509398537) (lf 7822122127965194256400) (lf 44533509398537) (lf 44533509398537)) (node (lf 8781505959783715651750) (lf 7822239238048180518958) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 16845832248) (lf 44535388872717) (lf 44535388872717)) (node (lf 70926084186217) (lf 9076473702282449567758) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7822230220957683957892) (lf 139647641436176) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740197) (lf 9371900852629469298742) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 1130533260654116912) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 6493992586751244533782) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 747687706687225892) (lf 10000375941)) (node (lf 999903581552459926) (lf 7084369465202851627036) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 94905178124558540946620442) (lf 891797947497889800) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990885) (lf 6493929528659879837704) (lf 1990885) (lf 1990885))) (node (node (lf 86321394720901) (lf 3178857) (lf 86321394720901) (lf 86321394720901)) (node (lf 90671650296583557193433100) (lf 9372026940224896368670) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 106115624304816) (lf 738675560972320788) (lf 106115624304816) (lf 106115624304816)) (node (lf 59930162339885) (lf 7305586270103599759372) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 7674638247921714299016) (lf 7084324422609508073488) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4362477613) (lf 116559910174766) (lf 4362477613) (lf 4362477613)) (node (lf 1712209) (lf 16846340214) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 747675612059320334) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118208171548823) (lf 7895981166252251250712) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759972) (lf 8855392024062220468288) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 104576584825608356753915930) (lf 1130533261190987832) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16376463544) (lf 107763145932836) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 4765048839) (lf 3473719) (lf 9003074047650059616292) (lf 4765048839)) (node (lf 125355869642884) (lf 131951865233436) (lf 125355869642884) (lf 125355869642884)) (node (lf 9224227824150015983770) (lf 1130481581190922252) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15638241477) (lf 9127854088) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3277173) (lf 1171471) (lf 1171471)) (node (lf 6936768500368374268044) (lf 7527091331768779194412) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1026937276964839556) (lf 1130537656821645332) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1067481769849749676) (lf 8781388846397831544844) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46731190509587) (lf 7527082309176361648144) (lf 46731190509587) (lf 46731190509587)) (node (lf 106114751766673) (lf 100067638165556) (lf 106114751766673) (lf 106114751766673)) (node (lf 12470512451469814947858) (lf 1098968479434702884) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16443662515) (lf 90169885884436) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026205551422750854) (lf 7896026202248525037592) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104703966975552176150) (lf 116561923440716) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810525) (lf 1098986071620747332) (lf 1810525) (lf 1810525)) (node (lf 70927023743041) (lf 135251071254566) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 9731907719) (lf 3227973) (lf 1044926381605847078) (lf 9731907719)) (node (lf 7046750245) (lf 8855220868584682405918) (lf 7046750245) (lf 7046750245)) (node (lf 4362592311) (lf 1130531059214909452) (lf 4362592311) (lf 4362592311)) (node (lf 7986798663) (lf 747672313524437000) (lf 7986798663) (lf 7986798663))) (node (node (lf 6420178585566483398790) (lf 3539327) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943850287122169870) (lf 9371864818334892130348) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027366537) (lf 1071941933532561430) (lf 14027366537) (lf 14027366537)) (node (lf 9372026984762366017710) (lf 9076689873965052117004) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108525670547) (lf 9371810759746200797200) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170899) (lf 139650057355316) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 1130534359494672422) (lf 121510330671253) (lf 121510330671253)) (node (lf 1103514964915290292) (lf 7305739396888977145876) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101715094446217) (lf 116558433779736) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925142) (lf 1966192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523620447) (lf 1130534363923857512) (lf 8523620447) (lf 8523620447)) (node (lf 3547567) (lf 108864805060676) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3326217) (lf 127556637229126) (lf 90119)) (node (lf 101165338640520) (lf 139648178307096) (lf 101165338640520) (lf 101165338640520)) (node (lf 35737953558581) (lf 131955623329876) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101321431) (lf 1130537662861443182) (lf 15101321431) (lf 15101321431))) (node (node (lf 10268844169) (lf 3211591) (lf 8560172052492199690288) (lf 10268844169)) (node (lf 7046897703) (lf 8855247890182446678046) (lf 7046897703) (lf 7046897703)) (node (lf 4228309023) (lf 1107970729880502284) (lf 4228309023) (lf 4228309023)) (node (lf 15638257863) (lf 8707655911099364409352) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206178758790) (lf 83572547584016) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403519221927) (lf 139649520484396) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044949476048404616) (lf 85222218530838) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1974385) (lf 8781713105571002810380) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190661) (lf 9371864802941729341456) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 9371810780636921724982) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 91269868027942) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13798732086116386258998) (lf 90170020102166) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 15972958318) (lf 1409392645)) (node (lf 990895282651873428) (lf 94568469331996) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288703129) (lf 16845438984) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709958095056) (lf 6493893499862860808200) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 24740957888517) (lf 3318163) (lf 1044936277210497080) (lf 24740957888517)) (node (lf 11611234443) (lf 116558836432926) (lf 11611234443) (lf 11611234443)) (node (lf 70922862534705) (lf 936833944174329870) (lf 70922862534705) (lf 70922862534705)) (node (lf 1908965) (lf 5460875833932270125068) (lf 1908965) (lf 1908965))) (node (node (lf 79724190736521) (lf 6420178585559972954128) (lf 79724190736521) (lf 79724190736521)) (node (lf 1450033) (lf 105564793733166) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 16845946950) (lf 130306155323589) (lf 130306155323589)) (node (lf 70926084153393) (lf 114358739402766) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 30238650343447) (lf 85772107743256) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322573461) (lf 139650191573046) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553853078) (lf 1107982275759226928) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310192311) (lf 8560036930209727168534) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 7231952429390097743908) (lf 13221798021)) (node (lf 6778429477) (lf 7527136358968959959068) (lf 6778429477) (lf 6778429477)) (node (lf 2056381) (lf 1130531058946473992) (lf 2056381) (lf 2056381)) (node (lf 7315726437) (lf 91268592222216) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552868493) (lf 3195245) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 8855220876281263800364) (lf 97318390292645) (lf 97318390292645)) (node (lf 1459221260487196741) (lf 828747553519894548) (lf 1459221260487196741) (lf 1459221260487196741)) (node (lf 132507057873101) (lf 90169349013516) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1543675923) (lf 94567664025616) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672337) (lf 7896161322331974303790) (lf 62125695672337) (lf 62125695672337)) (node (lf 1513262256791060496) (lf 747687700647411739) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1085498367919587504) (lf 792711608333107214) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118208171532435) (lf 7822203197156533583896) (lf 118208171532435) (lf 118208171532435)) (node (lf 1499191) (lf 9371909865326282195008) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 1130538758749208632) (lf 1810587) (lf 1810587)) (node (lf 2089087) (lf 130852890460196) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134610055) (lf 3522875) (lf 792724802472640550) (lf 10134610055)) (node (lf 10847144912193109417990) (lf 117658213859356) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4094074925) (lf 738675560435449868) (lf 4094074925) (lf 4094074925)) (node (lf 16443547845) (lf 8560027915313891016712) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603750407) (lf 3309943) (lf 25840603750407) (lf 25840603750407)) (node (lf 8707709976289488437388) (lf 7527136367765052981292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1468229559387742214) (lf 747682760361295894) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 69826438291503) (lf 7305703363693911605260) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190509573) (lf 7084369458605781860368) (lf 46731190509573) (lf 46731190509573)) (node (lf 1080969475564880044) (lf 8855355988668131672116) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430134419) (lf 828753601303609382) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 134150351650836) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301641) (lf 9371810764144247308312) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015777091751) (lf 9372026965513663807564) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241820701) (lf 1130531063107223622) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 114361021104176) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 127557308317776) (lf 1106053)) (node (lf 1286299) (lf 7084261378811794538524) (lf 1286299) (lf 1286299)) (node (lf 35737953558553) (lf 131955757547606) (lf 35737953558553) (lf 35737953558553)) (node (lf 14967038111) (lf 138005084897396) (lf 14967038111) (lf 14967038111))) (node (node (lf 5033287691) (lf 3342663) (lf 936845488106897456) (lf 5033287691)) (node (lf 7046832165) (lf 100066161770526) (lf 7046832165) (lf 7046832165)) (node (lf 8523341855) (lf 698140415144149006) (lf 8523341855) (lf 8523341855)) (node (lf 16040911015) (lf 7674674271766769500168) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898509) (lf 9371630615761105649680) (lf 44531361898509) (lf 44531361898509)) (node (lf 96218744414351) (lf 131952938975276) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772262603) (lf 11141341222) (lf 15772262603) (lf 15772262603)) (node (lf 62129856946225) (lf 6789068429939049660430) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108525670533) (lf 131951059927056) (lf 117108525670533) (lf 117108525670533)) (node (lf 64325255864357) (lf 116560447045686) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839151127) (lf 882802294390292528) (lf 5839151127) (lf 5839151127)) (node (lf 17114783987) (lf 114359276273686) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630683653) (lf 3359007) (lf 6494001601647080685604) (lf 4630683653)) (node (lf 10551960965571011592206) (lf 95667980976156) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864792845495992472) (lf 1130494775062216712) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 876645) (lf 8781289765007005958152) (lf 876645) (lf 876645))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053937981860438154) (lf 139648580960286) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 11806492703664705601584) (lf 1098963530759962638) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16040960235) (lf 7674485122781442850828) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844559503) (lf 7822131135164449013776) (lf 114910844559503) (lf 114910844559503)) (node (lf 62125695688749) (lf 9371810776238875213870) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886822541) (lf 16846225512) (lf 130305886822541) (lf 130305886822541)) (node (lf 111225898279994892218925104) (lf 135249460641806) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 47832447049751) (lf 7895918115857467949080) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025317) (lf 112163071557696) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510272537) (lf 882806692436803640) (lf 6510272537) (lf 6510272537)) (node (lf 16577798329) (lf 9076590800270807924758) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1543577607) (lf 3277107) (lf 8781478931584518651940) (lf 1543577607)) (node (lf 10773348927599370608644) (lf 112160655638556) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 2056383) (lf 1098963530357309448) (lf 2056383) (lf 2056383)) (node (lf 7852630117) (lf 108860778528776) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552966797) (lf 3244399) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 7084360466799689891884) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295867589) (lf 1130512368053829652) (lf 14295867589) (lf 14295867589)) (node (lf 132507057823917) (lf 129751768203276) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013723795) (lf 95667175669776) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446929) (lf 9371909855430677545006) (lf 62126769446929) (lf 62126769446929)) (node (lf 16174948557) (lf 882795697320525860) (lf 16174948557) (lf 16174948557)) (node (lf 1085497268139327664) (lf 8781695092272004923406) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 118209782210711) (lf 7527082313574408159256) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508519) (lf 139650862661696) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826971) (lf 1130512371275055172) (lf 1826971) (lf 1826971)) (node (lf 115457101795695841518534718) (lf 96768163708966) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 8560118003799113007142) (lf 13355901063)) (node (lf 126456052433063) (lf 7084324430306089467934) (lf 126456052433063) (lf 126456052433063)) (node (lf 12953559213) (lf 1130500272888872972) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 6494001586253917896712) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365067) (lf 3416479) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026184060967) (lf 105564659515436) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027382981) (lf 828747553654112278) (lf 14027382981) (lf 14027382981)) (node (lf 132507192090799) (lf 792710508821479436) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 83418980840616371656237074) (lf 100065222246416) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1080969475564863632) (lf 117659824472116) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5704818709) (lf 891803996086911014) (lf 5704818709) (lf 5704818709)) (node (lf 13724904574675183108148) (lf 7305649324896429572116) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1677893641) (lf 117657945423896) (lf 1677893641) (lf 1677893641)) (node (lf 135802102669463) (lf 1736788) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304989) (lf 1130537660177088582) (lf 15101304989) (lf 15101304989)) (node (lf 3285391) (lf 11812208688) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 135253889826896) (lf 1204359)) (node (lf 1286173) (lf 8855148809891132719132) (lf 1286173) (lf 1286173)) (node (lf 3825639449) (lf 139654083887216) (lf 3825639449) (lf 3825639449)) (node (lf 6510338129) (lf 6051162634893771505672) (lf 6510338129) (lf 6510338129))) (node (node (lf 13624270987) (lf 3244369) (lf 1071953476928258096) (lf 13624270987)) (node (lf 3825606665) (lf 7527136360068471586846) (lf 3825606665) (lf 3825606665)) (node (lf 17114341567) (lf 747682759824424974) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266164902) (lf 828737106817253384) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175837705) (lf 6715317483540607893520) (lf 26939175837705) (lf 26939175837705)) (node (lf 131404458746023) (lf 7084369475098456277038) (lf 131404458746023) (lf 131404458746023)) (node (lf 1679437) (lf 11812167728) (lf 1679437) (lf 1679437)) (node (lf 70926084202577) (lf 6789077437138304417806) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 7822122132367603810436) (lf 116557896908816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025198314593337380) (lf 139650191573046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 936845489918836784) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783959) (lf 135249997512726) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 8560036937906308562980) (lf 10000343173)) (node (lf 105014031999119) (lf 9371729701549977747484) (lf 105014031999119) (lf 105014031999119)) (node (lf 516147) (lf 1130504670667014152) (lf 516147) (lf 516147)) (node (lf 1594336947366314084) (lf 7674512142180183867400) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 95118293049483) (lf 3195235) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926672416805) (lf 9371900839435329765406) (lf 59926672416805) (lf 59926672416805)) (node (lf 869299194305118384) (lf 1130485979774369812) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9224444023324234301610) (lf 8707529812508821061644) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844559497) (lf 6420241635954756255760) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737416622097) (lf 8855355985369596788782) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707854109071898132620) (lf 16846274670) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192074449) (lf 6494001589552452780046) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118207768879251) (lf 6715389545532692463640) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702859460757) (lf 131954281152576) (lf 134702859460757) (lf 134702859460757)) (node (lf 189122443132952) (lf 936849887965347896) (lf 189122443132952) (lf 189122443132952)) (node (lf 16510779576) (lf 91270471270436) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 8560181053094384680996) (lf 2617368583)) (node (lf 125906229436549) (lf 9371864809538799108124) (lf 125906229436549) (lf 125906229436549)) (node (lf 1400987) (lf 85221279006728) (lf 1400987) (lf 1400987)) (node (lf 6778560549) (lf 130851011411976) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582794) (lf 3457393) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915460010125) (lf 98967589650476) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295801989) (lf 1071941933398343700) (lf 14295801989) (lf 14295801989)) (node (lf 1080994218402152620) (lf 7231862344203410636812) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1220629) (lf 9371729694952907980816) (lf 1220629) (lf 1220629)) (node (lf 106114751783057) (lf 7084369478396991160372) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101206673) (lf 1062939682415673380) (lf 15101206673) (lf 15101206673)) (node (lf 7986896947) (lf 6789077440436839301140) (lf 7986896947) (lf 7986896947))) (node (node (lf 7896026205551489900690) (lf 7084369463003828371480) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93694038668630720082395158) (lf 1671244) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056395) (lf 1130533261996294212) (lf 2056395) (lf 2056395)) (node (lf 1148555359906676926) (lf 127554489745446) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1677860873) (lf 3547567) (lf 8560181054193896308774) (lf 1677860873)) (node (lf 3288653861) (lf 9371720695450234617886) (lf 3288653861) (lf 3288653861)) (node (lf 12684992669) (lf 1130512367516958732) (lf 12684992669) (lf 12684992669)) (node (lf 7047274535) (lf 8560036922513145774088) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938927759) (lf 3441023) (lf 96217938927759) (lf 96217938927759)) (node (lf 91276186993368266130636814) (lf 7896125292435443646508) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027382921) (lf 891797948437413910) (lf 14027382921) (lf 14027382921)) (node (lf 140203773485231) (lf 828739305840508940) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516071190675) (lf 7822284257551779889168) (lf 99516071190675) (lf 99516071190675)) (node (lf 7717953587) (lf 116560312827956) (lf 7717953587) (lf 7717953587)) (node (lf 117112149942421) (lf 1130531060959739942) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547861) (lf 7305658332095684329492) (lf 16443547861) (lf 16443547861))) (node (node (lf 84122774184073) (lf 7896161310237346398232) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968320663) (lf 1753174) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008927826794610844) (lf 1044949473161969744) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3424517) (lf 130854232637496) (lf 3424517) (lf 3424517))))) (node (node (node (node (lf 872488965) (lf 3162391) (lf 15570305128) (lf 872488965)) (node (lf 85837127663780156267462668) (lf 6715389547731715719196) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12416639157) (lf 698139315229851656) (lf 12416639157) (lf 12416639157)) (node (lf 12987084341976450695248) (lf 8707493781512778776584) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 42333143932939) (lf 3293529) (lf 8560181064089500958776) (lf 42333143932939)) (node (lf 10920724719606016802824) (lf 112160789856286) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 12819226783) (lf 882790748645785614) (lf 12819226783) (lf 12819226783)) (node (lf 16175145191) (lf 1044909888931430408) (lf 16175145191) (lf 16175145191))) (node (node (lf 10035244958226898321416) (lf 8855139796094808195088) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8781442908838841073806) (lf 7896026214343152943150) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162573) (lf 13154607172) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722695761) (lf 90169483231246) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230220957885309060) (lf 5829873772398985314328) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973740181) (lf 117659958689846) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553951430) (lf 1071953478740197424) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 6789140491931134230550) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074117765) (lf 3408169) (lf 6789194542823244169252) (lf 11074117765)) (node (lf 999903581552459918) (lf 7527091322972686172188) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564861) (lf 1130512367248523272) (lf 1564861) (lf 1564861)) (node (lf 1925351) (lf 6789077433839769534472) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743109) (lf 3211625) (lf 95117487743109) (lf 95117487743109)) (node (lf 90673421238059478307651620) (lf 139648580960286) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 106115624272048) (lf 747682760227078164) (lf 106115624272048) (lf 106115624272048)) (node (lf 13429734148749317144652) (lf 8559964867118130970636) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 936845489248256140) (lf 7527046280379342618640) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3288702993) (lf 117659421818926) (lf 3288702993) (lf 3288702993)) (node (lf 62128917192781) (lf 1048603) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856689) (lf 7231916388498450808846) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 100615582834823) (lf 94568200896536) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424759956) (lf 116561118134336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827037) (lf 1071957876786708536) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 108862657576996) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 6789194543922755797030) (lf 9597689991)) (node (lf 125356406513796) (lf 1277980) (lf 125356406513796) (lf 125356406513796)) (node (lf 1548349) (lf 698139315498287116) (lf 1548349) (lf 1548349)) (node (lf 15638241445) (lf 6125057697579801018376) (lf 15638241445) (lf 15638241445))) (node (node (lf 17043571204107) (lf 3309941) (lf 17043571204107) (lf 17043571204107)) (node (lf 8707709976289488486564) (lf 100067101294636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1630279) (lf 1107970730417373204) (lf 1630279) (lf 1630279)) (node (lf 1080994217999302828) (lf 9002749775282748817420) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 29139004497941) (lf 98965710602256) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607917) (lf 105565196386356) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430150867) (lf 1107975678689460260) (lf 14430150867) (lf 14430150867)) (node (lf 16577880275) (lf 96766955749396) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 100065759117336) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 8855401037858544992332) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321749) (lf 1130537660042870852) (lf 6510321749) (lf 6510321749)) (node (lf 70927023611969) (lf 11141120038) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10268778631) (lf 3260741) (lf 7231952435987167510576) (lf 10268778631)) (node (lf 3825606695) (lf 95668115193886) (lf 3825606695) (lf 3825606695)) (node (lf 4362592303) (lf 1062934733606715404) (lf 4362592303) (lf 4362592303)) (node (lf 7986798631) (lf 6789194527430081380360) (lf 7986798631) (lf 7986798631))) (node (node (lf 711647915559436422) (lf 5756068777307456864272) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 91277957943850287122137102) (lf 116559775957036) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15637979273) (lf 1130534358420930582) (lf 15637979273) (lf 15637979273)) (node (lf 1080995317913796782) (lf 8707800028486463782924) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136283283) (lf 112159850332176) (lf 117110136283283) (lf 117110136283283)) (node (lf 16308936883) (lf 7527136373262611120182) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 1098969578946330662) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 7674728321559367811092) (lf 2023543) (lf 2023543))) (node (node (lf 828746454143238280) (lf 117657945423896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076626847213796245654) (lf 139654083887216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338079) (lf 1130537662458789992) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 114362363281476) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p37573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc440520f8f3e13b23c5c78b00f1234e44686e9114e234a906c3ed04e5482e35786fea21f07e488752098e621a0c37f5207904e20c28c9c2ad08b91e2e8c9887a8f0f1e2c3198786a40b00942d352038d12456a900c67d0b22139a8ffc30722ad47f625191fb8c2208f2169c2d3059211728fcd121110d47de2e58530a3eb0b5429780d48b4f194c2b684cc8b4b16942e485a6a3e7157c2d151f18ade1332200c67d0b2e139a1ffc3ff089210028f7c035024e46ea8f6c7d50e0920464718810a3d7004c00781d2a3d3003c0ea482191a220821e2c7970f32075a1e0c3c508820f028f3c5eb23cb181c311511f80e2447a8f1c1bd0c1e168a8f0c1850be616123c2c6370f0a22dc47688e0a3bf2d8c8eec46108c62b5a8edc0350112005406a41db83e607bc7b041d783b6005c0eb457b8f3215ea8ecd1d923b63f0c1488ff4a3b70a5414e8fbaa3b3394c72582931c89475e8158fcd07263daa8eac03f04b1275e20b84090826275a8e9d1d31ec207ac7a951d383e207947c551d1829206528e7c5550c5147362f586228dbf006405c90dc8db71b7c31d86da908b236442251cb844a052486e51c985420bf28e3c66b04c115de2bb85daa38b024406851c389320fe28e0c14903a946fe0a4819aa37b024408051bb812203528dcc45d236f1d841c251af8b9a1172876c21121da176a60ac17d235d09d6349827490ef124c60a462b8bd617b426e46298c5616fc314486791fa10f443b8866a36b0f6c8d9c8f710b723a442d51b18cce13742f9857f096146be2f984b0a35b0b7c17382a701a508a61078228a357024406951a98ac21d928d3c8db110d469645f88db91da236a8d1c09101fd4686153801aa33f124c25b519d8d0213928cdc05d09cd237646888dca3330dec22e51978d1e19128cac68f00c609c28c9c8ed1001221644288eb0ffd464600b801901fd20ee152831a8ebf19143e1875f0bb5093e41d824ea31f11fc255518d88ca12b28c5c8eb110946268c4918b1fae09dc7e1518b851e0a0c7db51899f723fa413e8fcea30f171c2ec85328eb71f0c3ad51858c96132a8c1c6ff054a11723adc75b0bb546060a48196a2ff08f4251849f0e0145f60de860f0481036e30884a30fad035e06b801101b545ee2a081208e07126c38151798be2133c29951778f8218343d387d4a2eb083424381a7046145ce354854f0e9d45c624b87c10f1e1f528b7c61f095e22bc4588872847b084411e516d8c12304a60ac2a506a20c82609c7c1092e1f5a5e5cbcb18261f7460a419f86b21d1a0ccc1990026067a8b5c0390fd319a4260c3af04bd12fe260843f097d1f9e00687e90fcd458e0379162a2d31f043c787d50b921d928b3c61f0f9a459686288a8a1ff0d4487f482391d2208a8b1c59d225d458625087d8a2bf4514402515d8d2a09c28adc3eb04e5456621287ba8af712743e945758aea15ec2ed51578d1209c28aac38308b9454e2f88536a2a31dec3dc514f86f60fea44ec04503351fbe3f7889d0b69443e0a481d88fb31f043ec4cad808e006a46fc55f0bb500260048001221d206e476881a919b23ac46647f38fe6237a655ccad1956176a8a6c8a711011d0e3a1836ca21f05c488785b4a29716342da51498296117204cc2150131451e181830108b94516468889c90731f6c58743a5874a19a43ae877c8ffb20e430f87fd116544de13986890d2a1422417d137105d450e3708320a2831f0413a868f0d261f6289fc69304e544f60a481d2a277153431150bb8bde42ea89cc477044d44de47988a8a26b063c0be801aa26705e40c4801a844f17cc11351318be2160a897c69109d944b634a84eca233083c88c512b8d2a09d2894c4710979449e2f6854d0a65449643e880d91c6203288bc20f222d448e43f881d91a22072464c8e31191443e887881aa24323b443d511f8d2a09ca88ec8c911c621f288dc827115544662fa911788e208a241dc881114e20ea88ac46f21e9444e2da911190f6443e476889aa17b17d485e510d90aa23a4414510b837a081a3e9c7c10fa5442643d88ed117d2356108821501fd1cb646a872ca20f1a2c37d5105854a0c72881c2451f75440632086430df523c631c863b0df5235647888f311a9235e0c984db0b151fe63fc88d6a1ff11bc25b50fd884e430a87dc40321f3114419250f7819608a287ac2a505c543ce13e8fcaa1b311f486c50f18ff2205c09050ef90da209e4778826a1db054411e50eb90da214e4778852a1d3033412882e4a1cf0d3c25750e586f6438e152847308b9438623a81830961437e239836d05c54376114822508ea066a86dc2651f9d43661b983daa1af062c1044703842206ec11e47018e0218fc38141038206005408248b591fa12ac43ac7fd10e91f963f288b50c6d43560df8206a1a723e4425c8d91095211e4798846a1a3052400d423f842208fa867c55f0b094336106834f090212bc11990cb90d64326479882ea18f23ec41bc8b1106d431647988f0a18711b425b50c1895e42fe47888f310d542f610780cf217711dc11450b988fe1194105832b095e0284439821d0ff71fec41650b78416028410e90b5824212ce41388ef1029089e1078185044d12c61078226886312cc21884b0a167082c2f18465043542c610685ff090208c2857c50f0a6142b6207847d096142ae35b84570bb5) (ReplayFast.packedGroup 6 0x4484017856f0b7215042644f7383be3dcc0fb8f870b264ada7b9d2b30b7216dc2b6856f0b223dcc3d58f74a1bb3d7486e8ec6a57313fc7de529b82da4a5627c8fbea3eb127422e416d82da3c7a82ed2010b224a522ded1010f5105b67db816d0a064a6c2de8fc325723f0482e803b021249cc0448fbf002a46748fa918b1f8a22f495a505d9f824ae482e803b25823efc8ce8889111621948a2854b0a8e1c7c28b92851f8a4af42d952c1a5663f0282ec061115e49cc7df919d110e222440892c09ee315ac26e86630cce3dc42b8905ca583015c763808d01d208b40ea91c1028a43647ae52bf888608a295ec6630ad6137295cc1fb25714aee324869aa573077c7e08fbf250a46744459145256f4acc2db52b58c8e1c7c34d416d9f6e05b478f52b187ca07620b6c5bd00ca3f04958816d115e49cc7e18ec72482147443e88650a8e4ace30e8fcc8b1f0ec42c0416d83f607f47e1805703be3f042c7809b1f0e34346848f5d005e46542b7814710f221fc3f1881d228a023c0b6458f9f823e1c763858f1eb94ac62798fbc8b7b4acc7e1458f805e023428e92b082db48f40b685b90b6a11a42f1821d0c2e163c2de8824a5670a1c7dd521fa43e4652958c1470ade4abe3f1887909914ab634684eca55717ac2c152a98bd6176a953c87923164672952c4a32547184411f52a19eba07c47dd52418056490294fc65309991fae3f580eaa53b04547dc529b8cee1a0482b529988e212c294bc49504714a5644591450b6d4a4e1be8154a5232cfc0d78b1aa51f0e040aa48eb91d6412c8188283207d1fae40887eaa51b17c4945c5830ba214ca944c06311d14a1e432887ca50b3efc2c98f86a507184412052818a2202626a9cd511aa6176a87dc49921f549fe89084c8a4f31474265462d899618b427252739e3e043c763526785660e2c3f652418a3a46128e5c7bd0eb21eea87bc3b70b014376013856f0a3a132286cc0270fcd42de058801aa15705248e081d911e7126c477c60b047d23b62f7822491d723ac820827f206d23ae1438299205d23a618388e58d1e09c2471c81d0019207e0f2881e91b301b493c410580ce041246bc20f2395234610790dc917711ac85b48b98cf61ba23c6c05b0f1922c63e290aa915f00d493948a780be499a452c70f2481228e2f888d68437082c10d4233841a08ca450c5f521ed0876105821c843f082c10f42198416086244fc40721b108d6106823484630834118422f841a08ba3e7c7bf0f9d1f2e3df87ca8f9b1efc3e6486191622182434c8b1115d1fd643487f4900f21a440347f1914e1fc244cc8a7113d2236453888c91232364448484191b2210240bc8d9102d00ce474803290ab23a442a484f91de213a3f6c8ef0fd916f647985bc90af23cc42b437991a20de244bc8d111c9219647188968abb23b42ae480b91da202a3f1c8eb0fc518de45d863690c722e431b45bd914216f2430c8a50b79213e45185bc8abb22642ae443d90ca10f23fbc86308791fb6430843c86f3213c1bc40338fee00ca006c7ed00191fae3f5800c8fc71f8c00647f18fe200323fac7f5001949f632186d6a44f083c913521980b248628d4c7c32351467602e919ca2fb08448be50ff892643fa8adc06d22b542ee10790ba82ab084c0aa47658f861d923e8c7c10fa11f563e087d48faf1f043eb4223841e088a112c20f044908ae107822a8d6f1f1435b423b842208ea120c211048108e6108823887ef01b41fb520380da480a90dc069243545de24e917681b71f0406d512b80e244aa799c05900ba3cca93dc45108960fea93cc1d701ee09b293bc55f0b3d041608281bb04d949d60d9801aa4e704c4044527181de006a937c62f0dd149b61d3845c85cf018c182827085c30b8422182e6a4d71e7c3dc52698b4e44442dc526782560222931c06509d9494e384869aa32b00bc92950e589324392416c82d087a22c4432431780c646543478311062e498a932c0630b3520f6434883ca4c709cc1f1c3e308b949860ec80190201497e3069160a4bb1a2c3578644a27f0224008810087ef0fdc89f525b8fce221a92cc3ed24af1a4c137525584e609c41f191468dbf17d436f52538c9647c2928d0ef095115f6038912c8aef15f42bb524f8cea139213ac06d07ee09d2926c59309cd492e1f6911ea4930fac88f52478126176a906c06b09d9166e349920c8b33166c2cc52458be21612005c00b01d5459e2fe9166918f23b446352438ca615cc3b7480f91d6203a467c8e3119d490615c86510a424872313c6090c4d217e479885f087948fe24b84bca47b051c0f2856f005e05c291dc1ef0ae216d291cd229243148de91b80788db3196435787310db148de4038869111e138a91ac6430dfd48ce0f8887a91cf1e7c1ff458b806e02222c3c5870b82162a43dc56f005e16d444d889f11da229c43d88e7099a18c43c452318f3e1692917d1f90b4d48b617a922b89ca48a607588111111489e2f98224a44b18ec37f52238ba2172c2cf522189220fe422084b6903f00bc2b78147099a06c443c83ab91d6207a1cfc3ab073e117290fc87b0ade23b444d85b8a43b1ab4360521b860a455a2ccc5990bb5486633d84e4a42f070c10352158df6484e3c78644a423014c90048b791da22dc31b478d8cfa10042cb888d0f1a229c4734881804a15b42d3876b0fe7)) (q (ReplayFast.packedGroup 6 0xb0a9c2c6f50af5470e13491c2a7071fc443153818d9e1b24322537f89061f2a8c7c413231d213e248884ea6fb0d7c91f537b88ee030c111817503024c642e1807b003646849ac812b01314dd605f9374a6f30a941a984a1064112ae209834b09554dde37187cca6eb02cc00d53738b9614da9b8c18b0b094db62f7936ca6df1824312536da17612c401e80b702ea006a9b5c85b10654da6347826ea6cf1bd4250831d26cb01a419053638ac605529b0c27b20c54d7e21684b6a6b3030c111935905c54d7624b846f26b710b425d535985ba06049abc66504bd4c96237835126494d562af85a0a6a709941ec53518186088a9a7c35f268d4d360c583bea69701a400d53498dc61cb29a3c42d097d4d1602f8106a687212c42e5341875a010c12f533f8da2031c171472d8e5a1f322dec68b0b794cf62488423096d1fde1b982650fee212c17c53298f7e1e0c1b99328a677124421184baa673123c3e59337a18e08ca99ac15f04354cce1e1845105bd4cc62af8580a65f182498d532d832212c2995c429097d4ca643387cea64f0d5c992c49309794c8e2f79298a6431e0c3e5531f86e6217a98ec6070c49179623385e5015605a410f531b8bd61892448c5150bb5148e4488522a633030c11450c38922106c86153178086096298ac423097d4c4e0d08edb8efe0ff270fce1f1db60a4477a53118cbe096a987c5ef222d4c365818bd501562972985c5ef04514c262488421097545ee05280e3065a08cc8bd9307902e20d2982c1f723814c0e32f930180720972868c06721a14bfe0a5838485fb0bf442587f6a5fb18243ea529f8ae64a7a472c06911c948d63209234a5f700848f852f9807e097297bc66904b54b9e02192e6a5eb183c11f52f38eba0e12978c66b008e4172977c0430766096423b91d08773010c33483b904bd4bb6335804709b94bae35a82aea5bb0c1496e5109a212132a974c04721554b9e32f92e5875a097a971c657099549e632b9278a5c3143c35b52df86f60ff296ec12f06d14b6e03690aaa5b34b5c92a863904be09741ce82c7228e11741f3826ca5af0b341d482588e870b1c22e4309861212d43a152d5803e042c96852d38cf6014c00f8119259e1392968c04d24324b3e4428078a49b0ea492652cd901202ba965c66904bd4b261bd849907f94b1e2df85a2a58b18e412e52c388e643d295ec1b702a94ace01c806321554a8632f825c8c471724311529d80c20222939c77b0b0d496e0fb8088a49b0b5c12c50ab8d12197c82ec27304e2097c872825c9f9319ac12f4fc78cd609727e2c2cf04b93ef60f28f9f9172164c3f7c7ef11153dd60a3808d004e3dd27c3c06103f602227bad25b11713dc601c82589ebb00bc0a388e32479343603180889a130ffc0f583cd13b90416182810490b3060c23a85f5096114ee42c83da8a6b14d42e1853a8a8f00bc2a34bf38da21d224c6c14924e24702472c31911c922e602d924c912f1d4c2d38789112e21fa001c0031e3d213e21084b68f0f164c7cf462d805614743164755908a1fda316c549112a224c890918b0c5918d602c921905e248a230dc37b0775185e34982708b670e0c8d4457f855a19122a5d2c30a91051645f869a81db47e490c408f8afe1372001d2bd00b23f0426f814500c6152c26185030d1209c413982e9078e03b40479265240634346848fcb250a4804001888b228a16cc2b68fc881db4af426f854b0986140c0a28fc100c64a7493988e9115e3f1c0ef921911163dd48a28f5d03ee4a142db86a90a8a2fd2047c145257a137c7e0806300b23eec959808f1f960fdc4c692851f0e021c0f589ee811f3eec2c8905d03be07ac9508bf31f0d000e30e86170c36016433e92010b22221c444888b22422044467889701da03ac3c487870006023c31a86310eaa123c265884f0a7e23d445c87cc931b18a44c64bf3a1562fca2a5c54b1f7a13fc7e1454ba57a01647e084df028a018c34c86750a06139401d88891116462c4329145117a4ad496392650a96042493980891f8a3f2c29781df03fa16447b885b48a973f042a5814500c63f04394871325894b1e33a805909ca462c45e92b51116451401d8063258e042494e927301123f1429782d501ae077c33184dd030a15ac10185b507ee16447e552c7a58e0a647dd52c78cea0164272888910ca4b1c389854ba566152a963c063258b3f1c4748fb8a58719c44498865119a2304374862f0d354af695e8fbea583442434d52bd828a018c89652b9892a12f20a2c1451e3d4a563bd8580828b3edc7e08145253a4a5495c84ff1f723ef402c919d05da222440880eb0006221c89085a704fe3eec7e4c7b11f914ae695c82831f854ae60a28fb8a50f4a1c92051258ca2023401582b9015e449426552b78b92160a94ad295028a46227cdc5931f354a6e0328088a1bb46149438548828b051478f4f738ade07942da416d8b72444426441459f6e05b40a2929a8a8f15bc26441459f82015c8ce888b228a4ae47b988871016448427c92b70a8e020c0988ec721ba0234015851d015a1f9c2648217028a15ac0cb52b7a4e600d4457801700c23e1c94292b30b6e16cc0f581e50ad615b47dd8f5d03360ec47e445479f824674444886525723dcc96085470a2e147428d8ec71f8a476e16a91da9ee7467444591451ee53dd64459145110e) (q (ReplayFast.packedGroup 6 0x306415b873d0cb2345410982150dae1b6c31f801b287650fc616827f281e501461a543fa8560adc32c873d0db61b5c31f8457089a50faa1dc457089a50eca1fd43d064209c2a1ec55111a950ee6258457089a30b418e82ef282a3074086940f189e30e42e385d50086307c2c485730aa22542a1cc44508a64c44a048043077d50ce20f83bea8570adc3578733285650cca1854378046007c6335435a7321beaa19c6590dad50c6a138d2ca857509c696942b056e1ccc35785cf089a50be3ea942d8d061beaa15c2b70d5e1ccc222845705ba19943419214a85302ac49b54279a2a0a6c6125425823a045c63c54238222045c62d4635811a043431a542180b248aaa08c04523a1139e02984e6a8171abc8cb52e584fa352a8a6c3eb03ba49242cf458f8426083c2e385d5032e163c0ca512584a20b726e8c05300a2013c6c98d63249233aa668c29d052a362c9728d4a944315b43f7493f85ea358a440c6531101231631f86dc8cbb19a4a0242b7856e3452261c4c31442093e12784ca8573046c28e893e856f34c4a04844508ae0b8c2ec85c70baa197415b82b9118a00ec01b85390b06020c668941d224a3744a08811b127d4496280828f1ba5334615c852115ea24fc2b7810d02363234a058cd098ff023408680ae918b197461242b78bb2171c60c803b007200dc29c82b718ce0a3c63d85012822317c63985c70baa160c2b78af48cbb319432e9409118a31fc14d8ca9282a0c646bfc2811ae931fe14d8c7f1ba6011c6abc28d1aa931fe08b89bc918b0a344624a21841e28842e385d502d2160c57a48c5918a01d4a0782b92812111422b82e30bb2084c2e385d5042a32b4021865f0a720a5c63f94050b120a046b58cbf1afe14842b98af498ff0a046b348c5852e197434181170572111422b82e3042608544728273118a32b4988841f193a36bc4dec521224923163418273088a115c17185cf0baa3534901859b19ca357c2d1859503d210944de465d888a115c17185d90b9e11342e384530baa22c463f831d1aae0a3414d8297229a19746ad8dfb118a36fa8a6c4530baa319c63d8c71118b197c344859b284519762e385d92812173c2ea88b108ae113463f831d1aae0a3414d82970cba14e400e844505c62314696914d0a42504427a8dcca29b0ae457948c5918a374c32888a50a42232e465914d0995231633d82b90d5a1a24a108d4d1b5e197c32888a50c8a23143a887e4a8431a2422985d52406166ca10865f28471914a028764a843173c26f85d50b52353c6728d5f0a42165c57b465d88a617540238d550cba35326abc457089a31fc18e85c70b9e17642ea88b12812114ca108d5709865074147828b188a30d432ec6890cba166c32287b10ec9355ea108c190572111422b82e30bb2171c29c8d5718715086222845705c650242268c7f064217642e3803b007214e415b9421025a50445795421842a084422b844d18fe03fc190541da83a011c01d8c28a83b30e401c8d4ea8370fac8f55419842608440ef81ed03c2353467283eb03a531fe63f941928365072a0fc04519795076614940f053609c43448d54a837506463f940f051a0a3c13886891889506663285c70bb2502401d8539088a115c1718c7f056e00eca0c8d571a9d506601d828f04ee2bcc2908dd322ae35aa63fc5c70bb208541098cad0a72502401c844508ae0b8c63f8c19050231a41388689053631ea63fc2b918fe355e2908af298ff30e41408d6b04e21a2414d8dd2856f355c15b8c7e9aaf0ad415c8d56a82f505c17882ed1af5505e2ec85cf0b8e175464b82ef1955505610a8211020d504e24084aca823504428f851b18e5504663c85211ba1503ea078277051a30b2a07cd49050230a2a06d40d051e0a0c6a4540d9aaa09dc6ba540b825a2352a04c213042a006a15bc2b718cd1fbe2c887ef24014bc634a807125e1501e0c88185085d50161d7825aa80702ac10e54018d8e1b3432253ff8cc619842c053fd8c1e1e7c0e785a2a7f7216c43753f98f8a1acc2ed53f78be6025c04885db088e08a29fac5e3266949ce0c99272a7e7153c269850ca7e3071c0e6801aa7df157c2c153ed867e01dc09253eb8936183c0e7823c978f17ec2fe8bc6a7d31434282868709d94f9e2f193d4a7cb126c0dd8238a7c7183c0de823aa7c3183c0de823ca7bf126c0e58238a7bb178c9ea93dba236187a9ecc69f09d2140a9ebc0cb04550b162e885cb0b450b06162843505814f5623580a104394f4e04d80dd027d4f46321877c84c319a413053cf89420c8e3cb860d0fa90c7e191844b063d4f360c29226a74f11d49d353c78dea4f1a9e5c1c1040d4f2630493c789421f5a9e2c5ef21c14f0e0628224a783125c9d953bf892e12da9dec56702a94eee2498368a773124c9dbc42d27194ed62e085a2a7431814247878327414ece236842709754ec6034826ca75f1b8c9d6c48f0c0a1f329d5c49709754ea62498357096d4e9e0c182228e5b14fc39653a58cca097287ec49321f94d261979348a74711b425d53a1835e1f3c8638234a28703748a1484390be210c15f539f885212ea9cec06d04d94e6e332825aa7331e643ea484d906e21329cbc26505ed4e56238933aa7270d8c25f53918bd64c729c7c43b072d4e3623884baa717031488c538989260d6425e50fd86ae43f29c3c2a1065e) (ReplayFast.packedGroup 6 0xa3c63344a79a520564109821509ce34540ac8bc9094e2bdc22b844505ba17642e3853315e6200c28e8d7e9007374c1478d4e894f129c6348af7100631d46bfcc67051e31ea63ac11b056a14746aa8d5b250e35fa634cc79056a3f02401c80318e52f8e21281c30f3e0ff25e4c457089a0ae4344815904e20c841098215042203fc041801a800f147400346d98426085400d80390db121963cf859e8db3342c1458d1a8a0f1abc90442b99a2a0ae428381590bb2173c2e385d5281a13e46b782771aa50ae62838d15057231a413b8c668573113422b86d906361764222850705ba34a40ac8d150b8e2bdc299886528122f2415a808305712f2608d8d491e663254340808d05da48aa57bc213042a00ec00d48659a9e327c6b582b505da2b0a36cc5071a2a2194a0682b7088a115c28382dd02b21b6427f918690cb115c226944490070ad46a7462d80b218b2283c21504260564273c0390035129e01c940882b3139c0ac8c411a2a129c1098215051a200c7e0415990ca05641098215286e32b489b415990ca129c57b8c751a2a139ca1281590a2e0adca1385070cb22f2433d8c810d5e1cc436a4bc980a61394140828d052e223c6348c6718e2201c973920300f2317c0f08c6295ef2bdc27384a70a092bde4328d1509ce056428b9427094e141c15b8457042611141078215195a0b7436c86a9261a1c6c1468d5a90cb056428b8d15284e139c2538507056e115c10984450b9e113410a82111832046c28e8c39195a0b7461486d9056a312c4a0813d18ae1f5c0838b07063a1f24629828b0b3630d20acc2b71a2a509c27384a70a0e176410985c7042a056460c8865185232b42998c3917922bda003c02b0a9218b444a8007101602ba5e4c73117aa1cac62b4af7987a00ac08d82150422312c38d867b0c6a35fc60e88951126041c89088cd05d249bc26548659a2a056460c84a7187a509c273850708ae11142e785d504860ad416e828b281e30d4901859b184616a462985971601056668a84e7094e084c10a8159051a200c63341599a2a0a340ac801f1a2a139ca129427094e141c2ec8457042611142e785c70baa085443282dd1aa6014c14b940f28822f24901859b111e33942d48d5f100e165c03c8af72832006ca0f918690cb139c25382150426200e656850482b3007c68a84e7284a0adca1384a70a0e19642ec82130b8e085415882b502b220043ff88032242462c4328be3179232b429986d9042a084c6568c8b1aff1c6c2a44c8b9bb212e46df929f280a38125e4c5d90b9e171c2ea8d531a9a014c5e492030b3633942008d5e97c70a5c68a4bc9a33a35220accd1509ce509c253850702b2014c028804f1ade33dc9018a47852e36ca0accd15056a007c2739425284e129c283807905020a5c0ac8d6f1aa236cc90192e719ee078466641599a2a0d0419e8329052e0ad42739425284e129c28382b7042608542a4889323161394337867b02b232b46ad8d731a99056668a82b50562509c27384a70a0e0adc2ec85c70a661b646ec81590973356c6df92e719ad056600f8457088a083c22681e102b228b45238a530e6212e418e8981a40633f20acc09d02c2056495744c9a2421f9c0ae84c88a0f31141098215051a35546568506894f509c69684e7056e129c32c86af0e6217642e384f10a661b52253c98109ce173c2ea84f1094e49242cd85a327d1129e3548d1509ce35fc2ec85c709e214cc22285cf089a12e431084a7052e36dc6df8daf1b92147438d861d17c5129e2e385cf0c4231e46408c7119161c6c253861d179135fe2ec84e70b8e13c42998d15183231046258c390e3614743548c35088a113462b84b9094e2eb25e1c1f31a9926064c08c2d09ce310460c8bc30d0e0adc68a85d908ae084c22685c70baa085413f940f186a32b497385331872307c2c1851d0ade35cc18e8c4b05de2cca6b9c65908a6175435786450f621ebc3b249819786139c68a85d90426171c2ea8215284a0a0414b940f18d235cc6b38cad25ce14cc6b58583197e14742b7814313012f0ea138d151afe3112273d42709ce34b25a3c2971b71139ea158d15056e115c222873d28460b742738c19168e13d461e8c4b0cf608541098cad187200ac22b8445089a18d460e9415063a09cc1e3944918a60fdc3d7879f1846315c25c8c350b261c642538bc2a893164444b8c4f0f620ee461a9233183d2d1e6258215042632b422b844d0d121a1c3429409185a0c7402182ef183e314c61e8c390b9e171c2ea859f0b0615bc2c88b4689cf3454273942b28961a243439448a897345427384572856113419084f504e251261408c691af635bc31a8c96a88b0c74a0a5137803e009463944e7842a084c222845728460b74656942b1a2a347c6328117226e139c4439121052e346c3d892051a71139e69a84f51a4619ec109821109ce16340ea859319c544de27a8d2300a608541098cad1a3e009422b844d0422077c03c88012242041c18e9137084a481410483b91a7150fe6398c75190e317c029943b8ade1fbaa11d42b056e50fca1d94450aa250f4a115443a886511c49e832f12f1511e19583391289510e49b944312a5508e68a942308ae113419082b70e7a511c8ab9416a88f24dc1a08952a88b0adc39e86daa8870d144a55441851a0a5c6a6543f8e7a149c36d543ba856)))) (q (q (ReplayFast.packedGroup 6 0x15cc1fb868925122bdc69d82731a6a347c33c83c709f2093c69181d5260a16440ef887b1971000e40186d9114e000c4fb85738ae6343a4fbc62d006e084c222820f089a171c22985d500c61a2457b827307fa1eac1de85810339229e001880319c615cc687806315ee13e410189f68db315cc687806300061b6468a45738006346c13f82790ae5200e0018d1b1a5a0a4c14c85739a1618b468a42ed884a09ca001c2ed00060214a0442ed800607ec02f806300ca0bb44018d970c5a342a176c5cf0baa168422b844d08a6129c3d7832508060bb46878573194637c46f582f507aa165458f45739a6a08442b98cb10b260f545c8457385ea4a4453d42ed8b9e115c22683250baa16846478ce719ee33f4682859105ea2cfa001c457089a171c2ea8003114e27e402f806300c20c6c6738ceb191e0a0c13b82ed19f23394973916b09fe32d4680858919e615cc59e49f9914e056401a9408914f18b400182130422338c03081d503a60fbc1f58d0b049e365a316c0391ad5093e2e785d509f2167a001c003003a00ec01c8035006e27e4321863b0c5a0ac46328d0b1a3e195c65e8d290a3a093c65c85c70baa0e1c1c98d390b061df2316c003001e00d44fc863f006e00e401d8cbd0c5a17642e388a68c5b0564222873f0c5a4e245e449f98006003c01a8159006e00ec2ec84450b8e085410889f9197a14cc4fd862d06c64e2469480fd250d27ee2ec803b0b8e00d401b8cbd114d27e6001800f006a056401b803b0b9e171c64989fb06be18944fc49fb806a00dc01c803b0c5a35bc4fcccb91a3e171c2ea858313ee13dc2b781e51a5224244fd854513f135be65c8d1f1a1618b42ec84450b8e114c2ea91270daa19841e185891a720e4c2b981e513a532f627b89f78b9e17540d085a10b8e160c4fb8d229927020c001c00328112f2613892e4914f14cc36d40039ade000c4538cbd00c62f2422b844d25ca1cfc253832506d20b54694806500c648b4632810f192535be03280630006229c5e481311ade4b966858d979a1e09f46964d6f8212129c9164003979232f46b7940900be018c0328d9725ca06842e785d50b42163c65f827700054b96253806500c6017c3d792e49adf2f2465e8af70342115c2e7844d0baa017c03180650636365c25387af0b52000c9728277282e35bc7ba8d82a5cb173c0d085d50b52113422b831b1936364c6b18d9f1b4e0bd47bac597167d365ea068d9925ca358a5e4ccbd0cca35ac12e82db02b2018c5e484ff1005363e34586fe97930b6c0ac805f089a115c031831b056e363c5e484a7282e01f44a74bc9979205626c7c5d90b8e14cc0ac82b71b2e31b4a0c8d8e997b32f4099813700fa05626a8c63f0dad27de65c89f71a3d32f627e81a10b9e171c2ea80890a0213dc025805f00c616842c78583197e32f43328d6b04ba0b6c6a88dd319a627dc6f24d518cee0a0c64d8c6d1b263dd46614cbd8baa171c2c185cf0342168465e93a513ee379413e8d50a74b353c13e8dd2997b334c13e8cbc9ad70b449d24cbf8baa171c2c185cf034216846b78d6b197e27de2c9856f03ca27daa15d41b1f0d509e22b8445041e085406980d7007e0b7aa12c32506d1508e109821500e2006aa0fc30d0205235618288d4a833147403e897ea82b480c34485cf0baa01c42cd930d8b4613b2260c4c104be0eb42c24c698c0a08ca46ac21504224c32316c215042218b463488d5060a4c36034810691ab31a4316873f11aa04ac98648d58c5a31a439f88d5261b309463acd2d0512343a46ac05f11a931a63168c6918e9361e6d582811b0d4abe6cf82811af5482686584ac98eb115c226815900d20c7402f821118ea050c0814c7582b201a402f8c250e7a139a316cc690c5a1d0439e8457089a0c8468a8c9318ca34d469682830c6a343c8ae8d228c5b34a49048c7518d2176422b844d0b8e18b41aa835b064a018c57b8533250f083c6498c65021e31e2316c62d1926319408789908c5b482463487070c5a324c69a8d0f05ea2d0a916cc9318ca348c69a8d0f011a19ec02c922c8c5b0424031915d15ee31946498d230c5a347a904c13b24114576038915ca4df21b4254522b908a21c2904cc5b132144de2cd85a29e67356c14a8dfa98f3246c4a080ab12fd316e62d8c790216043c6204c799832044c63c4ca781c62ab262dcc1d18b604646534c7598d2115c2268159056e0c8463a806300da01c492c813d1e66253c19889749e67173c2ea85a919d6364c6d38597131531d622b8c69089a0c8415b8c751aff04f468a9417129d31d60ac86a9179131a6398873502b250c45e4c0631007345469682831a1d139e2738d63053635d2273c28105123662261c2971acd129e3418d7285731abc347844d08a619646b991970f260ff215bc1591a2a319408681171926017c612415982b2502401c82b71006345215bcd2d056e14040ac42b7856e0ae4253868f0986139c6fb8bc904e5139e0ac8213042a139c2618d15051e3f02261cd15098605641098215003600e4401c28f1a15130e15b82b90bb2171c0ac8af70a66129c34782731792345440184570426111410a8dd30a3a00ac00d8039006e0b746aa8cd3056a195c2614bc98d1e1abc2e7844d1791200e15c84a70d1e0adc35785cf089a09cc4018c7b17931cc4a1a48039a2a0564109821509ce) (q (ReplayFast.packedGroup 6 0x85416a852b026a1414020852f01b103a690c88891022221c029802318ca02343f380e90346338a2b9d2d525a20424632852b841e0b542b980d7008214ac28243918d1223541c783c7223e09cc137800f00da0c1c6b58391079a19f46af8cb11a0a37c40f4802325aa4b4464381090ae519f632c873f071e1a241e3826f060e09cc0078d6b07220f342e785d5223e01b42d088d50bb211342e387af0fae1ea432186d705aa100c1488411192a163e6a992d518cd100e6778c9d1b6631c40f492d4879b356c70482910f5e36fa1c8c8d50bb2173c1e3911f0d1209bc1838273001e35ac036804b071e196422685c70baa1dfc3ec83911956356c67e8deb03d24844011888f100e01e4084810b0ae632021c8c689078e09cc036804b223e0e443e487811a0e19e43bf83d11bea10044438dc90d12114c2ea87b10eca358470686450caa1aac45b43918b9e17542d083910b2a2fe21c8c5cf0baa168467b859117f10e3e32c800308a617541e688d50d1230741c787af24061ec46298c230eca315c02a8391078e447c1378c3d094e0ba433e84010c8a312c44486ab0f92233c375439180060e3c3d78c53079a1ec46278753089a173c3ea8c572406308c2ea85a3072201c42538c3d18961f243c6438f879a1a2400185d90b9e11342e385d5186a0e3c611806d07ee47fc1398c530fb2312c1e38679072216342cf84f109ea508c61c8c412466307c01e8c190a66315c28e87c917b10e4634484ed187a16448ff8c4b17f21f2462b438f800630d41e68689088a173c22985d503420e3c1e3840907a2447c1398c53187a168400787ab0b2635ac1de8b6e871f06841e680030b9e17541c8838f223e30f42d0859317210e3e001867f1852068461a8213088a083c226845307fa1eac3cf8c4f077a0e3c201819d008a30e42b68b768807000c2e385d50b0213c461e859316dd0e4661a81eb0342111422685c708a6175460f820508060ff43d58c4f0b0a0efc2b8839113a5100e0d085cf0baa447c61e85a10b2627721e6c003089a171c22985d5185a163c6118803183e07942018c35163e0fe41028279079a35ac43d941d0b0615bc4ed44039846307c0f28c2d0b9e113422985d50f5e168c2018c5307aa165410089dc9007000c2c78c23185a173c22684530baa19fc58f87af0b46100c62983d50b2a2e422c7c003185a200c2c78b1f0cff010c6b5458f8006084c10887af25ce07e46298c290cfe238c1e389f71872163c018800f03aa16343d88897189d27de109820f008a107c0ca48e38b9e1754108913d03ae01bc2cf4803800611142e384530baa307c401887b163e30a43d883c3189e16142b8839316ed21ee0238d6a9007000c60f8c3910061ec458f8d6b001e1eac61a8c2d04261134229821107f6314c0ee83cf0cfe163491948038006307c2b7802f189e194c2d3887f11ba1e2c3d78c530ea61daa3c5c003088a114c58f83bf0db30b4498845479a62000c10982110a8e1b6412186651ad60b440219405001e007412d83870f1631d4a0e8c45183e313c32591f10ade21fc40e914511ba48f49218c230ea6314c1f781d303ba077c8a5478b9a621b6433282d104b60e1c2a394051ad6011c021801d001e00fc12180030b9e175440188d50b36168c3c588e310f632346578c9f13ee4812471ccf3196a34144718d0090f721ec2ca8e011bc2337c32592fb13ef448c91e487b93ee337c43d8c8693ef01342c3821113ee334c66d8ccb18be19cc902856d112e02344418ab1035a1fd24fbc87b190631cc471d205114f1d4c3f9487b83d20134085808d1eba377491d915f00f11e2e00e941d183e30646118c1d247a051c046805511c51b660018c25000627dc3c586d9001e01a465c887b0212042c2b98c7a90f7151c00189f710062f243c586d900e237940348cb91aaa008c0f492d11e661cd464946d98a8e000c4fb880317921e2c6aa802303d2013c2e785d50b3638042d186d910f61ffc03c487ba31648448968de48017002c0d846d9800627dc3c5820f02121b6465c810b022631ec6fb82d50a56035a401c2130b9e1754108806d07ee45323c5c2951a15151e00185470f16200c57b478b986a21ec62245478006229c1218d6b05a2010c01f801d008e316c3a092dd184a348c026878b1b7231ec6e98cd303e6042c03c88071106151c28b86da8f17013414e8cc718e236bc0f7919502161e2a62dc8a7001e23a400e88d518b5229e4538c45185a0a1c61a4c5b9a3e316c6db829d1bed316e62d8d2399520a7464e4c5b98b617642e38533041e01346918db918f6374c669808d0a3a07b4527807909922002691cc5b0bb2171c299820f053a31c409d8c789a3f316c00e8c41283a3064625851d188a1c4c86e4d1b85a21cfc36d4d158f921c5c5ff4b1f963e30a46168279186915ce10782150ae527ee6bd827b1ab527de4fd89f7188932f601e813a8fe71fcc9214cb999520a5464a4c938d1e0c1c9054bc999f20a5467249f980063092453c8a713f12c7e58f8291050a352258fcd6704f6353257bcdb9052a3532401c29d100527ee4fd8d7504f635524fdc289052a35224fccdb90512359a4fbcc2d04fa30a2453c29d050a35d243dc293053a30a2401cc450522355236cc21504220c1407e457385aa0342127c66505b60972001c6d91006000c03082130422) (ReplayFast.packedGroup 6 0x1e2e06293cc8f0b069c858473d8f320ff2398c6f501b51cae20684308dd708cc98381228d57180c0d482308cff0d1c45d467d86ba12f232ac5ff0f7e1f6c30f916711521b84864887701ba08ca2e7d1650f9516a630884a30fa9165e2df85c90b1f1dec9b845738376126c1fc4547863a0c84048934a8a5b1e5c3db452b8bea08a2292c0a30439139e25086f50fa5130e3ca92128973128c30880db0faa1bc490944a789464a0a201c5250a5a176a1efc66128150f761ef843707b910062b8839302e1052e0a592f287ab199416c825c811f011404743cd8c8e494a1c8c061029207dc0ec438f871e0e4414d82891e6d0e467a282811e750e3e7128e27050638b2127c213042a0072074c5270da901ce03381068097173c22687d6803f007c48181611229007e0b4816311fd007601f801a800734c400e800313f2139c074813502b201c400189f901d204d40ac804b09ce01a403684570b9e11342ea80730536379467c8ca9003e0e3c1908dfb0b5238041788f7480e7000c4fc84e701d204d40ac806d00e503a60748d99052a352a074c29b1aad007e357800308a61754273868f0096456c039829b051a37946548cf91aaa014c0888665026a056463d800f003e02348cb825f075a0ebc6698765028e496417487ea80e7000c0258ceb1b2636646e882950cea352c2728665026a223c0ac82b718da201c007801f00f233440f08cc28097012c14e829b1b15012e5a38d9880071964039868500061abc39892148007000c61283910096367c14b8dbe8097000c0748135184a0e440ac824f00e2012c5238d92809719ec00180e9026a30941c883d5003e056402582b709ca223c40383cd00f10f56636829718e10f36074813502b2000c6128391049e01a403883cd08060a5c0f38cea87231ebc039c3cd01d204d40ac800f0cb2097c0018c2500e6369c14b82811b8a360c2538689083e0e421e6c00301d204d4612815900da019c12784a7255e0f3464d8281192d0f360ac8067089a01b422b831b056e0f34a0b893e879b04e44a742b9883e10ac0eb4073800603a409a8c2502b201cc6758c63052e0a046778ce7094e01c40348cfd19ee18d464740738d4203a409a8159001e4a8432c825f000630942e7844d0b8e114c2ea85a305724b9c25383af0faa16143b286450d964bb420f842b07224abc6c387c900e601ac65f828107aa364c2cb8ba080e7115c226831d056e056403984f51afd0e4622b844d00d20c8413742b98cb203a409a8159001e097c0018c2508ae113422985d507fa093c034826f06421abc32287750ec9093e12784c31ac5093e14082851b1504d601f824e81d3000c0748135186230a41458c352406000c1458c3518ae308c2e7844d0b8e17543d887af0b46313c62987d50b2a0ae439e873118821884625861d0f92303215cc0030b2a315c2e785c707220ae4620439189ea13ec61e8c3900b61004018922e826b000c07485d90b9e171c2ea81351a9651049018ce5009e1ec43d785a31aba357c0f485950d520e4427a84fb1aa628846a743919ac2173c2e38fc105731884395861d181504d6148828d1b160ae409a838f88ae113492c93650b3504d615c8dab1b3e480c67586890cb2114c2ea8da7282a1ec433c87c91b26368c3b285970ea6195409a42b98d1235ca09ac7850d561912074d40f1ac6352c13d8c30803b34c42a3838f01d20074685827b1a1d007609a801d0dc203a41688d6b001e21ec01f873f08ae113436d91870aa250f4a12413581d2000c3d78b1f0f5635ac021878a803b1cfc2e7844d003a1abca17401d81d20e3c32c8d7b13f6382413d82851ad60b4443d8dbf0972007412d8dd9280a0e1c70288a7191503a61c785d90b8e03a415c8391026a13c427a9423282a36fc1488d5b007e14cc68d4391857203a41c7877f0f5e1eac1e68d6b05a2003ca1c413581d20ae46f58003026a176446a85c70b9e1754655838f072250dc6ad852b052207a44c08dbe85731a24474830700da0ae4137452b809a3204704810b259e48021c8c6590d1223542ec85cf0b8e17546b582d1008621ec007825b23fe09cc20f8cab1bd6382466b8dd91b7e01340f9943a81d30e4432c868911aa0e3c10985cf089a114c2ea821101d235ac1688043007e21ec007801d04b609cc68d841f0a2e461ca1c84f50f56167c1fe81d503be50fc2958c9d1962328c64f8c8d0cf21644919452b809a042c96a8079199a3734400856f24fd03a634488d5071e03a41fb87af0a5601c4907911e8a57000c2ec85cf0b8e175409a8403052232545e1858e81d31b8439f88d5071e000c2ec85cf089a171c2ea87d901d232546af804d0a56167c09a8d5318ce1644085808d17ea2fe437192388a57357c22685cf0dc21f6434485d5042201c488f84ed2846168c0e1941b178627d43e48d6081d311342e786e10fb21cfc344838f0baa084414880e900e2447c27a84ed2846168c0e1941b1b8a36dc68a8dc881d30e3c14888d50006084c2e785d50422167c09a80e900da480c0ea8c9d1b6631c40ef92d481d3000c09a85d50b9e167c1c78291089a1b843ec839111aa100c0748df119ee37d42ca81e90f922e842128a0081d30e3c46a8291000604d420187b100460e44295857300ee03a2295ccb11966323c65787c90ea61e32074c135004603a42b94135841e))) (q (ReplayFast.packedGroup 6 0x4a8e02f80630635470e0df91c2a4c311cc1ce92609cc3398413e8e6ea53f1374976804105b9461e2398251230d4a7624a84ba8dfb1a3c37e5291802a09b210cc0a304314a1e2e580b701314a0e14b829b050241ba93fc69d0f7534c62b287910eea34c2706c48f0c0a38349d643cf9fbe0f3c7fd5167891e459a93cce7d1d160a0c74f527586f60fe2931c0771c7538e60f28e38a4c30b2c22e525f847a019c11f525d88e6063406482229e870224756803704453ab601a80889c4f389c75681191e8549669298c370532311a929cc331b1a0a746cd4e199c4e38640878e82a49b36346b28285186543c68788e7c9bc31a4c6f0524391ea238a07ec05f0112004407e51bd80be46f291dd1eb253948e62b485daa467180c24788e3035e383266dc48b19b548be9178291050a3eda917ce4704f23912916d22d050e0a14729522d9fae0a7472352258746117290ac857104944fe02f913ea42741d473e82912079483e1498fb6a3e30dec3cc83faa38f01840ec5187806a0b728bdc06d11d1459e152831b220a037437090c718d145969b492570fa535fe3088d7ea2bf0c8418d868f22b7018c139514d802a034a66dc6e319b6431e86393aca2971e642d45143893e438a62bc6cf18ad45063cf81cf07f944b60d383daa24f18148ba5123801e09b288ed257225609b403685a4a1e339b413e8e9e8d8b0dec6e990e50f8643c2361c77f11fd18be362862f0d8543c61bd90e509321f1463350ed8d8e4b8286ec77b03160f0284dc68b0f513f1e36882e08973036c37684b89f8b35bc2924d57894618446ab4f75814642d27aec4650a493cee2e085a09e6701042c14e2d80be019c1004c95992a23f20b9d11f0b4905be0e084eb0b4900160b9800502dd383686382309c1323fc98982309c0b17042e885389c03209c1a18dfb90da12ba6fbd3ad228631a26facd411a8a43926f8c521213537ae250861101b60c3411f4de58b7e4dca6aec3551ab9378603482709bbb17748704dd98f8a0aa422e4dd388e6094c3bc83bc99b7181466d4dd18d521ee2685c1b924e9033e0678d0a9b9b128c06e92a29b93094c6e2c779078136fe87888349b7306cc9b14d9990ae211c132840d1b3136de24582329b67084c1be90e287c30bdc21d83e09a9303ec6a44daf84a2061c1e04dab831a4f5a6d3c0e30916324a6d1c2651fa1367e422882a9b334d4c21d82f69b2f153c5f94d9384a246aa6c7c7530fe5362e11f80911999361e23986cf04a60b926c1c6110e0535fe22e823f1af702546664d75a23a1b026b9c17b031a006a6b7d0ef095d359e2f88cae9ac7432c2574d61899e14d26afd0cb0465357627387950dea15ec25082a519ed356e9f8823c9aaf450403492a29aab18e49124d5380da09c2661c5a90f32330a6a7d027203e1c248114d4d89a232d26a5c45108860ef26a4c0f9003534e60bb801a9a6b08f487681d89a630dfc3b247f38fe63062696c3bd077e010c12e4d29881a3f82691c37f0eea45a268fc79724bd346e1be801a9a2b1de43da4c7b8be2133c63d85809a1f099479b4d0b8bea08aa683c18b18e133de18e8cf70641341615583249a033c8478f827d1e5133ce2588cf3045133f601f92a099f301a42cd4cf780d209ca679c03d01a933be11484b1007a46ea675d0ef0861339e354874499cb1aa43a64ce382323b2266fc37f08b9336e071823298cb31941e14cd788ba0aa43224cd384a60b82668d20922e9333611e823f00ce0402665d0cb09511d0e239839d0e85331e02084dc9987184425185a9047a08fc3cb806724c132fe00c81d89973156c80c4cb58a1a498c2814cb380c609b2658c36b1fdd32be267853099570dbc7f74ca98b52363c06d4ca384a20b8264fc39d08b9327630884a30fb1326e37c864493a717cc4e94c9785524b8264ac8750959324e3018232991f21b44138524991b11dc06782e29917126c22e4c8785521ada641c03f1f892f2623a8bc8990306bc301823098f717442984c758316161a639cb4704ba00e42864c71899e161a636c4190861319e3228c6304d60fea632c45105c9318e3c9879d0c89317e29e80750249316e23a84b098af11cc1aa8253054a0b7a629c0a527d91bbe37786f30c89313e245917a989712349a44c458f1a4dea200c7bf22cd00b601684009883083c9fb4c3d80b248e236fc0110dbd24fe3bd893e987312349bb48038be6200a33ec4950cf90f3633883cc986b0cdca2349bd821a26f2618c605267130b6234933498530d8499f4029805249e2612c02f23e1308e0a792b0983f11ac4fd48ff8c0a23fa471c48911c5307601892e2983300bc94f4c0d80c24c12605c47726312f262f9932c978700fc926470f892a23ba33dc70f0cf60bc435686e89143083c4504ba188e2089a0a5c3a70295023e333808e968f011c7e34b1f808e471a57bc497182649743ea4a47891e43248628a46956312549f04a478c0a23fc118877f0342168a510c5e10a7e187a500d38f057927ee2f4940293f317a4928940293ef182c31249dd8bd212b4877940293a712c41148091226926060c7822a927f0dec0c8943291ff123c3e548e38c024c8246ac7930f3a500245dc609093a1f52453c463068612a244bc5e727a90f4630290c9218a08c41e887ca8a4b17a4292480383221dec2c247d788ee4db23c6c0c3274d) (q (ReplayFast.packedGroup 6 0x12241a084670f7e1fdaa83c35d22515416171804326ad0be615082f8aa072d1c9cd91d50a6954068998208a9ff108425f545b86e6057ca2d94ff04f64deaa2fc16928be51aaa2dc37308d2057c893945b072953fe24781a729fd443e88794b6a9ff0f5c89343998ece0e629e8c66127a21b52a7ec373297153ee0df826907fd53e68ea9317044553de0c2822aa25b121c89654f58be608a2a79c06703a953c60a7845c9e9b1c443858f4ca37302548dc42fd85420bf2a77c01929d553b60648181044553ae251914b06460762a74c6b505c9053e1f9814e913f11f444f510f8b5211c494e84a30c2208f41f7925f254a036c10787c1029e117404a82d304460c8c8874e2780be389c07f4ee980223ba2a73c1fb04795396008800f01fd538ea2b91c6a9c309e47e054df8d4e1912a6ec6670ef94dae243840906e64daa0a7c14f236d0f261e482fca9b737ac9a354d986e6506e243936aa36712243c1941b23664d4aa64c5f50302532245ac8b511c5535e3bd934ca6530a849944d5b835e46d21c6c60f1ab50e2601a81fe843f082c1c4838d043d033e23b80ce930317cc23b80c91301535605192b10a49368e2048da2a9a7183c8f942ff89320bfa2c4d2f72736475458f93170b1153461228fcca7774eec25d537b891218140d3937b04613b2e76591d51f75533e13583fea99b156c7e047f78dc60a843fb510d86e64432833c2f520cd532e43593a4a993032c11254c78376080aa62c461095d52f63c894bca9871e442b2859ea9831d9c3d954bf8f221e6c9c054bd8f3650023afc6910ebd44b6419885b225952ee41894b98542119c3f654b788e24ae2646c6d1191944b61b9840b22590e660ab8398a96b1e7c3db43d986e611f4a3493fb07b152ce2038cca913f101c44f54b18be2133c29c54af8e223fa2a56c2dd0d5e52ae33286d4a21b11a4886946aa953006400b8100a94f136c02454a58f2e47caa51c46f2675528620583daa93f121498f549d88d2057ca2f8c2ca9371e9c8f95499807a0652a4bc7630ace0e12a1dc48f287552561c183fa992b120c64a54938b0e17daa48c0190026034aa47c01901a537de86490c51bed506e300941a9f8b11947e250eb86e6101c875548d882a4b94616548b8f3e1eeaa40d1570f7510ee21d837129014d7e24a935ea21b05a488645798af20662a44c38107f9521e221944ea70f1a1c322533988820ff23aac49b26710e361c6838b0eaa0af21c4c467071127ee9c38d9f13f552168658c80a9070c341b5431388fa229a04ac31301294ca624286e30c024ca21c4c8251056217c4228388a9030fec13182f8871310ec1c482bca44306ec91051b589121e0c8da88e29bc34f940dd8de10ae551fe134831aa8fb0b7c01f947b8cbe097a8d4c3830ee646a2a3cc03904bd0bfe86490c51c1211446fb42fb85fe10e417d54778f3e070ca3ac8e722ba16926b0c54f1ac151cea1985d122f14db6122936c913f51bc44f54718eee1dcc64d546fa7f612a2a36c7770f7951ae23485e702d2086aa34c47d095937de2478df6a8cf00dc0ca4c81890e3202a32c55f23c5518e0d98384a8c31a143d44fc9808e3f22a2fc82910aa0e529b5c1af0c060f6c9b58230a8bb0d648cf50eb895243ac1cb545b90aa20caa2cc05f020144368868398a8af004c00b8088a8ab1ddc3225453881241d29b8c2e305be4abe01f92ca9feb4abc7fa4ed1807e00f41dd4771a6e221aa3b6c70b1da118c63b886310ed90afe23182be99371bdc64d5451801e065aa27c321063a01a48d1544d802a003c06a43d189120f44412544b8c0a123c1185449891e0f42634c48f18d1511e952849f288e12f2a20c49f288116262f885390ba21622a23c30d01b5511623a943ca8833d0c07d8061047150fea128039077550f60c192f9274d50ee25690cb224d34163458d05003539f61438e7ca8730aac05c9280a86f11f4254536181ba4d8232dc65f0cb60f0218fc6e101ba0c7aa1ac55f2867133c89854318cc21b5aa17c18d04ae0f02982c69d2609325664a87cc87af4dac1eb5337a75a123c3029336a84b0eec9c7825ca18f431c893541d8cca1b5aa0dc7830f9d50661bd87790eea319a8c9c7c52325505e2af94158be2133c2c041cb8396071400d540fa80a01b418d540d8be2433a1e9c4890c0a23fc1e9823099bf1f0c66f5409807a00fc1e0540586420c6ca01c68f04e5237e2f888dea7ef394c723827d1c894bae2518d8a9dd3003c0804e278022022204ac09525d5386670c8e270216044c7744dab8bea11d46d553d78ace176a9d2c463095d450624d914083231dec2f98190a5f34e3c97c83ba9c13181424790c9218a38229ccc49d27314e3e1dd8669077d322e1bd8c8a83230644867537b9066208c0fa5377a60e047a9b9c483095d4dc686288fe8587367c161536d81424d9615082bca6c3183c120534b8d521ef29a4c51b18394cfe24a823ea673183c0e782408ff71fec47d53359b3e0af2996c29320c537866f083fca64339c472f82931ced4c6637887d2a1db1bb487653138ba617142c151098a424422916d22d1c963f441448ff4a60b1a4c3da52e5a1de12b2958c4b3024945362f392b0a0833ab401a914c9cc3398482093611d0939867308289052a40ba971c4870dd5230646488c0a5ab179c23292b182c2086a957c27d1fa1) (ReplayFast.packedGroup 6 0x5786a2b819a8ed7192c3a9869b117e236c3b54e0f917e0f326f1d5e11aed1bf63e287c1060e1bf2670ce0f1bc6306467055f5a2d61eeaaf9cdbd053a3122af8c7411a6557be3e287c30c8957b632f87c50f861a8432255eb8d3a1912af3c459088e579aaf4c5d70b8a14cc09a8530abcf04cc09b82e2abcb4e1c335941d1aee0a046cd55e38bae171443d919b0a6d57861428dbaabbf1ab438486c0abbb1d046c84c598f923162aedcc2f050630ca9c3c65f270d557e39d86faa83b1f143e1955e8d7f231c35f4c898b221382621c7290e263682074c7c50e0e1ca43908c4301d2312216dc7c52042322416d941ca70f1f143e19386aba704a48dd47418e82574aaecc2871af1575e29084caaba71f14ae955d58f8a1c1c3848c492ba70b44a0e55d18f36167aae7c1f10b6957363458704ab971f143e1866b0c89193e327856d0a36131aae4c6750cee35c2ae3c64b0c92377aae2c54d25d9570e02c924eab8332fc66655bf832e4ecc0ce55bd8fbe4dfaaddc42928b956e64cd86bb1309139623882228003146c32884e50002132aadbc3ad23a956d69fb829505123eda65ec037197956ce237835f097956c63718400ab5f154c368874aab5b12042ff916eab57125c3ea55a98c16125411e52af875e4aba909c47321c6376437f4e6da4260a1413c8e6cab4f1bbc3a555a58a6e17442c7522f8f2219128cdc2cf168d41460f485930b6933f61678cfc85fb121417e48cb8d02466a452c5210056232c4524fd1a45e3eec7e8827b1c95411e828856d208d543e6b790b29d2b17f4a87937e9d1b3a342b68e949ceb09e473a55a3848a105c81f55a18ba2170c2c0559fa53a12fc2378368ab3b181c9aa559b8c3a3f0273cd59b1cd23a4c13c8e78ab37566c14882852071566e826827b20e1566614b8291208555362fe954cab2f09947ef55958be21602934c56d24d1514600b9450aa9311b4aa484baa66317ac99855938bd616042e48624ab2310b49a5558f8022003c0429500ab1b481c118558b985a481c3555589868a4e929a6c37b083a4d32ac3c49f0c224a94ac2c23d03663522ac1c4a10fa556063508502aaff178c48d48678f7e0a844338c38aafb11a410d5221884248828f8c41f23e108662f482188dbf083c36f557388ca55ca11ac487046955ee238929c9b7305e46dc493f88ea24fa9fac5eb13ed19f6237867c88af11a49fa444588ae000c35c844505c5195624786549403119c500535988ee4d624c6c067131927e623589f89ae711d46b98d1b078555e62448b16aadb1194ab65079851e09dc83c417f8ef6135c0bf8584aaef120c23f847d164955d6235821caae711ac57750dd88564372ab8c015001e0362ab7cc1f15b555b6972821ca57b05dc95e556b8cce1372ab4c5fd0bfe24d2ab3c4810d55559603691c0a31b12048c64db781c636da70ece190222043408a8e1caac7047408d8e10aac3005400780d0905f20bc30f555f8d2a1912aaecb490b562d32aadcbbf0b562f12aaccab92aaf16ac55a4cc78bfe209441390c9115608cc08a861e8a5f14bc663555587ee167aaa9c77904a619b2aa8c5fd22dd553e232916eaa1f543c47d554d8b9e187aaa5c33d06922522aa4c449087e0ef2aa3c1830411551600c801301a9550e0a681969b2711cc16f8d9305c5327e7308c9f1b3630ccaa0c2891ac949662418400a4a74964929519f88da467aa9fce491fd254f61448fce9917084464549dd88d6277292cd259052e0a6c6dd4e719ae612c2737ce711cdd54be232821c94df29bc1a4952ea81350248dd52bd8ace4af2a9dc5df177d3a4674889fd250716bc6024e918b6239fe2d589fe98cb011c6324901920216c44974ce39cfe338a738d2831d220a0c14c8e709d234a0c73b827f1d2154e613a859e9413028c50455378bfe1ff411740c18182006aa9ac66526014af61be92bc918b18e44625533890212baa98c5e30bc22952a97c925067a29baa96c5e113093fd67fa8fba82ff05fc00d4cd788e6335a999c5e30bbe2992990c43f0fb137c66f890a29a7300f469c51f5904e307a831c4732665331e3318cc69d5711942318a269c4338847558ecd02163942755c10f02263852417c82f046138867938eab02323882508c0a501422842825c4811abd327e1d48c9ea06f1f041bd91f4a06340dc825903104fa0a54990504ba06e0a741439320a063398c1449030a06f40dc825827905224c82825d06f04f63a4281bd04b206e0a147334c6588e601040228c649cff39fc76681171ca139fe08d811d1c29338e7f38ce31c9139be73f905f20c60a747374e7faa5a3a141438e7eaa5b0a241429082aa571014103527580ce01a493a55158bc22a92560d515158154a62f08baeaa4f11d410795259a361172a87c8690c3d2b06a878ac1067e252aa8ac3492a2929e6033805f0409249e493834914f1249e4938331125529e61998a788a570314295552386622b22a90c54115f5547e2ff84812a3b187c417823294df29bc19f892aaa3748241195353890a4d4aa8cc5e10bbe2f72a8bc5c102a95456198833d126d544e73f81ef1ef154462318946997f005465f550f86660ca449e550d8be6302aa85d46b240e3202a84c017001e067211ac603035e08d2a2ac77328a9414e60f90ef2749413e82787c920a527ee05586bb13f50be619482f88fef))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc0a2476b980a193a35fc6bf02090fb689083ec8d7f146c323870d0d5a0f3435f88be8dfb0f3446095de87db22fc95a41458072041438686ad0d723754328851b028a366c1f6825d19060ac46488c7c87db19a46ff81051baa146c38686e10d7214f4af485c50ba616042b6874517b505166ea86e1020a14f4af485c50ba60c9c3a481450cd237fc2c0856d17b50516082853d2bd20c9c370844f283a31cc6bb910505de2cda082c0091a56051408283ed1932379a1f6d3870a0230fa082c1451a56041400487c50f860fb46e78de70ca2197c37e92e7025a333c6f78c1910f2191433786830d0a37b46f986ad0ea61f9237ec0090cbe1f143e186451b6a1a241428d7087db4e1c6978145828a34ac08286fd07da1c8438a84f7189a3084619463380c2496a1f6c69900120fb469384f7189a308492943ed8c6613dc6268c2118660fb43f94633820a191c0048c3f0c66448445f869b0ce657249328df28dfb051469580090ed637b414d82891b2a1bf46b8476b828a34ac3b58d3718420fb414d95408ed70514695876b18420a746e04c218f8a1f04346955e8ed701d43a041459a561a643b58cb71842051492948db9b62370c8ca83b91991051669581050ed630843848671196e051414e8d1c828b0414323814518760414323912111b60b9c60d82cf190647543348387194a3142610c715196e19c408287090c8e336445f91211a3204b41f68ce9187631441738c19183633846104ce9825a44840828647051235b46c082e7183231ac6608ce1859e56da096c7c30259336608286470d3532de0828647001213dc6e78d95079a22fc89088db05ce465463b8ccf059e0ee48ea8def070e32962b68630980b4484707476b9a561c5427b876b053630ea1f6c5cd0ba61a5488f807124920fb4986476b9a561c5408287090c8e2294602829b18364abc62886710ada1dac62a8283249630ba602c3270e831a6492947158012349a319c0091b9e17142e9916b1bde306466785811809041600481051b9e37a433287411b2a32dc6f38cd9187e00e412f8387194a37b438a82991b6a45ac1d68def0c66333a652ccd9187e54d4158813518ee00ac65b8de70e8236543998c610a2e461443e880d18fe329447282831ae1336665b8de70e82335614d8d94996f1d046ca86650f8a1f0c2808c3f050235c43448644994350b46f64105a70e04146fc86650e8250746cd8d770502326627b8c46820b57c464c941d0cca13dc0824c999a321fce1418d108c67192c60c87f3224218cc0a24c919aea0b9a37dc7c508b2113c3e086fb0e021a3c18d4c8998de0a0c6354c618f8a52aa004d5ed00113176af58bd491b31a0c32246dd8f8a199416886dc8d830fac46c40098012137c28142e78056575a000c8bf117a44848c58000801357b426f80090a1104b633483b9075e4c4c3be410598920a6c6ce4009abda00e40968669077245ac12e8d2f020a192c0048cc9050e0a646608cc50e824a241678cd519b231841e6802b22110416af68039025a19a48b58d2f0cea09746d895dd050e0a6435c8d6d1b22579c9448d0d1bb60f3445e918b1172486467a810519410026af6812d22d634bc33a864b232a21e4890918b117e22e434d800905ce57f46b48dcb05061c7465b8d8c85cf32246e34009abda00e4096866925960e1c697864b0cea465489088bf0d361c1c43c918b117215bc12e85d70b8a0a640f88009243e18541738da90e8204dc16785390ab50b9e14c82872bfa35946c487410e3a35e2004c1f10b2200243f7412dabda34bc2e985c50b0200e422c844f0cea571c0968ddf18ba22e468182e70d823e1c6c0813705063692173c12d0cea174c2e285812b8e377c62e88b91a0600e46e18287053236046d283f70e8204dc9448e031a1a0b9c7034c5d910e223489088c3184a33746028dc3050e0a646c08da50e824a2470183cd1c0d30169a083ad2bee1994af39316825b571c33a85d30b8a160426f85cd1922317409681a10b2622e42d0888d11861a6c64c8ce1180a0a0c3938d88980b36442b68c0499c3571c33a88b9111a230c34d888b228a221c89085930ba617142c08741026e57dc670871d1bae3dcc66a4c998cea22e444688c30ba6137c2e681a10b421f0c22787c108aa0fe43d4868b19320a1c1418dc11b1a0f3465bc7411b7932666b48d6d0ada57e2096cc5d1922571c2e985c50b0204b468882871a3904b633a80390f8a1f046c2812d19d20a0c67d8ced026e57dc65b9195224222fc34d83cd0e0e441c67f412d8072116422787c11f0e15640968133026e0c6c38095fb18d632646b286351af957ee1418d189b0b33d46b68f87050604dc6c84cf18b223612648c5d30b8a1604ae38cf118bb57b43d946c180c63e1c1f5812d026e501465942e7ab8e00e42238455079a1c2490c86ad117e231c64881f7077e097c12c863905620b3c17386c118ba14846504c91889e11541fe8c91060a32ca678c67524ca1a4c1fb95fb117233c414c8ced25120b9c67f9219192157ee2e984df0b9a0fdc2d092650cea2234461869b2bfa57fcaee856d2bf557766d88dd705325772affc6750e121c84aff856d1bb64a246c855ffabf23472afec3f724ca33c414c8cfb19da1c249448cfeabf7164c6024cfb99da1d0467d55f983d63e7a37ec73b0df957de01c83ad03fa) (ReplayFast.packedGroup 6 0x1a646cb8bf5028a1f045ff851701663f240bf82e904d62e4c3c182db0236152a0bfccb316820cc48618bb6828b36542c88da880bb14f400492ed2bc619ac07481050d322d1c02e8c431b2e05146b282871b1a2fb48b593411b4a15c4662414580122d1c08286990a7a4bb4af1805d1b2e310c33580e905060fb48b593411b021c54660405d801219acae5868b0a7a4bb4af181050d3201740a2817f07724d043dc405d8b9a002407484f30ba6572c345859f0a7a4bb4af18105016619bc7e48387168e01748b583ed08a9051600480e90a7a4bb4af181050d3215c4afa814488ab36341438d6487db0a0c14c8d6882ff33141418cc0828b36941418d8080bb01747018da50da2051202ec64902fe1ca40a2869b0da222f46f48d792042462c02e920082ff36546b28da900ba1d4c90091a70edd05163948c03050633c46b8410581d2002427f8d2e81d302cc00480e9028a04140bf93872bca21ec6fc417f8012572c6f48de710f61a246ca82811ae104160a2800901d202cc0828de910f63352082c17f0a7a002408280091f920514335941d0d320fb20a2c00901d202cc3358c49187e21ec0a2417f81d20024335817f08aa30fc0a2d387028911560bf80e900121154af28d95052e36d222ac74102ff03a405980090cd621ec6f48dbd270e5074aec8df881d302cc00495cb01d221ec624817f1b7a57cc1428df90d1235e20bfc0090a7a0416af184c125d903a626f853d001203a4ae586890a1503a600495cb0cd605fc0828c3301d21c6c6238683189904160bf84550e521c6c3928009020a572a22ac17f0012572c7e4845507da366a22ac6831b421c5c6d6417f81660024ae5817f08aa131c6ce8d9b026a1a0c6378da125a6493497381ef1989131e00495cb02fe115426381058d060412263c0b3050235dc6bc8d7d026a0a5c6358d6925a64b9c0f78cc088ab11642278c33185e311c341831d189a0bbc34f8b4082ff1a640048fc907da576a0a2cc33188e507426340b38bae1a1435f80b3188e30cc26386bf0d0a02cc623871f00121ae42eb853d2b9619ac3e287c30f82465c3498749189a315462c8bfe816700240598b470d72116422385d705c61afc29e84550e9e1bea059c009168e1ae422c84470bae0b8c35f853d089e05143a4845506422d04059898f06663462059c0091f922d1c2e285d3018e02cc03e817f25d911560048fc9008e11542e9870c8e2b15c45f6470d80be049c04891a3011232b468586dd9a72055235fc0090bae1a14ae5866f0d324e1c34186890e2a13fc61f8c33189a30bc35682ef11a646722ebc6850a7a0024ae5866b0f8a1f0c8cd95e30bae13fc3418c1b189a147c3868c5c8baf002429e95e325da466c7e484590bae17142e986bf0dba142c095807d013205fa36ec6bf00123f2429e95e325da011c22384550982142ca6b8d0d1a3a34bc1438d108d7f002429e95e325da3f2433587c50bae116c2e685c50db91a1635c853d0012572c7e4866b0f8a175c22d85cd0b8a01d434286bf2bc61a7c976850b0dbb13043af91508d7f14f400495cb0d7e4e1c34687488d7f0024ae5869d00ea14f4285468580ea14f400495cb0d7e1b74af287150a1617342e986850d12167c3b582811b2a36a42c88bf48ed717342e9859f1ae233c45fa47259b420a046be47158e4a1c346cd86831b411b76004853d2bc64bb426086bf2b9619ac35080750a1650746f146bf8d3201d429e80091f9219ac285941d0d7e466c1f646bf8b9a002433585c50f8a175c22d80750a7a1a64285875f0d723f2429b92ed22a21306004866b008e17142e984c08ce74d042c243ed80ea116422d844f24a60a6c64f41458e3e1c346fe4105850235da004c00900ea1c549c381050a7a1432096c7130d350026082853d2bd200243e287c3025a197c9c38dcf028a0fb46f4851b18b90fb632f81050a7a57a43e287c32bd631820a2c009025a4e1c0a28d95020a14f4af487070e4a31846f44145825a00249c38c3f26060ac46e7865f020a14f4af487c50f821b746418de918ee194428d82e710fa23240a287070e1a32820a2c7c50f86487446c8dec825b1c540a283ed0259131e1418c2e87db0fb469981050a7a57a43e287c30cca1b74a0e86450d1a19ca1f6c1050a7a57a41f68dd70cca1b74a0e8d91050635b21f6c671020a1c4c325869b117e4484920853d2bd234cc09a86650dba5074644412d828a041429e95e90f8a11643e1844f0b8a174c6fc8dd5188e04d433286dd18fa50743228d9b0a3a35dc346811b1bfa0c74177894d09d2021c13f8b35138636ec2d6812d0b022cca0a2c14507da34bc69084c700ca5074334911f0d2a13b493585cd0ba6492489b44c7820a146c38f86b90a7a57a43e287c30b8a174c26386730d1a191433486bf1b0216042b6874f17b51afe33b82830c9e3692339cd7d05063682263cd37020a146c38f86471a2219dc14387c30f8a1a343228669098e4b048c244c7805e00ac96084c70ad615b46428cdd11b604c4afb43ed828a04143e287c3188e313461d868d0c8a19a462883ed0c9f4ad445f91210c9d0fb662386770ce630bc62a807111d2166c9294145820a05146238c3b0ce21afc619876b18360fb4920476b820a30ec64186690ed6314235fc105028a30ec28d870d0dc21ae429e95e9064e1d245f241459a42)) (q (ReplayFast.packedGroup 6 0x36da477c49f11dd2e96241847f174a33045904f8d8bc21504ad64f73893e03dc11c4c498c2231227b3c7950df2560a7b1c0ef21a13d8623885ef26163a1c2584f47847e497c4e94ed18ace071c2d14e938f4a1e843224e87ab5237b43874e7781420b0c9f34e0188ca028470095749cdb1f7c6bc424f854a0c6c87a824f05b939a621582029ca71824ad54c4388ca310c35f4e478b0a50442c04e0fa19242c2705c60d0fa1381e2f7931c9c0717bc9b74dff87d632ca16cc2cb05b211726fec6090e0137e6042807f003537ce3cf81c30b4937be33a864b0d35133601584cc9bdb024401e90d099d708fc633c43f045122ee31f841f06f6190431c8c668eb70d0c67593d48aeb1e6445d42db8cae15bc16d44b38eb615d43be4113a02e3cbc0898e5a823f047c259821c9bd31e648ac4de789a6032c29943b58c0e49da16bc1b5037e0302130c03f05ae0ed41304de38d1e0c1c1f1826e9bbf18343cb87d09bb7010c8554dd780da08dc1fa913c8c2f185c1fe826c9bab21d46e7c40728d1372e5b48ad70d762dea6e3c40f2875370e344915a9b8352e44364cc7890211942f1821d104e331c6fd4cb7882a32da6dec34f0a8a45ba6ddc499054a0dec8728db3042a1114768801b24ea51fa6dac45108860eea61ec08d18790b0612282c0818302d40604db1817a42da6d6cf8b1c9607847b04cbd997a006c0588194849f1994a054159849e05626d4c01323d11d663ac94949b4b54fc6d28e5305023f5a6d2c29b0506391a6d0c413067a10c26cec41d2591366e20282fe9b2b0d242184d9186961caa255c461095536361a193a49b1303dc9f24d85984e21aa6c0c2a506a60c826bcc4611af1309e86490c52162309cade4d7d864e0c826bcc415095935de30787169aeb18243e846bf88ca1afa6b8c7db2b6134e63ed8d389a4f12446934d6d8836453a6b4c5fd1871359603a86ea9a731234ad84d379e8e419c84b4d33892a56ca697c0c305b934ae2ac8ce4938717f44e14d2788364b7a690cd212086413414b8e689a433484749828d21093486acc828b1d0d1aae24786aa99ff43c413d829520f930be6178fcc91d723ac67f828b051e09dc8374cff99fe09e49964d1d8d521eea68cd3bb097d219e2468866999f39b47fd47d3892e1f4a427c471109d312e35d8c4a914b1944452445988b2333a688c28d04ee0a3c73b4d0380120b7267fd05f04fa420a67dc0f70ea933d63ef925899e309947c44ced884e4e4a38bc0f70e2d33a628e851b1d9d3386240958899bb026c09e4cd988fe12ba66ac351247d333e00482de93f711ac4fd4cc988e24c9a3f2c3510fc912de23884b6998b120423290e6998303dc9524cbb869e048a65bd5672196504a652c5e308ca56b2650c42d097e37acacf4c9f892e4eda62cc4a118b132668fa88aa99231564043835b02811306251832288ab130422a4c89893a108c3cc933926793216245958a98fb10441228373293931de004905c98eb126c0dd92de98e71dec63a4c6f88fe12a2635c245067a40fa630c55b20213176903946a98b31bd41904c558bea03141154c3f88da30fa628c4a327c131362fa93c28e7b0dec24e873c9893128c6664c47810e0822621d0ef043530fe1bd841b077d0fe61bd841b09220fe261dc495273d30de21493a298671aa43a74c2f9cba09ec7ef4c2783421dfc2d24c21a00a15bc7b54c1b88da10a49d54c05893a47c2601c0872a8d270e2a0861e91b7068485848d98bfa56f2469c35122292326303859e91831df43de483b8c0e1682417c49525e91fce213919e8fcb124c41d476f86c64d1a3b5c60b0ebf17bc3124753893e4f823a0c5bf09611cd6237937c8e4b17fc243882e8e2f127c11f471586aa4b0a386c46d2b751a1624086848aaf155c31446fd89460d8c37dc46d09791afe24184ac8d0b106425646738d161cd490543e7a58249021f1c3e707c519260998eac8c5f11c49c442e78ca20b9a2ebcf270c3a3cc22a5c54b1f1a1654805454b8b2616447cb45278a4e3d8c2b68f668a4f15c42b7900089830a3c26044c7884a080a260c4550526420222ad0a1051642321f6d2a726910b6e01884cc80bb011c004942325e1002602e8d2b07da00247e482db0a4e1dec97643ed88aa13041f680091f920b6c1d78b47056219ac3e284590f86111c3bd92ed0a2e14a417195f3053a0a1c3238c2f232e3134aea83cd11824872260c00909f634ba1f6c0091f920b6c1d7845507da13ec6dd445589fa00221f6c0091f920b6c1d783ed09de36d21f6c2db077200247e483af199230dc0f7866b0f8a1f0c02983ed1b8e48443f7888d0ad6230c97682890a4e35a4af99197079a37021f6c2db00123f241d795cb0d260a246b442db80123f245a382b105b619ac9a085c50ba6161427e84fb25da145c2938d2f184e1f143e183ed1c06191c1448d81232e1bf470343ed885632ec2b881ef13f90b6e004817f89f61ef20a2d1a50c61041646083cc81d3191c34d88c10c5d017600480e900ba041434c8fc90ef61ef2074c05d01d2002433585c50ba645ac33940b3883e454202ec5cd001219ac07484f30ba6572c02e86930b3e2d1c08286990a7a4bb4af187c50f86465c6cb8c4317ea02cc6f685911c1502ce08280090cd603a4279853d25da578cae5805d0d261f143e191970b9a174c2cf8c43168e) (q (ReplayFast.packedGroup 6 0x19ac6418ed3022a00ec12e82b10042407427e90170e3e19d407441158a3e02be27e901680bb008480e83091f9602bc33d900b0cea01742c684fd202e1ca436084e080bb19ec05783091f96011c02e8f2f004213f480b901d0e52402c33a81151f2e22e4360c88d11864aec814916b0d81045680e81151f0e1b0208ac1150d830a647fc4115810e1b0408a467b89e602be0578e5a86130084147901c80bb008480e805d051e3f2a02ec66b008e008480e8d3b015e396c184806300ba31dc805868f00b24094927863511123b4c46781350cf64082184c021203a04561418fdc815f008414d901c80430f9c45f80af1e5e01641848fed1ed2045401048af852e3fe2010c4df1a7613fc72d8021050207bc7ee80790ffe462c271854b00da480c9748ff905163f2a442c2791ff11d0e1428fdc86130c2427f8e5a861302bc7b4802103de0c2427d8f2f00ea044c1f386e9809a01e43ff918b233a4b447ee91ff20490c267b481ef004202bc797804d00ea0c247cb806f00da402c7ee84fb02264b3c8ce43099ed207bc01080af00ea068410081071f9608dc13d8fdc846f3cbc026807500e213ec805854b022648da083c0751e5e33f4769810b09e216942a5890b09f604ea057cf69015e003c033805f00d601a47cb8e5b20163f740f080210dd23f2c1408fed254251eca368309110a232a057cd3d1a7622bc7e584f120164ba47ee80471ed213fc72d802103de23347f68d6b19fa4a84a3d90211da60ac416682c7061220043ff880b2316232c2a584fb202e0464969851f204a02bc186808b020e08dca92430999fa3b4c0288d3b050a01e47fc810902321d0c1849016919b22bc7e584ff1cb634ec97488c785023f7245fc4fb202d22be37488af1fb922f64729024915f486c7f684ff051a396a374c4ff04f6396a356d19d20150f9e278900a879b0a7472d4305860a3fe2000c0011bdd0c161498fcb0c5a40849449025026e13f48cd8b47079a405c76982b1117e147c4638646826f1a6480183e72016140c33a81370d5a3f749449025060a3fe41498fcb0c5a40841e688bf117a44848c5919511723da43198f96860b4a2481286750dd200dc7b4919510f2462c45c92191f2e3cbc1828dfe8dd334347c381df03fa3e5c7cf856f1ed11ab633a827d050e3f2c7fc80390c5a45ac7c3902120523e5c2b688b91f3e221c0f291211ed20b9c1d68ed3059e3dc21f3c4f7202e0f9c7ee867704fa0a1c7e58ff90c5a45ac810864f20510f9e032864b2512457481282e90e2619c41f3869b1da622fc45e88af224223348ca86e91ed21ab40fe90211ff204d41498fcaa8db019c035854aa8d31e4c1c183fca8b71a9ca36543b86aa43d2633c23b047216fc63341d98026003c0ec542d84264dd422254238fbe2792a0ecfc90a69115622a8fc0a8331bc42bd53bb8c1a4eeaa08c57b084a1e6437686f128aa1edaa05c46510d621b486488272162079410d53f7893211441c190b687b311841ec50eb88c243aa9dac41f276936662428d98a6b31e349ac4caf8be232ba16cc00905b1379e2fa8de6996f118465b52f180124bc26edc0091bb530ee2368c3aa28708448a146478c8e577a9e1c3612b5d4eee0e1949a989f17fc62752e980124ba296dc00925b542ae00490aa9f8f0d847e34d698fb635a28c2c425230918ce01b86329da3183c76847d989421f626b6c4911ad91cf620f873ca56700249594d358cbe51e222cc44708b1325e3658c96843f11ac10f443ba4be34d221bc437087534163498d0487c312141f044c9805e13221ecc40707b14ca62339328a1d711f487553b5893250626ccc3311b3139c623a8e70913f118444f5261801249823a1c0090e851b1620f86c4a5b3002496c53ab8856535a9d1c42529154e4e3068e930fa94e1e1c18764819f0614067537d890236328fdc49706453d8e8fd8f6325494d266c593cca65b158c2c14c8d854a3232986c32d1b7d4c2e86e8b4718e53f1e0638fc6a5eb128422e4d2f88ee34ba972cc6905e24eb2957c1af1f3149de2f4956ca4eb1204a598c809abf119424085ff194a12bc0878d5ea4df038c798526b880e27e292dc4652a1d494e2419252a4b311a429252538fbe5542291c6bb0a453dd67ba8f5c9ae315146b84dbf9a6e038c6df524d884a51da925c4650bd2086a920c6e31c19487643a8327086148469da8620879f0f3c8165209904e115a900c5ff22e947c619584a8a3d3119497292d4863f31a418f93ac9e7b17fc2f184ad2ada21ac439809b219221a4119861f01ba14f409e4e678bfa1f32175d0c510be0bac3e64d378bfe36da177c6e11a6e0bc41778f3c8bcb20b42f24caf8a9e32ba710c2831ccd03fe07f8e20a34f56d49fb8fd704f63f0a8d2c7832835465e20b945aa30b070c47351598fda49ba8a8c469291944de30694a4a22b15343144f1f8216397215dcf1f05763caa825d04b086144360f58e3aa2130dcca505107880e5362877c40722193abe05b80c9003538ae230834b082612a23ecc6f50fb13876343920c9c33386470e95631c56045c7574a29814a028c51450e7ab72251a868c55b09f614e2865c9f10a8a241a85bc32128160c6a850d06f280942162a28aaaa1033524190506f802a003c0695067a41208c21dfc37b083a0efa82ed31b0ef9400623f832b20a5358e24083371ac6) (ReplayFast.packedGroup 6 0xbc7b44031a0524a9c60c402f9ff207c480b80071fba00bc13f8fec805f0084801856f005e001472d8cfd0c5a33a40b6861d205900b67fc80071fba001472d84f920161a049818d3508e600848018d3d077240a42b695f91f2e0e44606927b191500960028e5b09f2402c69a8387000e3f74010900300c201fc7cb854b0b4a4674443881b247a3da49738d091ff1008e7fc800704f23f72002c023000a3fb2011c007118d00160038fdd005a3fe400292e704f63f2a002c0071fba00848018005204219447b492fb10f2462c028827b1f9633f4769802503de220c40380790232008c80b4005805a3fe40038fdd00a20084801802504f60a047e58fed25ce04d439f86d905a23da47698387075e15bc0f790290b0e306443f8883103a201c0028079014204244dd842706dd00b60038742804713d43564007800e396c0238fcb00a6011c7e58031000e396c0118f692406022c3d88f9710fe40a40a3881d0059011e02380071cb634ec0268fed022e04447698f2f007e01a4855404d808e001c72d921b19fa3cbc0858ed2808f011c01880071cb6008480180231ed200bc027921b1e5e013403c8805228a13d4805856f20a24b447cb917b2049014e1488ff8809f3fb40238031000e396c010900300463da401784f52016014c03c88012242001c72d808b115d011e0038e5b009e011c7fc80af00463da40109003000e396c80b804f008e3fe41488fcb006200bc90d8cfd1e5e3b4c026808d0a3a01e4400880b099202b2027d0171cb60474089921b1fd9011e0038e5b24063e5c0278021200600c40118f69005e01e440091211832041a018c0071cb6008c7b481ed03c23fe49018f96800f008480180231ed200bc69d92b300c63f2c8ab82e900623b4c0038f2f0a02405c08780471fda4a2481284f9187a402a023cf2f1da6405c01090030a3a0ad463f880d10fa00a2003c0311da634ec9598fcb243623947f69025000e140480b4007856a0084801811b0e36001c02e40318042400c69d92b31f96195c03191570d12456c24c83c700463da401a80312436239418781270a8e13e4044900b036a3e5c02d804680633cbc018805900bb13e480540599f2e015401090031a764acc7e586570d12456c1e380231ed2137c023c54b103d00c601090031a764acc7e5865700463da49018ff909f2402c61288790516462c7f6921925124092011c689004234ec69e80230b1a00c40238e5b00c6456c01b84f922ae12642a5814903ee18cc60683f10036263411f82ab0b9216fc2e5845d0132088465e90f72301011e01890170042400c69d8075004a011c7cb804f00b23f2c9738ddb07723fe4034902903ce044c329807910024484265851b0a3a408409a8ed280b300c480b829100ba3fe2023d2031ff21a240238d528063008c34485011cb613d42a5920300b2354a011c023006204542808e5a822b008480192031f2e022c43f91450f6240a40f4856d0b69022e01090030f62481481440318042400c01192e71f9600c49018f970116396c27c900b00b6138c44391210b4e041e3d890288117008c9738fcb202e017601090030062480c7cb902d0f62187481481e924d1008e0118e5b1ff20174805804722b901760118e5b1ff21a2426f805d1aa63e5c0f382070b4a27ba02ec0231cb601667fc80479a7634f414882971f963fb402192a128f60c0c1d190e28047018c01b915705d2008c0a4863309f2006c08480f12016022c79780592452138a011c06322ae0ba4344915b093234ec9598fcb006e3fe47cb83fd03d60e0400d808b0a0213e480b900b00b6008c797921b05163fb2011c0212006138c4438889111644844089145183a03ac2a085b68043008c72d802109fe4072010c0231cb613f480b805d2016011c7e58021111a230c1478fed0c9a19d40838fdd251204b48124107808e43ca010c0471f96008c72d805d201619d401088b92b863e5c797863302560a3c7f640478042011c1dc9028808f017480586750046396c0238f971172223446184fd202e4aec95a8729204221ec7f640478cd6008c72d805d201619d401080451a7634f40a4806103ee32b404580471fba022412e825f25de04248d083a308ba0fd46eb8cb31e5e0ba4a10404780420a1c0238ff880bb008c2798e5a8047008402e901d00463f2c9738ff91a7601140838f9725b61d0a083c02100ba40740118fcb25ce3fe40f980751a76068410382851fba376c0348107015f0a5c7f6402380ba40741f3802300ba407403a828d04f60a447f68fdd1ff2486c9018f2f09f63e5c08981e9046e1ba202ec0af004201741448fdd022a402c33a866b06124d04976806d1ff215acafc8f9680bb008426882951f964d0402e430986120a6c7f643098042011469d829d052a3fe496c8fca822b34ec97880af852a3f2a023c66b26810086010901d1a7602bc72d8047201604547e592f105123f7208ac021203a02bc074c2951cb5011e0578e5b00424074023805d853a3fe2023c021203a19d47b480af1cb601747f68d3b052a3f2c02387e9205215c47de82891f2e3f7403692d8815f03a47e584f32016008480e86750c9a01747f682931ff2045444688c30d3609f47ee9289204a1c4c05741158042407433a803b00ba3fb445c8f971f0e04acae18f2e81d303a4279900a81d301747f6862d2042)))) (q (q (ReplayFast.packedGroup 6 0x68469349bb86be4cf2485c4d327d123962f880c109b64a2a45cc6911171095e12b8dc491bb068489b48cf8ef6505a466c6a50e9d231e3bd8c3e917f0d749a348bd86ae4d1a45cc4ed22c601ac25348af8f6a1a8c9c38644914b51543da86a323521912446c42b11171dec9a548898f3648ba2b9c49508424f940dd9309097e07fc220835900be185c2b94887865649aa442c465035e180c8334883837a44da271c47f09c5202e24a860f101620ba1fac55128e50886110818f089e37b44e9806b07e9090630793f1048121fe3bd8d0690fb40c47378361168d21ee35487bb297a45ca1cec4cf073921e674993931c16128434686fe819702e4065801a903f133c2a895a10a652076113843f27c115c62f981cd27e244d42b8481b89463d8a408c04123611d0611393cd088210fc05e80b10e811ac662680c50bea53240ba86b0896702441008e2d006a006a223c183257a4e9c6d881c100f608020f0c1e127c606040ba87288127183c5e4855f0be6083c40890cf0962160c1128777087e111c26b84b3047a024c9f848118c1e157c0be818f089e31049f8801b09d60fd2227c60f0abe17cc107823b047e33ac9f8844f248d203623b935083c306f49f093e303c2112421f80f30962545c6d8480b9bda08f2403c35f296d20160de81831cd120062b381c702f64a4a3f5c6f11bbd1f8e2168d1c8e8706d40df8db08e8336e43948d0b04711cfe3948c668d6308a421f8729047233ac0dc86b11a151ca607992708e434f9437492708e3f061411394c9279a110405c8db91a16006c21f8e2d04711c4e24f8d4904711bf6374849b0be608e411f81c50b9636c41c986c08dd303cc9ef46d98c9e4a92360d135244d1ac62e583928c9f03cc32746af88e212547a346ad83960e4233dc7df095919d661d910e8ce30d8c89446578946184437e8d8b09c90f7613283dc8ca7068499c46518a1e1912327c0ef226a3132326d1330036136c2c146358b2a23fa318c5ed13ed18b6232841524a230b22d3c40f23d115c626b93ee8a8f0dec8a0452582ae026ca3944e3866e3f12270c5ed227513460438200899b055c265c08704091326288913287eb183c9aa43f19682038c55543ed9a9209021f3c4830f7e0a84231915887c7429c74f828520f90076152844107020b7c00e943a87ab432486292e4879b0c141d4d11b24b10e8e616921522110e76354854f0a190e4e6d892bf01310c5e01e948f032d0c566b7821c86130cdc8b743058bc2270a181c46324a504c609882ab01310b9e00d8195033602dca7a42db808651ea165c47704510ad615283248537112487c42978b224022145c54527b90a0e1c98d8e850319843588644846f062c0f6ccaf0ba250ca0f0c223044a10fc2df823c826f07940f88fa8826b07940f78e3c825b1184929411d8f2e327208bc5510285045623a852a8227118493a4111848a4cd2083d01f04fa3f7a076c27920f903a6853907504fa4152057ccff21e240f4144905a815b12346b8408b835e3c4a02ec0a11da9011ea2a804680b73cc478f8ed480b32d1c021858680a73fbc72e82811fbd013e5f4852514d901362478487174d011e2f99135219d00c63ef899c805f447caaa402da6d2495c3e840298e9a1abc3a7402584a2346a010c3f507e2117200ac14700aa1f8a003c055011a1faa002c741047900060009021000a001c72d4005802a3f74002901d1a7634f414d829d052a3fb47fc80251f95001e002901d0042001c7e5828f026e3fb2003c001204200547ee8063000e4094002901d1a7634f431681350cca00e4a9a8fed1da6097c63b83d505960a6434a8ff9201649841f1863519660c547974015800a4074144827d0506396c7e5862d1fd9001e002901d000e3fb400a8fdd051209f472d862d1f9500560038fed000a407469d8d3d0052009494480e91f95001e002901d1a7634f414d8283051e0a6472d8fdd1f963fe401c83d5062d0006002901d0042400c00a8fed05360a0c14782990e42396c7ee8fcb1ff2000476989bd114a22f47974001a2d640a40318005203a00848018d3b1a7a2f0c18b90250ce2000480584f7000d0006002901d0ce200848018001202e19240ef81fb0ada3e7c7cb4001800a407433880210002400a00ac021000a407400a8fdd051200b200ac021000a407400a8fcb052a00b609b8e5a802b00a40109003000a40743258d3b002a23a481286710e124b6401f8ed325820b9a014c005203a3fe418283cc802b001480e8021200634ec69e8015001e01a403180711e5e396c805829d1ff24b5c01482cf058e3b4c6f1802d05cd00a696b825904ba0e7431c863b228e09bc15783e2804b19941688d6b04b6004400783a9073a49548a3863f055e0f8c136402387024ef2003c64f202d00160038fdd004a3f2c13b8fed000a396c0178f69004607f401090030a0213e480b900b233a221c1f691212042307401485171da604c48ed4023804a008c7e5402f800e3f740128fcb110a00947e5802120060b6c43f88dd0ade1ec481483930c6100b60769024804b001472d84f92016001c7ee802120060094973916b00623da2012c025000a396c27c900b2606001c7ee802120063fe4016858d0b4a232c443888b224245140178f6907720524319902926ea194c2b684cd1da500be2b795ce805b001472d8501005a) (q (ReplayFast.packedGroup 6 0x265a738c5a51b0e13ac73882caa3633abc1654d878b824b1a6a5c2531a96361a8d6c6d30d9619128a2d145003539b62418e6ca347144489a519fa8f63f2428442cd859a0f8a8cec5450a822f528cdc7b307621eea890c0092449173e2fe85cf2241462e1b682dc85c3120c246957884ab0954170517b8d42537a1f6c49f07d945ce7e492cb0b0145ae1c28dd8a2cf18e43be51598bbe2fba8aad3f9192d451e2af945511121364aca5145a3424a028a0c5fd060a187c2a28bd4a25b170c04c5121860a44844f447658aca1d92448c0190ace224287dc3490e5542ae0e18d9c9b9f11846e74d95838242aa60ac54516cd271e2f08be8844330044e38221217a11dc87d8d950be62f2460a8981096244b4173513b8bc22f5a896c48f0bfe27cc89684eb184d44b643588a91cda0c145b25121860a16c45e84d958442271c87d90bd2a3227cc5eb89c3115222cc8648875216207ac6ca511b88ee17042b382cb096203240cd50fb938e088485e8477223617cc5e48c15130212c41739529225a44847cb944b034231a406e848f0bfe100430f86e11152431447f89e1164e1dfc0d385a5170201c487d512d8bfe36dc890d0c911520c145d4511b938e43e64f285b1177d271e4e38c00a1ef15045ec49c78442271c5dc50ad8a822f5a4e3d0bd205a2f5c85e8477044e54642478f690bfe15044e1951f115222cc06e90c9184e21d485881a116e61184256840520be081c03291a1202e006a3ecc54116d108863ec8aad217a185411087070a8a32e2110cc01177208849f58477215a032492e8223008643dc85e8477138e43c45c98407085e3fea856d0ad177143de4ea90f38b622dda856d0bd0442402c9f590f3215a21cc434830517a142b64f990ad169143ce85e90f7217a0884a8c89c3116621d480593eb13e642b4591840f1b2942b619b90ad1729271ea8c90f3138e2f72879d0f321ef16c44f549c788c2120c2a089c324a622cc19b88751af2271a879c461090615044e1925311660cdc43a8d79139143c6152835505b9438e225925f2341402e307849f047e08f40e38d489f2f15045d447d9a17a40b43ec8a9d154a2afc2a085e11512120c2fe8461069245ba5acc541153d1f6681690bd27d64f847f693e3201611ec5dc80dd0efe1f645be834911b223ec47e886910ea0c143958b588fb31dfc2308413095a21ac86288d916aa36645d347a584ca514a2c7c55f0be2163a3d0c355054a183425086f50fb21e843d28f96a19f1bd468f50ab836e006a853cabf0fb62aea840c4fd0b0141f62758504a0bf06dc0ba8202a05b49748165055a3421172828c01b1bf24f2a816c183257a4e9c05b801b038239a2814c99d0fb6266a812ca070fb6280a80ec49524be11dc0808d8b00220b9c2724d699ad227c2110c4770be60b2c11084b0a02f02dc04c85c3059539c605b8e70806300c44bd500b9ed24f8c0de85a51da2478c03585c10036024416547fd8bfe1ff469b47f582063c9a3c0c017001e066a3b4c4c30de21f4a33cc0372bc118de40b8c52899309a487d43d39ac232bc0f6956109910c5623283148497130cac1416b88c2120c257886b218a23fc864944b10da214c0b58769049643aa0b5d0c5275a19e43c081ad07a618dc0b587f487a7119c86293ad0cf243243c0944907a606b41ca88218492092c9c141b18362208400650098f1e326a60cc5631831400e20f92c89bab11846ea4ff9a8b6130a349c2a50f821284349845c9fdb127c15284771ed200143898d491a164a1c11f4005836605d40024fdd88d208727e5c63d24f93ef683791a29f5306241014f9f8e2617240ba928e9f2f4e04a27943a969f120c5a74f6988ee53b27b1c42d2af53d1e1ac93469e5f10b4a2e47f386a21fca78fc42d21fd3b4e37a84a106aa0a94a2787149d3f17fc554464784de190431c877d26090416082864687c3099417d83e10dc21dfc3e94e939b6e39f690393e6859b0a7473e42c7858e0b3422e46ff8dfe327272dc183040538b63e191549bff055400d4d0986be34224ddc46f137537be1af93be9bc7127c10886d108e60a941aa8c570e2a337c22c80cd0dde36cc84046278bda15343134ddb83d23e6265ac5030d2232d2646c35519192d3e23f8b4e9baf3524a1c4dc986860c0a6e2c4a30c22497c8fe93c729de33326c7c4831c0135c61b993529adf0d64a5b4d5f8a9e133c3a686f3196934f61af86fa9a77178c5334cd1881e334269accc71abe043408d951e9a4f151432a4cf989261bd41ac9583247e12fc2218c5919f20c72127d0f505ba093c1c182d89a131b448b94cff81c6122c03b83330dd533a69d8826d00da4a5a65ecd272aca35b2361d0c50d8532ce24f958511dd00769c0801c995b0994206833120bd326623986a30ef2094c36782e120c6554c3a7803d0a5246b2641d4010e9d319e8969174988310ac6e44c3f89060ce48608c388caf11c4952861109461f041088735182655ec8879447012a0e7c32b4761867211fc8b74693854a128437a835509ce4414a2787610d264e04a1d4c3d82063cc2612c48f0f7e083486490c507a6217a345cd1d0d521d3c8e5874d0d164e0202cc25925ee016260ec2a5093243948b38cdf08b209ac9c04c1982fa50ca5e1cc9914412d1e1a88429233d0f462f4848f24ee0f44a9749bd906223d447f944b0efe) (ReplayFast.packedGroup 6 0x10ac13f8ffb1a3a1e7c88e8fdf0d520a1c80f49618ef21a8c3de427f88563fec1b6924d223a3fbc13f8fde828b05140e780ff120e16c44678988819b10ac239889d04a203340c38db5231519de8f59180828b05140e7842b11463fec35493a3203e44741438fde828b03fc0e7838712c215ac3bd902b09c61c1c4e1879f24ae3f7c354901f0cee051495d49c38ef6402a4b0c0ff23fd228e07f84e38c2a156c3d09018821b157c2cf806f23e503fe086855f039e03fc3bd8d31114645f42718c5706aa1bbc4b086d12b2a325c38a86450a521a743a449618ef64514a98896114bd138e08681cf0ef6505c08681cf22fa03fc4519531138634d455284e314fd270e3bd91452a62270c9178a34a28b1e5c805c6a90f65228e08681cf01fe15dc8c3900b09ae49ca2bbc60f04221dec2af92450be256544518d450aee45548a25187a30e11948a085311685461ea9884c10a8e48a44e1ca4f138629828bec10d0c2a1e9c46781ce952b13a4ae849619a6a2a54455882712c12a562f18d35153e270c55f431d890611f454a410da3da178c69a8aad039e11cc07f810d22fa0a946f18c5706aa4a7c24f82a508e6084466f8c570dde0d5418e8de30642364c9c086890d2a402c8c38508a417120c23f8b44a2fb04348f68465039e151c260957722fa13042a3957724161b445f7923d069248da91ec86d104e4b542f1952f013621ac86285472aee482c29e8c0111b227cc3bf81bd058a361c29b523788ca178c9298c00a41711948a0917d869212ba8a0c86d104e3d745eb50df869e494a086c10d23da073c260854717de11942f190df228215141a784af24a611f45cb5141a1f62e4a86fc5b110e2205c4f9917d219715145fe4ecd88fa11fc58d410d839e151c766957723da119408684af16a70d3c59bc337168104360e78ecd166e34c48f6886d10e2209c40b90b302ae1c0464b810d085606f462088890c8a1eec34385a4821b178ca97846516a627cc086810f229a494c5f84ecd839e4a947668cbb99762fba766cee929521e5c64e81bd0b4a05bc34681012342482c04890de997716c44f94b5388ca2d4c2a290cb229a2fb25a9d0b308ca27cc8a681ef19762fb259bd1ed08ca073c2a38ecd2aee2d4c45588b3104e21d47ae84af069e0cdc59b4b53839e151c766957723da178c5a98fc522822f625a9c34f066e2cdc4e18b529d9b47b430a80ff254a46742ad8ee9295246ac6288ecd032e028c7b28bd102c227a28bec49f054a4af421581bd22fa352406e8187040a01d48c38327024548be45490c91a6e2862914c8b310ea43ec52052278a8a15045294cd98a82293a0e7c1cf132131ee0ab9434839f073c5dc4531866e33620e7c0ff244e073c52f85e31a6a2ab20e7ca5f16e615042a2853d039e2f5c63d8bfc839f2fbca358bd717fa209441386a909821b44862886d180223646e786bf0efe2e542028415039e27cc162853098f71b4430782110abe31ec26785f122aa4f64a2a522781fe2dcc9138a5f0bc634d491488271eba42cca358a9f02ae50d4553522990da22ac6e7861f151e17f48bb8aaea44f2dcc8f685e3244a17f41e6861f1156209c859946b02ae2fbca1a8bd6a44b130460051ed81fe297a8d8c5fd132546162f18d34a307178c5265161869204b28a3c0e3164d451628893f1227b534c88dc79b228d40b65be8c0928d629b280bd509040939c632086390f361df43d94e0b8332007c7b54d738a821ff21ecc26507b125867ae8aa48a6306f48f18d870f721594a6e85309213084c9eb4725973a1c9455b489da28a02ec00d401f803e2474484815f12c11e864c786d58a7e25fa26ec7c1054a4bd2110c47700363abc0c0822a81ff03fc11086d51be6070c8c284dd04d2457236ac22101fe1b543cb847702de1aa426e87bb036e07e43d046d581fe40b407f82210f2e314430687c108ee083c0b784dd036e3abc85e8f692342365480b81030942458437b889d061a1b5487a42e7882610344ac40ff84420b9c07f4c218c8a1a8c3bc87b281ff03fc8ff489d8c7218f431d8385230503fe110847701fe17cc4c0913705ce06146ca80b704550b9e89b87970c1a157c2cf806f0be606444c08477102205f4173481188ee12c23eac5ff2a391e9e2ad919d20311e8675782228acf038c59e40ff81fe08843cb84770c2a05bc26e81b71d5e088c0db8eaf18a2183423b818103ee36548d090bd202e040c3d091610ab60c3467144dd8f2e18346c385a30ace46c207fd229217a08843cb860d08ee39c43ea80ff044612c405b80c90b82167c0378eaf03921374976881109e235cc21787b889bb40642a08c2117a103fe30687971ce242f40a480ff113a01143d384dd227a1a9c27580610a1503fe30687971ce205243e08477041e382c03781d31d5e12743d39227033613e400880fe8f4f107c3d34e0b8c6614123eac60d0f2e39c485e84770c2a156c35491771c161f543d987bb23d61cec399844b0fd20b7a738c5a31ce2446a8b5d22522d647b2914c4c10441489e28680372342066c1cf845d074e1ee2912c6410c8647b290dc6b3012e145281bcd37164d1e9e24e87a708ee083c92e903725be0a9c0e881c900352eb62a28541175948661c2864104e5485643a867a8a8f107c2a34221844226424cccdf90409243e48785b1133147fe48691db8b62))) (q (ReplayFast.packedGroup 6 0x52fc2e7d4550f6509fe02b8107097e015c2378107267a47ec30a8429085a44742e787010ab6325c13f85d3097a112430c87af0f621d948bd46198e0214f46d291890072097c332863d0c320416082902284ff325ca0b828322361ec413f465fa91e074a2e7c05723f6174c08185cf0f4d174e02b846f020e4ae208cc209011e1422083c11900ae0d7c8fd86150e02197c083855b192e0a0c267911b0d4213a43dd86970a121694216942a820f015c8fd835f0e5e197c02b835f23f61c0408c85d3020e1a84141465f8232040c02b835f23f61c0423787250fd2325c3fc88070cbe4cec88e8fd10a0234041f887db10f32afc0718b548cbf0b4416788790cbe45ec27a84fb1112530c91185bf0a7121e63dd8cb90f79201e02b835f0ff214f48fd8725023210b430cc61920491fe602b91fb06be1c94397c1190206173a2ebc72f1f81173e43c85cf0bad1fa639281190206015c1af91fb0c2a156c8ce88788e5f1cbc747827b20d91cbe1488e748e4b0e3c999805706be47ec3808119064e18542e98c97020e1a643f4853d0a0213d48bd86a129861e442df85cb0bf2169430f81a11aa622b439287f90e5e1ae486882cf185d1fa602b811906be040c3d3410782060d7c8fd870108de4cec798911d07e2041c6a782d11f991e9e79885cf2031174e02b835f0f4d0f8e1f185d30fd209e4739856d1cf51fa6735856d1cc9174e1488285207615b481943e3a08e0f8c13d8e8c87c741cc2b6906881db3fd40768287241d03b67e182791fad03a607480ed050e0a4c81e42cd87c60b3474b828920e90a0ea0b8c9728a903b6076905a8233015c24a846f0976015c3078495047a20bc2148ab106be0e3c8fd82830ba6183c11e81c70c2a362c7748195286a156c8ce81191ca23d940f790248507015c3078495047a20bc14185d39dd23e1a141c05708522ac41c781990846183c24a823d105e08442378ccd1b163ba415385d30fd21ec43d7947b0002167c27884f5023218747ff8f651f820a0c80a41199cba3b5408c90188fd310a4211911d234e1fa48cf859d0f65079e0f38e3283b7076c71981f11c951c961f8953715551a2ea8981f303e238d22e7c54507e1144e1099148871f015c992805716c634241af93471376201c8fd846f071e06442148d3d2a321a2c68e844b08f614f43bf94bf05c6026c28986190b9e16c43928ab7034e2e72289c9c913620ccc6df438f80ae2d8c1af84bf00ae2d8c40381031a121aa41af9347137647ec88e82ef0be626044658ccb0a26467c1c78c2180ee3082289c9810be6157c27584e909de16042c1945502fa144a665c6a90a1613a469a48cb8abe1aa47c3808900ca1694a5f87ad21021d3a297c5e113d50bbe88e81030d521634a8c8e710a5e19e469a853d09ee13f4465861905dd20f62d88b4885df0bbc41e8a7e85df1ff41778abe919727241998ccb1e1a3d147a08f3f1e6e46548fc88ca85df12341774d358e9a00a4382452f8a5e14f41c7807724f218662d88619169233fc553438f871e34464e28ccb81c626aa297c74f1c3214bc28642ef85de1002460d1cb118130867308d111c42397a5b1d0bd16c6015c61084292af62d1c8fd8615233a156c0818878984342f46104cb98cd22222610cb6300ae47ec30a919d0ab64c9443c81032952183c558901c90f31c04809882f10f23c9a289c2a90036144c451487987e21f6c43c8b5496c742f43d3c6150f4d270e171866505b9243e69c8aaa920338b48d648e784d2074447345d38ba6525c22e487981c621e2451c01b1d5e0262447c5e1167120f62ff861f1152432441e48798dc62aba41ed17516351fd62b294971bb21912369c889236e376202bc05713211a062348a4c889b2ea45af92591491015e02b8bb8819b1204226405780ae03341d0c7df180103361d080cc8aef51548a243a19bbe1bb4191847b0f2e13043f591770c1a4f1c1d08d3118410e865568b73172a0e845a1444d866e15da066c057019a25ec3f0899a819b015c06681458d021f843ef8c16819b051430693cf0f2e0c8c21f844b089a03342af85f122aa167c3698878819b1e5c02b84c1028a42f49e7872b0fea033487c47f5977e2a745b18a4d18ba40da395c7e117f91b4e3bb87b30cb2197c1b682de828b015c369919d0c2a156c34084c1279e0512369c0570fbe1f845ff80570fc218542ad919d09824f3c1f887f48d032f3c3ed8bcc8aef332c69b43a1866e34dc23094b28617157c94a42678c2a32e202bc0571771073e05d8f3082df14fc69c4145820602ec79340cd98a24af40b78103019903fe2a28bb68177451c54c4057828a073c02b83551a62315c3778fef0d52407c3a394bf051e1eec3d983af1f99015e0a281cf1a620a9407f88a300ae233c05d86cb0da622248bd87bb085647fa05dc8cf08e60b8c4e180bb23fe4af4215905080af03fc0a293cf114615dcab481cf1a620c9c02b86cb0da646b48bd888909d21eec3d9840508561dec21889011b0a243a02bc327279e55a46988d451a820a9417484730b1a408c4e181050dc2507c18583071e6236cc22e8fdf00ae2274275900d0d02232c447883d04ce11f4395840d10d63fec862842b07421f34a0b890e820b145c1589027192e45ec082901e938711cc8744577839e051407f849f27c215dc8ff427f89d21a5a0a2c1cf028a) (q (ReplayFast.packedGroup 6 0x88a3aac49501ae1e9c54080dd05ea1d541208ee4958f307c4904a09814a2822470c5e10ffa2ab23d3c8ad102e22ac4138ac7150204841968b0480a71e9c470803314f620bc61f87a700a6243e59e85b11391014e01988e10f4e29ec24a860f047a20bc07793f101064fac02947a791c2361401987a723f6243c4178c3f825e40623d3c03323f623846c2890f092a183c41793eb01de08f49f88083187d014e2af87a700a536ee30f8db58bfa2aba470cb430bc217fc30f88a921923614019848b046206848fd88e122ea36d45cb8d39172536d63cf842328e936162ac901899a71244211933d0882382261fd3b100a5243e2f0890f157d30be3678cd2984f1aec4df4bcb8d7629d213ac2750b3d1a7e34f874c974b269c60f89b8958f246c60f89409227244c05180a51439244ea1489129503028c0528a22945328a449180ab129123862f08ac7138922ee7cb89749147468445148b78fbe3a5233dc4830cf522163ee8c3e90df121c442481f8be2207a34bc5e328150d1e1a381090d2d15de3f585768f4346743d043b387664482430c4271cb51da631f87688fa305145e5468188c21a0218ec48106391e260828bf68abb126445d42b782120ada28cc48120cd13162fe8c26849b11ac73b40b388e636ea049c47f09061204540405788fa2e92019cbd71772015c29f80330fbe2ff43e88c00806727cc5dc809300ae2ab458a86a90fa2325c5a18c01006611842328b730322297a019c7bf0ad612042ff820d0bc216346e38b950f3e02cc5b984151af23254833886b10de21cc37386e5034a068c0f481e52192431411988d901ca0bcc42f87570f12238445b87e70aba131412688610a3200ca3e8c6a90c1a1e5c3e887b30f7645dc3f586ed0da610ba58ac53f17f9024e0498bd6839b43dc4c9409380ae15044c88057177230bc0e68093197507364f98a5f0a7e2ff429e85e10982482c8a884650d522d0c5b98c01200234c42a385fd160a2e541b08473081e47a464a8bef0dc207343a484e92701145658a8dde839b157c1b084c10c1e4d542cf81c7039a52fc9ba85149a9f307c574405780ae2ee43ef8c010fc227cc6ef8bfd0fd61bb42bb8c9698db105423091f0986716c45f64b158fd61bb42bb405780ae2d0a39ec34b18d9015e89d8bb913e6015c2fe8b1480af2ee44f9873d00ae30cc5574ceb88ca42cc0f19412986717fc58ac61f116621d46194785804636c239ecceb1a9e17fc2408d85111e187c45488b3219221d411881a113921e146bc8b230e7a2c526c2cbd719d6353c2ff85e10c3e22cc43a8c3313e5353e02b8aac9a8b068439e4d418bfe54a430f88a92192279469ed175170933ae8bb8ba900ae32e44f085e10c3e22a48648b8122ea2a6265cc5ff1531179615085e4947b55bc51e40579772015c617c7df2449015e02b8bd696c754c4a86951880af2ee402b84c1168617846008c2f1609015e5dc8b6300ae543465d4c978b622fba61ad00116092d8e2608b4316c6297c23f85e108ca45446008b730bfa151c30f8b951166103c90a4b638bc22d8a619c33118d92e7623f8b9c985f118c1959252973b0cac9d24b63934e27d4232833124a52b1e4f88d3913e92ade2ac8c329003276420389d0889f17cc307844f017a33aa3d1c60f10021e8c05e80b10e524fc411d47a38c1e200454a873f27e21ca43d145e588d6082c1b985e4952b11d40c682229213263c4a786e313250d1e574832d068e2caa465c6e3176d1fe6a98861e8f4708fc225912d19d51b4e69887790c891a5e1a78c3506862b1a12fceab0d02477a083d5730439041602b932502090076152801c8007000c3698444820b015c082934f00ae04141af932b0d2e041c02b810506be11bc8fd933d0d521fe412f469780ae34cc0824107820a041c9a78056820f041c8ff4241a76209021c1c3830c8904163d1805708de04149848ab1020e040c380894f20523cc481382f5223a3f7a271c1fb234d0a0e926911c820b0414083805723f61fe4814870109c61a5c14148078c1a45dc0164105820e015c23791fb26761c04814911d020e138c34b90bd1c1634c48d681048ff3457488e92310f3e108c03694808feb0a5482247258e4a3f020b7c5e102dd09063aa929104811a5e27486a10d2d1fa68db90548f4f44aca9c47a3a3f6015a399c7a329291a5e3cd86968d1309bc9b486890e8d1cbe72e82891fbd1c9683c906104fa42320accf451d0a042c775401d84d200740ac845c856f000c15b86d38d72509a00ec38304d60072364c5bf23ed1996737915d0a15197e2e085bf0b41174e7ea94e11fe51456171874905525732120c7552246090225ec2a70131116601d80370b0509d613a85a08047072401142efa3d641bc32f410780ae4c94083427f81c62d0a083c057020e12fc13f805708de041c99e91fb085210b488e86a905de116412fc4bd0896097c3cd84e90f66169434b937124761ccc665425f8ba61d1c17182df0e0a00fc31d825e88b3157c354846f267a47ec108860f092a0e3c54a85d30cc90e3e00c801329520902177c27f020e015c68486a9085a10a4237933d071e47ec30a8e7105de17dc108860f092a145422c87470cca1c1435989088a2b1b2436794bf27021fd43d987c30eba176c22e82a70a29199622c87470e0a45ac31d86d28c3351f417145d38d92) (ReplayFast.packedGroup 6 0x229a492c7df177124460828b13020a20e63ef8aee8de71bcc342854104ce093c08287c71072314c2ff8813219245d45c987db174d20e6127810504ce1f1c2a08c53102a209c60f93951cb51f1e41c8b128de7093c01983590d0a0414317931509261bec06b86f314523b2419f8b128de71bcc052833f1d911bce5138ad7232e2b8a342c24f13210e5e233910906e609143bf94c1072d099e13393cf00650c7e241958884cf0c7c12787a1049e0c7c133444da1ce404218fc24f0bc20c7c22689111b75113618f824f020a22b440b89330a82314c53a431f849e17842ff86f30bfe11341278105006622a445688b32192205c43a9175063e1f1c2a086851a820c746c68ae28d0b1a14589937d179d1a163cf854128960684801868518a62ba23e3d0c9133a123c4bd95110cf612bc202832705fe1f1a18fc5ff115243248ba835908e24cf44924173a18a4324a25831f034205ca492d0c521922e9ca2588ff063e06843bf817292231504496475589324662226c24f020a035c22687551daa24440558924889b093c2f085ff089a1bce6c2861e8ca7245c0528a1e889b00cc12781050ca622a445988751156209c2268a29133a2f3c6638a6c889b17fc8649175218a041424788ff28961dfc2268eab19d6504c2578405064e0bfc4b78343143d1136a2581a10bfe45d40828a3d12f6400c22646538bfe22a486491750bc20d643868cd3097e108c522424f80664f3c12786531c1d1a7e379869e849f093c5564c33883219ea3c2c0f101ea006a127cd3d0ca617fc3c2824f1a5e28845c99175090e43244358bb71af230cc0c88b709a5f093c3c285ff115222cc864887522ea2e4c39e824f0ca617fc69788a8849f1e142ff824f14422ff2127ce6b09021e142ff8d3d006622a445990c910ea42c41198d7903420374127879f2006360439e8ad49b030cf49d24685a3ba1a12127c499041e11dc15280c306a6093c6c04e6b8ca62ee23c2cd3d0ca600cc5dc87850b622fbc2ff848103222dcc7358b949c1317fc70447858b621e148678c008f0b1e145f7401d801200723c2c48106b606443c2886b1af22dca738d0cf177539ae2308cd09cbf118c5894785893217cc86490c51bee0c7c22182ab04d244d43c2822a9a7b34f43298e5e9ccb2a743ef8abe9cbf00cc9e78e0f87422ee269ec653155a2ee434b8a5e968f107c059469788ca2d1c34b9413104a07ac7074d2fa19234f25a3d0b308ca1a5c0f894128ca700cc2498357225200cc8fd8b471a5e429c8fd86531cb729b43ed8a688ca70d5c2ff84930df647ec3298c1716fa115c41290c922ea2e9c21194b521fe4bdc58983412b45194e2ff86fb0fb62dec22b8825219245d4a258653174534be556803323f634bc53685ff09260d5c37d8e6a9a5f00cc69785ff09260d5c37d8a3b1a6a2914633877f0ab21aa469580290f661bcca2a85b114c938868648e09a2ea2e52697c5e10066124c1ab86fb1cca26ec3cf8423267a11041fe81a1289620c44138c2d985a307c56b4b47a3f600cc1ab8e5f1a5e2abc1ab8d2f143217f455d8e5b14422d1c4559209151134be8fd8d2f14da17fc2f08c171786288458988ab168e209c6168b7c9a5f124c7108e0908a217fc5348a21115243246979175148938862ff84931ce243246fb917508a20a946978e209ce317fc2f08825115230b460f8a2116f62d1c5874e5f955a47ec0198e5f14da1c342ff8e6ba3f62df422b8825219245d469a8ba69cbf00cc52f870d06ae397c221933d1ccb2e548cb8b7299a722ac8fa8cd29cbf0d5c24985e11bee20946168b729cb72aec5e18a749c432b8c5e18ba29c1317fc6fb88a914422972697c4231c11334e45488ab2192209c8ba8c2d15b2334c5664d018a7e1952665c53f155523869ba89c285f3121413282f8905b2d543ed8b5080672d0c89d80328f4f1aec5344671983e2c4a161c67108964cac4454053983e02ac16140338066014c3d341a7841620b49ea405397ae069c02987db17f91f1e499912712dd1abe470874e834f1f1c0198105034e1abc66589f302061aa469a911d1a02064464b4d0188e253e46804ccb994e264255bc63713211f1e0d3803306c64cac338844b11161f1c0e3488b88e2030c697950509c9069e0d38cba838f156455b41a7834e00cc2af93fd038e041452f8ccb0852222a665c48d0f7e082c58282a1183e11ac4128b95263e2dca0e3c60f092a1f1c1b1823d105e071c39485590106332a0d3c03313e638840d38c969c432ab424687bf041a2c1452f82a1183e11ac41290c910be449ca258371172a0684248879f08460ff20d3caad1376297c5ca9127034e20c4419882710b630b45b984290ef61edc3bf83dd88220f72705c48d0f7e53f269ac79f1a69371e237835d2679194e211933d0f3e194a029c05317ad30fe3708d2a80a730fc0298d858a82264269ac4231a3930fe69a803306c630fc15880530a7a47ec55b4c3f80a6150461f8105128130fe61f8d35962a014a61fc03323f6300401980530a7a47ec61f836313e62c145568d2b13761b848638b94987f0d8c33e8ab78d522adc470c8c51a69014e0298b428d5f11c424a860f0d5d014e02980330f4f47ec600475594123b52029c5e1091a1004029803313220c1408288e1092a183c3aa84710d5f1abc99f94b71dd2574c61d823d237e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5496645e788d60a845ce886b184a179c235886b10da43244138c69289654bc10d8055014e02740d84f33a87e07fa17cd0d305f11af62128de081b355c406c91331e6509261c0817926c5039e150846700a6370463486bd0492039c07293828ee31dc435f4ed390da39aa6adc53d02753376212921698670d9c09f48b58abe391a451c79d299d21c6204910290c70acc42f4539963e4e6c29c484d810e154409d48418aa2133c9f441b182ba06c23ffc84d23911fc666e821c857f0a845ce922b057d1fb604382068eaf11441bf90b68e7f211c17c46c3893637822f4c353054a4d62219c353054a30ca1eac0c30e521cfc0dc88a286f3060411243159ab610cc17ac4831169091e1b984071ab505ce2f4831481530cf4829409f8d8605ca03cc4651da5003619884650c0a120c3df84af07aa21ac43688711d2e492c86490c51082027c054944b04664eb447f814700aa005437386e505e60bd43f8800d0ffe1fb4612875710c60de4123841300f20a7a7ffc6e30672425a619cd8918653fd603d801a9f870deca224fb782ee061c00d4f6d8af61e6421294710f6d23863cc84a106a60a94a3483fd193611041c088e09ecb5214670499f933e06bc4d2425184a2006a7a2c60b23fa128c2ba84c12b81186634e93810c313d0637a84e70f2a33da79fd2071b6d30762398c1c9e4f36644358dfa9e1b1a8c367874e9bf711fc1988dfa9dff10344ef4dfb881a12a21eac483104a209c1ea8dfa99e7110c1558cf29b37307c41284831b362772777c37323493bae6d882289da751ac20992509d931e0c8834dc181564cd460f42cb8f460b2a393c47f080e0dcc6e08e6a87cf0cac203837307cd1c663938719295d1c9e7f5872720353abe203886e9d2f17a4a974e958a1a1a1c28249b784ca26da746c7971ae939ee35186449cef2ce47358afa87bb103c198946f07b92a569a182f890371f042518611103647f492f92a5197e0764a93809501b507168fe86e9254a07146d88a950e5139d6aa2944d03a91a3e3cc8c9d180a1a3c1bd8211093a1f04909496992d2028456e4e7395f64f544c24e718556006a316c32b0c5919c63388a609cd7118c23f91f09ccb028c0924def87e2254a6bdc46d267535be5fe87db1801353e6a78a489a8311bc6f74d3d81c62642697c4970f3215ec99d842313a6139c37884411aa60fea4e9c4970f324cec21193388dfb2d7c6428b2683971ba437e80ef13a61b0489a8441017a36c40e593629a070914675c2651f6d281612284171ed90b2e23b80c306c20b2c54a8223181605ec2df872914090b0e1af82c299a7185464cc55b0f424062632c1ab1525263629f83452b590d1e1a39442903711dc061898c84a712e43bc86cf0d46094caa98c9920c6319440d4c5998b23b4a668c611094635ec95242fb81ba0bea663cc8115b526368fe92a503b226341114c5986a61f042508db3054a11cc62c936701e250b49ba91252a49322e29f8bf498c30aac3aa4093812635e2629cae5173a2c92619c49f13cd0b2e061847724ba0b2c11186e90b8a05ec8d08c8a985b11cc1528d0322852f0e9ff857e968f24f460f891895f3144c0cd4ab7849e28f62d78bf693c722a486289e285830d041604a1f849e2fda502c23b072204e24f3c0f7281e3dca4f1c8e31701260e03e813c924b03dc4888f732712110ca07491186c64c52453c7bb07fa0fec34e8d52907317ec5fc48138d8a116c5a341c98f3e12641078475083e15741bd8d312006239c8c9864503924ed49c7942f00360ef415583b28de712046684637a41223d2189c31317d1148e4c193d515f10c4e3ed8be4849f2f5c019c033049e0c4c30787171b090c4e291824f062618dc37984c110261f843ed89e6902728143ef89e28de7148c189863723f6409231bc615049e148c18986370d0b13043e84637a3f60c4c30a8033049e183c38b855b0a4640a440991fb0c1e1c5c81481050f8e029436d80d71dfe1e9c60f863710550c4e4f986f30d0a04142918033219e093c0188839114e16c4629881710e22f3c60484190abe0c4c9fe8ba6914f148c3798924907320e458946f3914e1a14127803306b252dc52f8c1f156e20aa291c52313e516ee43a90fa872f1aec1a283968a47148c260824e8a471a146c28c010b76148c2f08dc9114d16ee2918685020a54442f089930bfa187c45988751865148e34286f30f421bcc3428105049e00cc30a86db0a4616ec4538813179a1aec2ad90a8902711c42ad944100ee39422ddc1050db618548738c608a471bcc34281050db6178406b8813114e029448893dd183e16ec2fe882b0a46305a488c0a50f4e3b3a453c685102b04145824813928e46c44cd8bc312411bce3428d85049e00cc3798d6f17711bce342810501ae17840198bb906b2204c40a88ab0de6187a40ac827183e2484052833f1ddd204e019868518021c3408285e10bfa187c4558827185a289a379c5fd18011a16127860f0e2e00ca1cbc46320a610e402943958682091482142678686118c7c6424f93e600cc9e7868504ce39943428267214e00cc342824f020a0d64386931514ea24cc55f8a931512122423383730816150462982451026205442b88530d520e5c0f283948d0b00cc9e782670c2a1bcc3e8824f0de61a141338911006624942a08c53102e21c473884810832) (ReplayFast.packedGroup 6 0x170c1ea468588ca2dd42fe8b75110a2dc22d3c0f301de36e489988e50e51151e2fe86e30d761cb21eecab713a100c60188b72847711cc11d403180622d0a129c1c517be322c30f41c58bf62fd2094cc3517ad04562fe8884806300c436e86110946045495291fd24be03bc7db8d0b010210ac104411582520454129824f16c6071455b824f13d626a450189ff0a7e11943f08bc884a7045409490bd14be1a3c063847f08ca151c12987e10b52280c5d18c0f0efe06ac1ee425384a6280c19c85a71d21094e23f82530672496c2d381612505169e23f925b02ae0fd22a3c68f119e27cc30a84a50d0a11fc2a3833924b605845f745479746169c60341158252045412781c50a8e2adc3d1c7e11405151e55b8d4b134d07160e2881a822b129430a81150fc21a1450182538b5e303a08ac11504a6151c4d485af14cd151e12987a314bd094e129847f04ae496c0ab8e9109b31dec63842cb8bf62fda12bc32b06722c3a129c8cf0a8e11fc5ca8bef0b4e27ca094c2530c22128c12b8129049e11fc8a5881b156e26fc4d483311dfe27e44f541298aa6036c37884a30972130469186a30d9a1d3c09484d91d21094e165836104a5095e95291fd24be03bc7db8d0b097210ac12b4bc98bf61d825c5c46306564d9236ec031094a2f2436e87df028a0d84805904508560dfc5d383311a511b760188dd918021b7452f846508fe363c5c588d90efe31d2813d027208f1b8c5fe5045956e281a6eccdd91801402e23986d106c2154c61482a927861c14341874e9bb300c46ec8a5f022a39fa6eccbc90062376473fcab713e537662fe8465110a11cc0638bfd0da20d842a98c291bb23794651844b21c608f40a4815128663a426ecc4730da20d846148ca308960a9c1c64bc9874200c45e48dd90dbb43849d380bd01621b726eccdd91609363e80581871b1d37660188bc918022e74195847f14be21ac86288d90efe496c0ab8d8f18eb2fdc471842b18ea2e526c7d00b037a02041004bc98062363c3d18475179214ac55b8e7f13d9363e52f8d17156e352e4dc900113d1345e82289f2968315145a04d0786d60d1c7f74c498a8a297237fc0352389190e82a8b048ad30cc420682f4812f47f40d992a518a218443e082110bea1c7c62480970bb615a431e86410c861e3c25c86fe900b178c3ef8d8e81930a8412640318062411c5b988050f1210ac064899106fe17ec6838a351646344e23e8cb09a0f17ec23f8a5f19631f842f184651b79201638384a5068e32c21e4ca6d16264f9c4ce403180622d0a1bfc4730856084424d837b18ea374c6ec8c62806300c45b942378f2646a2018c2370062266a11dc42b0ef64eac9a687bd0f6e0dfca304031846e411c1e4842b019208ec25280310f1211fc4ce892108ca201446c8b8b91fa21d419884ae900b1dfc3c18c7512dd08de82383c9046e2ff411d83a08a7710ac3bd93ab269a1edc3de837f0d3a1ea211bd047079210ac0648789046e2ff411dc611085612e43bc92eb1a9508de11b8337085611fc60b8a690a763f143bd8d0717c903260c193a718b6032405b85bf1a1608eca2c81fe846f0cdc23f8237100a29b47e28be8900b54c4215853b0ef637443bf90ad116d08de36888050b5608dc6044805885621fc29dc5ab14ca1194298886b218a2364471877f18ea2e6a1e4c99116e60cdc23f9047094a1854215880517160dac82c853b01b6355c5d18b0f0dc2118c15092a51a2e344c7f08fcf01ba0f2282cc3371fdd2e2e215833708fe12e406d87790dc24a9406e8b8b160a4724424882720ab4f9c52f4b8b90b250249d34805a08e3004215880517ee415482c8475044e4384a8c85bf0e062e2c57187832a4222da5c5c7df173a372443585410b5643144718b8aa0b31f7c2fe833708fe3aaca98853122de21ac2a090c511c623643bf8c75171941563ef842b10b23aac298886b218a238c46c877f18ea2b8c298886d104e4f9c42c8a5e900b1f7c30781bd100a3aac298886b218a23643bf91f30fbe4ccc52f90b9160932c63f08cb0a09b1deca06504793e62adc5b990458b5e2fdc2d888cf17dd3ed67da93691f4918162a980c70da250747e3453ba2961f4204ac2110f82128c06d85a9254a02548fe437586e61214a5c853a81cf18143df848b0542119c60f88252192431442f944b18d20dc41bb837503420ff43bf87cf0dce1b9417880e6a087154c062813ea07b500426c47b58f3215ec3da86ed0de2515281dc6f50e9940e62ac850ca06f15642855033892a3624819935e8c9b17c43264925892a2492819c44313cd40ae16b82490181408e23894f880f3120403c4dff8aa6540a391c08103fa37fa29cd1d50a71175e2eb87231cf10f5e0d783d7046940760da948890bb0dcc1328c81035e0f5a160c2c11b3e0872328c4cf22f2143c29a9431103d0bee42e884b05f64a92227c64f089d136629a915309b219420aac44102a9406e009800f03b904be09792a4855f0abc23c845c812b0254a78501982564a9280ad01520320a4c13c907aa03341641439038a02b4294826827d20e138d67a981e91c65355603781d4810748d46aa877c80fb020c03e801a826b04d47aa81e91c69328e05f8ca2825304a4952501388960aa49c9501183b24742805d3e3257a1ca236ecd0b0b8216fc11e823b089203cc36e8728a007)) (q (ReplayFast.packedGroup 6 0x288417189c30eae006a4d7cba513d51e4e354854f0f721e4c46a8c750e9126b64d685ab135d286e1c3870d0f4524d650d893527aa29da297cab70a46287c2fd852f140626c44df89e513d6118c1a284810a7e45ba68bcd171cfd3cfe2a289909dff47ec51e4e9f8b622c2a4c1c31d2b1102d62a8898281330aac0788511016a0262745c55122f11d5e07a87569ce317ec74f4e5ba32253ca6e8cab713e936de55b852293eb508c4fa4d118aba1de43ba93b50afe500437792e0907317f441c4ced8ef2326c06d4cad8dde33da3fad1932769079e84a87f51d15078e0f181e6919b153c34f9401119a569a651ce712809320e7f3828f201d31d635286ee958f11ac2f1821a94430d4c1528473224926f60378c74919f18f431c87a880a711ac02948159a22241a3fecc0924662e6a3e3cba30a8a25ba3d1c0330b1f16bc4f945238f4627920b7c5af136100ce5fb800d801a148c28b803302de1dbc0188b430b1e2054556848b0bfe313c4908c1f104a432469e82328ce32094563458f820a145c694803282df003429185170066109c5a188cf02de19c43e3858f2766125c72d8bfd0fb627ec58947c7a3f640a462787c68ce3320c082416f9686233c00685230a2e00cc2138cad02de2ff428b8033020a122c2ff8a21115243243fe823082df145c01984270ce2163c0b78a5d161e0a8460f846b182e20944138c25137a2e8a338c5170bc2328a0b7c5ff02de288445588270ce132b68fd800c919f00342918b43006247ec555816f157d148e46790690bfe00345a185231ba233b40828cad1a5254c44c28db714a93a4e52b85ff130e3a4c57e4cad99da32b2733c8310c87209c3214dd1a766125c6b74523801a233c291876f119e2d0c834800d195a3744a988105149e25fc2ff8db79b6e20c44138e729ba304146944cad90b204142ff89911e7e190a1e4c831104e0f22291c00d119e41a45a1852323f62ff42138c010dc638343fec1a10fd9163e95e8183274e02c405e8db11b2a01ec0ff4523919e41a45a18cad0b1e54c4082897f0bfe36dc3fe8d671062489c41385228b1f00c45a19069119e32b42c781052666345424585ff1ba241541198831104e26449f38b0e9ba3359c4c84d15923631243fe4cad820a438442c85dd19471b6c30a87a10ab61ff42264c8386ba12fa614d3af17d9233e467824e9113040c93789908b3b040c93742f9891a0be4733413f827e2aba1d0c74b0e9a1a74a00418ba80242ba056c5e3015904fe3718aaa801b2fdc09f8eff168600c41538bb907422ee45eb85e1049e0a9c21581df155a35cc2ce818b020a0d84926828318022224106800c911332b4520418b8b3a093c614818b111116762f08d73049e111c4c8418b88561dec0c586a9010e15642658dd10b3a142a617d00114bd30a62f08d73123640044a047dfa25609d209fc13f17ed064635480870a161eec8b18204827f3bfc5a1813f17721f7c600819108e61e2461480c706c230bc80942a985420ca49cb41919a6245dc3cb87eb1bbe1b8437686450d4634542028b051cd621ac39f8b94827f06445dc8d311dfe41a45a1813f257a163c154888983be0a9c5f78a5f160a179c600413f9dfe06445dc8b4320d2122c018813f197641340ab8a5f24b60cac58241919b5617d40c8847519764af42158183045602e46ca8998855311cc3c486d11852031c1b08ca3185e46842a982a903822224641506980622ab2153cd310f2e1fac6ef86ed0da6191435187b2827f11cc3c48c29018e0d842a982a7027e4d140a14eff9dfe419e5fe87e11771418e55b89fe9dff3bfc5fb48db88ca496c257815710d6021c86488db04093bfe77f8bfca0c3177c603505587e2263a77fcb4300622ee477f8aad20aa0ce482c905b994a297a82cc53f17ad4156127844703222ab43d091590ffa2642805c53f153d3bfe556833908fe233c2c791591ace10ac4c8844714be119477f4f33885626442238eab1dff12bc43590c921620684266ca5f099a496a467c8cf1975376653a80a11265363e2ef8ab49acf15143fe411588ca04526b0d085125935365598545125d352e2318d62836301540d84117810e045a694c46d0856060c9db84e508924be264ec40d10dd320e1628d870b4a14dc27491ac8e870dec23a8183274e1d0c7994a338d5240da296c42b0fd614b46ef86ed0da528760ab925a8c2f3edc10441ad8bfe4324a2490b1046655b462181ad0c2d06c62359575013a086c01381b08c2f009c00343f98c2e0fe233aca1d068a28ca2fbd1fd03661844251925f254a1f04108867522e210b46099501243617dc91c47e9a3fa4a940778d0b010206cc30884a324be1ac42a980c102860d8c36e464f86c618442d484bf0aa6304c37891710f5e320a0bec1cb0c9e05f411c91c702751d8e1088f6908ee0014381925f25d6438c3f4822308ba327497f863d097248d21c2c763070930562a08c14995f1b8c5b84c8b96f61f6c5be46ad8d5a46f494b403180622dca166cccf26220b3263ac8b9255a3272352c6a51a9923362a788cc8a8f4a847e8432f865e151a61ac5ab13112f262d58bec901b093c405c5f52532202c1144031806220325b1ccb50f6523969f58bb2903732bc6b085cb1b15032619680c8901b30ec5dc472d9ace0b548bc46dd8c0a1a3e23c809487ab20346058f6902ea) (q (ReplayFast.packedGroup 6 0x6ec1038de101020e0439045d38ba611d40188ab1092a19d49f284210376081c6f0808107021ca237ccc3917f919d6600820b17fa2fdc58293291729174e5a1847582623dcc07b8357037206cc06081388553082c018847510920aa45c044759c162e12223cb8117660ede705924286fb0cc433a4325a0162aea0ffc57f0d6d072692492030a1105de79f899a809710ac60140399a2e4c2c1c38039006616ac02580311569012e02581c9070e345c0bb842b007200cc5a1930b180607fa12ecbcf24662e120ffc5ab0b1a265c6d390c910d62e74aad404b839205dc68b842b18060e1c01c80330b56345c0bb858d161624fc446804a8393345c6948177870e00e468b803302ee07242d581ff04ba4c2c53241ff870e00e401985ab039205dc2fd8b431a2e07fc9858a4b123a3aac6b141ff9a2e027c98589968393345c9e08177039207fc52f825d870e00e40198b430916345c21585fb17720cac5ce925b10d6055c86482310342132a0ffc1c902ee0e1c01c8b431a2e00cc98585ab0916265c6d3809f065a4324a658a4a8393072423693091a2d07261c38039006616ac68b930b0ff905de1c380390066345c9858cec817b2e749158b8a813f39f46d3404b97ee2ee4582804b10d64324031cc811729012e240958926fa266a01ccd172616345c02580390856072201cc039013e55640bb81ff017a00e404f8d170096363c0c183b700c624cc5ac8dc9157d07fe01c809f14e902f60bb8039013e345c0258d8f03fe29d405e8bf70bf609742d58d4d0c3d0976459887504ba0bfe23e8a9284bb3634ac48930817b00e468b804b0306027c0ff817714ea12946c7842b076e09743d080bd10e621a46dd40bd94ee260c498409f9a2e012c0c18475013e4e9c05880bd0856082403d8d1b287d018e698842b257a060c23a8062813f2644025809f02ee345c0c1937d10d6432485881a11cd105de68b804b1a522ee204fc2ff1a2e012c0ff8adf1a2e012c0c18177257a10ac0ff8d29076e2ba46988475013e018e6d585f5284a08ac22484510172032c6ca8a79040a018c19289610ddd027e1be809f088e2bea04fc8a91166103490e809e888f0c144a0437d9cbe252457e954b1f1905de68b804b085605dc0e4cc031a2d05de68b804b03fe07240bb8bf706fa111c2ef90611eca2e6a223c4810bfe16ac1df8b93141226521dfc4631b7a265a1bec1c905ff33b45fb41ff830611d4107837b09321fd41df41c982ee129468b804b0856111c0e4825d2a3207fa12ed2bd030611d46d585f5284a08ac1b785d283ff118c3d095ad06860d144cd41c982ee129468b804b03060edc22381c9257a120421585ff08ea03ac1b781ff013e22a430f86f90f4107fe72f89491b7a2c420bbcd170072012c215818308ea09749d384470e8602c405e943d06fa346c03d817703fd097668b804b0306097464f83b72ab5097668b804b0072377421585ff04ba2fdc272836f0f2622a48648c81179e0bfc5c247938b56187c5de854512ed1396215818309ca2164a2695451f860774430425d84ba2ee237ccdab0bea509411585d38892114405c80cb1b2a4a8c102425d9a2e012c0e4842b030611d430a90e109ca216424988610b8216fc97c8209005e11448f78035064a23c43d0855b04ba174a0d6c8a9219232045c04171819608aa075c5df1615029e2f19185090206b204ed1850bc612042ff83452b12496c435886d2192209c85882332aea01540a380a7013a05c4075880f10311b4e6638aec8cb7250c49e85ab23f6262a025c04b1609157637a874a876f10ac69887971a3e1be437b8c9b0da6196c3dc404b9422297c5f78b471b86012c99985ab1b023ccc240835b1a2e10ac23580871e7a3edc1db8a710aba366c5f0455d8aba34443c94a71881a2e7a1dbc0870d5240dc81c835b08564af453884eb076e4bb488f88ea9f6f3044538840d174d3cce3868bb89b031c3468b82e912f626744c5848114e225bc0d68d2390d636021dbc09927e6006a025cdc3168e345c3e084a10dea10ac8678d2309ce258402587950afe4d2c1db8191132e16ac4c541918ab206426e1cb471b86345c5f785ab17fa2ee424083451e662fda6e1cb471a2e43f44c84b47968e2c12676c5ab15fd2d1e5a38a5e98eb2fdc630c5ab14c92d1e5088b470e1a17fc5d2d0cb27b92d1e8c28bb894ef0d0c18e93a494e31e7c8554a1180722ab2504d48526f925a65048a1114e1185e0d785188a8f0dec8e182151f6d05de0ee817700da151a1e0c5ff1b69085610a8c6082ef4764916806d03ba09cc00992c482633dcc0dc81b30e2e172c6c480f7093e02046858131194500e668b80390856061c95280f901f63edc1e0817726061ef20bbc03902ee4a921d3c36f2809061e3ba8cec82ef345c21580f901f6185a01ccd1700720dec0dd841d23864f9407c8fb7040500e668b83a702ee127c9f0842b00721de49808ffb1f9a0a4c13c901f1b863f7a0bbc177030e07dc38943b7876e49b21d3cd17093e4f8421583a70412061c4b48ffb1cba287e1488fcc874f345c24f842b042208241038177030e0edc1d381b91a92006c4b9c23f055646ba01cc3c1007225a612e92a1119e1ee23e3cb4712e51d5e051896889bb25bc3e393dd15c50b8e3e084a11b6611cc1a980c705c6111426e42e388e60a941a980c70132) (ReplayFast.packedGroup 6 0x7841c48c010bfa0f6c24480d108ea082c1f385690b4e382c47a87cb0efe519417e45a7969a2ac459645699aee095c5d943e78bc6082c24485fd080e21241f3956d13ba0f2c04d8b350c3e03dc0988d5a88eb03443a08a5e87b700c46bb87fc87132c1460088e311ea1efc1c482e900620dcc2428d3f29710e261c08b4307120dcc47188f710b61e0c2448f73034210241ed438991c623f443a88f5104e12241e381e101a200e4018849f0e2e3dcc07b821f026217242df81b90366036412b8ad314722d7cac48c1f16cd0e061c08389164a0efe2128674871336245cb438196aa0f1c0f080d1093e1c5c7b980f7043e04c42e485bf037206cc06c8381160d03661ad813901b200446514381843e298412b8bbb17b20e5c5ff425786ae40ca0f0c03901a2095c0f04379810e0e72170c4092365095e2f8870327ca1ba40dd85cb01de40ac1248539003644cc04094a683c31ac406881e100620b8412b876f0aa60e045dc957706f230445338b9f161a082c1f34381a7c24f8c22485a686f30de43908b9486f329b45898ba70bc60cac203956d0a4a496a12bc0d105c2078401886b106f2095c1c085fd0df223d41c4820b0726382c5cf8ab117090e4e5868ab115dd0e263a18a4c870311d45fc425780724774abb8257180217f486086f886f303440f082e100621ac46008b9511c623d452f820b1c162c12170cb4303c31c5c7b980990b9206e40d9864c81a32fbc48580d082ab00e45b940978d62001404b40d197de0784600815506f216ac5fb80d127c64f8421f8cef0b824fac55882e10bfa478c3bf87cb11f623f44348875007226445dc91dd060a14c459843798ea621621b8d0c511c62e52154c7030376109415485bf03020e2411241e7884a531a0aac1e101a200e42fa800510b24f8c9f094a9087e08a4065805f00d64f8421f81bd1562442c2d287af06ca2b04a7c81e6800b532400281b31bae342a002c49f0e2608f40ba80050b920552154c70303763e7a0f0c1e115fe034415481e106e21ac45f8848d17ba0cbc603876f177d0dc610f8b3c83c30aa4068821f03c21ac42d58bf905fb2f14166c86117c10aa606881e1059a2c0410f8ac305522b7c10f803108c215a458342cd81a207845fb82a9043e00c41668b950656118417a8c00859b087c5a142a9843e1c0c374849b084a16fc6f0844107023baa10fc7171ee603dc2df85cb037206cc6d8839306f2006a068c21f059a0dc40688ac51b06355cacb8ae081a30aa410f82cd06e200c41df82fd094618442f280a1176210b411e823f1daa02440688ded006a08222f2c21f059a0dc45188d831aae565c52142fd928624744bb84670416360c4b68d4306e60bf21dfc21f09820dc416682a917ee2bfc61a8a590bc642e459e437186e20b3410f94db15d613045fb85fb0552087c16689890e6229941458bc886e3087c2608bf70bf60b3410f82a91b061cc41b88a65077e2b846898b08877f178c700828b08fa2e621b8c7312afe250c4b6899508fa0efa166c8590982087e10f8ab10bca0b343938bf10fd22ec210fc5e5059a218c44b80310e4e0dc45f88aff0f7e178c0508b3d091a0a84196842d043e3fea1b8c03108d2178c5e08b2915d62f1c3df848d05424f9c0d3882506e20dcc8628b830f9606ec24d84251db5225e43185e5059a1c9c5d8883915fe0a2c7a38bec90c71794166872717e21fa64028afe8e4f0b3415489888bcb2964166c2cd0b562fdc5588bb888eb2ac45dd42cd94be177c15482cd08ea134e0b48413188511d601c8475100a2b4a166c039059a1e4c413886d1b422c1a1e5c4830f7e119410588a9115622cc862882710ea236410e86bf274a0f2c43142cda8d6259444b8ad885530aa449e84d3094a4a9407791fd1a16020462882cd11c9134e154893d18a22fac49f893d05522ec466080311b06134c2f28aff20022f422f2cac5163a179459944d38bf6330401884690bc64a9407791fd1a16020462889bd0342360c01c87e9167a1c9c3b0853d09a61412393c20b17322c241958727113e1644692493f94b224f6154890b98a221662d58bf68ceb126c33a42a985522fba426c081121521269f08449037a4f8c2f18c4302ae4ef449f82008e43238c85f8dce8bcb11f420389dc8ba70dcc20491b485531c840188a5f28d611a44128827218a21b42d582a90ba61794558884910c221622e9c5ab0062254442642a98e42297c2e9803128d6209c4368825218a11a449e93eb27c64f8406e847b12a22c9c57782a9179d25469f0847b037a4f8c9f580311b9e12b462984050bfa4dfc3bf8ed1040e24fe0408728927b00c4a3588270b5621b42348bc5109b2d3c40cc41309591c862ef8753026203dc41c8721109a16ac1ab8819028251ac29e93da909b1c847b981b303721d4c6c480f7109a17942d587fd28d6209c4368dcf17212136060884c8e431d4c39048e58c2a17dc5d842f5880e0bd2430cb4d161a12343b7832f181d21665588bd290932ac4608481995621ff601c8b6e8f2700e45be45e58b562eec3fe88e500721e4c5d48ae905c21efc5c085e5164d1ff63a98bb28f2700c43a98b608e872ac453347218b56296a17ecd8312da4a9406e934701b60c9c6f586e105fa254223ac03912bd0b368fe92a501de342c0408d8308ea355c01c842d0599174e3b785d28ceb)))) (q (q (ReplayFast.packedGroup 6 0x1e82057c049007e00e423c80fb01a202bc04894a9047308e42d440af800a012407d86150ab602ba07dc03f01a203ec0c29587279a010415540fb807e1cc400280490f4218542ad809101f6034407c9133007e0aa4ac3803b055709342c342a9800a00fc02480db29061b6c06b8ce3089907366a78ba881234a9401f4005807e0014068804904221f0430884a324be47f40d980910ac2174421694db28b62bdc6c594b0800b0344024803f0c22128c0028883039900169e680051b150936a3880da847f3814898423989461f0410894112372036a0f3d45b097107360f3803f039a00e423c804923fa128c3e08211029e35fa0f3c03f039a22e430893c703cd089e2f885850b0e158c26d83ec83cf00e423c803f094618443e080d123fa08440dc81b3029e02448c9845d0ba20aac8998d0b09b6161c3d59431296200d428441cd8b5200fa0e4c1bb28c502462f885db0a22193201fc03f01222ac45fb409181a200fc5fb860f037a47cc40e809118020bf40e485411f2e33644028af2839354c43bf879f116e55342448b80815f0dac1a3908e8123034401f8bf70be2084430781bd0abe16848f9913d0f8a143c2cc405da8020f4a01fc091007e073402e823f0392034411384411b7210fc0c293cd1742079c05781a10472174c56d42398e422b8a0e4c0d1174200e401887d915a22b3c2f088b70f060aa4566409180ba08fc0e6803f01a206140f3822708be2e8401c8091039215047cb834905ea2e220e4c03901a22e84048818503ce07245c093cd030a089c21f84411b7202bc0d085d28393372439085e1171902463ec8b5f1b9217845b4403f839a08fc02e8091007d02be2598238812303440248ba10072258c4bd93cd030a475435481e7289a089c2208db9049a02448f791bb0966540402081c9015d0936113844308be10fc5d08239049a0c9ca078ac0849b0bd44b741cd847e034402e8185174217ec0248039138e073456c830f15e2187c0f388b31baa2b920e6c05d01a208fc1268049279a089c04d845f174217ec4e381cd17760d0c30f916f115a11f440b812101ba4f945d3424d8092264a11fc0d10e3e0176126823f00ba54841c9430f9292150457e405d8092093406b830f00ba08fc024824d1b0a01244bf430f849a08fc66c83c6847f093401f85fb009200e41c083a70bc608fc1d48ad708d20c3c1e6861f115222ac862882711c6086c56e81570ae50c3e024830e847f0e9c1c0824d0bf601241d485e3009200e456b8469128e0e2411f43a98bc600e44a48afd15b20ea430f43a78702289a1c4c34924a50e06024803f0bf60e9c10593dd079e1254216934706b24a74018844107021af41c443cf8bf60e9c9ee85e3041609340248039079e187c45588b3104e21d43e38c1f158e55d41818986879f4f742f1895d12b602ac9ed8e96874f00fc1d3824d078e54c45268dc914d90f1e024891a849b2c1401f858d049a0f1c06843a7892a10b49a38359253a00c422086bd19d20e9a1e3c42d076f133c2a786a9196a34721d3ca450f4a28d2126c2fd049a297c4028bb8849b00fc17e8a61179e178c02480d11c020d0c21c824d072f1ae41e9439380922502187c42d253a110424a934706b224dc6f0830f12750e464bd872112dd0c0e23387bf09060c0c933867a871325bc1db895487031254216934706b24a744ab84411bc225c4187cce90f490bf60248990847f00e457383cd159d07865148986807f00fc0248cd2807f034438f803e80bf15142f1846521bd00fe11f803f0e06172c2e4842100be4f9201fca5f007e17ec02484dc80bf06ec06885f10092563c1038179238a017ca5893ff0dae18fc0f0423f94be00fc2fd8049047e137212bc691241908fe0dd804901a21094ac781791a0d07861b48271244100fe024803f085a567c068803f085a563c24a83c70b1a05e40dc81b31a9208fc2e481e10ee6095c068842d2b1e05e40dc83c70f761a8413983ce84af34143d441e1a82a034201fc049007e341a0bcc71302f2080a01fc0d1078e00e40f08479007e095c38981790ac650ca12bc49f042206cc6858d4925e625ca01fc03901a211e43bb8773093e08440088013001e062426d864d25e64c4c2e4919308ba08fc36b830f1c0a00fc01a917b015d078606883c70b1a03640f082570e2605e42b1924484af127c0d983911a9249142e4823e83c3034406c81e10e2605e410041e181a2036424f8049078e06e40d98d0b1a920aac1d340d98312136c2c3404981b247f495280ef1a16020406881310e8200e430a80490bee1a3a024c0d923fa4a940778d0b0102128c308925f01a244cc0d980c109b6012489995010cba161a098d3e301e603bc89981bd09a103660f082fd077e095c1c0839301b22e3409885a7091a0cbc5d1876f1709036617e83930702078406c838887270efc571438981a20bf41c44381877e2e5a12bc3bf05fa2b7c0f082fd07020e4c105858d077e03640988031171a2c8c246832f17461dbc2234131877e095c5c040d9877e120c06c813120022e22098c0a91631036606883bf0e82127c38b8f7301ee04c42e485bf037206cc06c8b8d072e2e8a1dfcd89077d0e4e06883898e820e241df8a4487131d046c48a4087030bf41c082e9077e2e9a17ec38918020bf41c983e707b6101c4248b0c87cf03443a08a2285fb) (q (ReplayFast.packedGroup 6 0x118c00380eb26fa21ac864803f2162068406f913717ee32040c284c71729037e2ff8d6309020aa45fb9159168636f48678bfc807f05745fb8007007e0614a1a403f82ba2fdc06880eb000e00e42ff848126fa21ac864823301c2037c06e90b1034243142318d63068630045b9915917de2d0c46c8dc928721dfc29e82c51bce00fc0b58b9482bb03442ff80eb26fa21ac2318d63055243242ff84810466037485881a1218a001c0c28c8102ba2e9c5aa8c19084a50e44cc42a98b562fba151c30f12dd03ae075899082d73094151816a852310fca4340eb9772001c295844308be31340ba94c9018a1e2c06885ff09020a4407582b301ba08cc864886b095e0c9c08b4291890217fc295844308be31340ba94c9018a1e2c15485530522037411990c91a450aa624085ff0552456415980dd046643244358ce1173a2d42159d2810522006c29e807b22de0c9c09c42a9807202643c2801b052201ec29e931702720c9cad685df29a22dda148d2811fea04ea124c13f14f503ee07d8830823f123c2458b2e800f001c5dc40918bc235ca003c2490122047c2ff800701ba120411990c910d646348c282a90072104c49c4249823e02442ff800701ba120411990c910d6092208fc00514e60aa404885e3000a047c436882727aa24b208fc0050552024400380dd0072368423285e3125202849ea8d8d06861d6c08f882b0872211414882bc8553024400380d1055217fc06e848104664324435883710622c142408465095e46342f188272a5e42cc1058039183e0acc1818b6528d6373c1c5843d0f7e2fa45ee941117190c0e6708c1f17c90aa62ff80dd090208cc23282a909020bc6864886b095e0aae1988b428493119412442a98bfe037424082331062209c85981570bc64324435918d080a29e4a8f80f10552178c413952f013642cc0ab853d00722b4ca358dcf15fe4a3426d801b043a2b8a154c48108ca17fc06e8233219221ac124c33d095d08760da82488123001c04880dd0bfe120411990c910d600e45118da1147107362a9835b0dea139c3c783a08253021c42040fb904e0732003cbb9000e297c1548a5f0bc608740948005000e0aac07d8a731c0211f4a088a8e81f7178c5398aa7217216ac07d8a7a85570014499421d977200140038a5f043a29cc8c28940843b297c00382a914be001410e8805155d08760028007125904a6003812905562ba40028cb904390aae52481298252001c15582a9000a29cc6b085e3125a42e49ee8a7b0bf603ea155c0911446297448d83451892416a094c005000e04a465c8a4915d208765db828b12e904a6002800702520874154d185132108762f1820b000a00e46b08a851b6a187c45588b3104e21d449a90b32a5e0c0c10e41299426288c48d937d0017190c43640079772002c00382a902522d0a154c0070016293c5178c2f14450816a8f95ad05e233d20b2c6f5278e17242df824b0d464ffc3a340079922001a005c00706f2002a057c41316e5001e0038bb8814f10940df8204800f2ff4582800b01a2001c05385e3068a3384652886d104e54bc04d80ae82b72cc44428bd8815f14f404383670279029e5118ce110d6432485881a108c60df42ff80a7015e44dc53340af855228ba053cce110d643246408a452162068424084250999001e068800b000e05940ad8b03015e0aac053834717464eec5fa434788ca12042ff84070a3227740d0913717bd029e15582e9068e120420380a713ba2f9a057c039015e3abc1a3409d88ca02721a3cb930902109419e88da815f12045b380af20a505960ad800701a2059400542fd8f3200fa0b2c2ab0bc612042a886510136104cab6415b800e297204ec5190b2a1dc2003c0d10016297c0ef82e9160a178c24085ff0ad6042404e834519c2496c435886d02ca056c8648827216208cc003952e85eb021c2678551286a14142759132843b001453941b1a19243140aec6352895002e5dc80d1043a297c00582fd02b9059e2f184d282bb00e4569400b94be057400540a79b9e029c435415d85ea2fba055c6f52076157432c824a8153104c635400b94be00e40ae8b7703be00e42d580a90362179c2f185ff0c3e1c1c5a1835b001602ac6cd83d116b5002e29e84650bc604240ef800b010e20943f840a9807202a45a1900116c902a62408039068e02a45b5415d94be00e45b685170e0e12042ff810907022e74195886b194a496c2a490c902ba059c44a90b10466015407287e6870300e42d585170bc61c1c24085ff0212077c5a183470f2606c430f8d2300174324053800a8363178c24085ff115222ac1e590c9104e42c40d88232868f1bd468f8b78861f101c30b40bd865602f428f82be801712042ff90b1001608ca10ec0d114be055410e82fd95fe1194a35882710da104ca09421d81a2297c0aa82f517da11942f184810bfe33841a2886b10da329492d90c9104e14f40b2815b216208cc10e809b18660424174800685eb12040b4833d24b5002e02a85491126203c1d5800a855700e45b840af867a02ba154c88514c108e623f8a7a81f74f3c55440d1800a2ab2057c34b15a902460028a18807f1094a7d8499203a006a002c03f01a202440028049885a079a002c049000a334a048c03f0946184402480d101f64d2401c8049000a00fc05780d108f203ec04894a90472) (ReplayFast.packedGroup 6 0x1445564057a016099a028c05d254a47f46288d831aae037407780f3137a06cc6859375177202040a180c30a7a01740c084690bc6077c02b80bf0672099c23f925b1f9e3f9472485fb02d201443f78f27172102fe06185e3017e187c2fd8b3e817f030c23483d508fa2c8a02bc0c300ba060423481c500ae0f5405f411580ba04540638116822b0e2c061805d022a0e1c0c08a9908ca04fa08ac38b018601741f3811508d22a6409fc3c10bc629ec09f8aaf110a33d46658aa2822b04545a143e797720efc04380c300ba0604234957707aa02fc2fe8839168a2ffc0de833914390f5606188ab1166209c43a90b3095a055c2028c4683234d2c043816b011e06421c5c38b010e1aa4519912b1b4902fe06185e300ba187c29e8141028603bc04d80bf1a1654acab643cb88ca22cc43a881887170efc55642eb87160baa18dc48108260aca078c499054a0d4c043821d01e204f418d826926e903c607a80f1010e44cc10e878509ae4fa42c3850d03864fbc3d58d868273122c061813911b50f1e4658b26822b06045438a83022a2a2a0dec1bd040101ce685807282730ce45b840c380ba0f1c1b08a5f188a030c60585e9028604e42df85dd0a7a03741ea83cb0faa122c243848f05862eec9cc8b1687ab017452f83d501860f1c1b08c45028614f409c80dd18161774a8f8aac87b7447c43e42eb891a1efc17540b3883a02ca1ebc4610662463a1d3c37308120e9a12ac36109724a948fe80f301de1b3c0d98d0b26ea09521e8c6d11f8e0de4063871487030d743c6842d096e112c1c043c780ba22fc5dc8a5f00ba030c60585dd217a1e341e58bfd16e611845eb853f2a3e56b406e8327078d0f3e2ff815a8797297c02e83d515590f1e043813885c30dcc17043ab883a151a195c6a927e50afe19582be875304243ab43a7890e0f5a1d0c35912490e4e234945e87131f747ff438588d637021c0c35d11150df6238880c858f002416343798c0a37fa08fc481023d0d9e05f8a20801b1634006434788e2202a19ec6390ed100161588004865f077c68b4325870e1e8a019c3870065054e0a9838485f3145c55b42cd83be2ada159c4651e79099e3f087608427084c44841b58fc236f20c0c43300610556513925915ad034663d957c80bb00145824007810e133c17a85051c3a1432002c005000e06d4ac887730eee1dbc06881550bfe2e840c0876900ba264485693dc8303001c21681b51a3a1dfc00295910ee6055406885ff04ce4f9c9ee88250a8243248628d3711fe2d540c08be884cf001c21681b51a3a1dfc3b780d102aa178c0028ba1133a123c47f954d11ea431429e88270ce22b1caba85251ce506d60aa80d10bfe2e944c88007085a001401c80871ff6397402c8a1e83030d644664155800e00145d08a5e81d337e486a801a809b15049ed4005960a2fbc0aa8007007210b468e95910d522304334800508e2327c3179309119e0a0c074400582aa001cac88039085a1aa446086610c7618e468e877f009a00140da85ab17ee2ab42ff826703020d643a7853d27ba297a0c0c0d7000e47ec21685df03020a0c0508ee51e0a0a1c77b4267a3f61aa42a7887b0e8a0d6438241b5926624844b1946b0b5620944c590c523f623fc4ce4155836a01340aa8bfd1322001c21684710b562fdc82f82670a8a00e4a7c82450c2a5332133d4c9223202e482841b581a206d42ff8ba514bd06d60268990830306d40718d73030106d65168a370a82123caa6418198623a4a0bac653147d0136003876f02ea2fb40028007009a327c0ba842d271611c49d482b3036a2fc20bac04d000e10b4623818102ea021c23893a9007216ac1338bf520a2337405891170b8216fc3ef90231fa1099e0268007085a311c0c08175010e4e2c36d84712752327c01c826705f208342ff8325091e0b348288cdd0162445c2e085bf0fbe408c233833d10ce0cbc1b98b8c867b2ce435d8e78859b0134003938b0b5611c421693a9059a0c960038303993e300217cc007009a4e2c64f8471085a4ea400282b284cf001c2168087040e0684002803916860acc9208b74836b123c5ee832f169101360268267036a001c21691fb14b2311c3f6815703422b1c41290c928963022147cf71262248b2026c267036a05540038039085a47ec1928c470fda06840db819d0086013417c8a68809b013414742f9841a29b4522824506820c0c2048357207d0a3e2ff958d28d5099e0028abb000a001c0da91fb02aa0c94043842d188e00e417c81b7033a010c55f826706ae2a4c06f8341081240fa10dcd59108506d619e815508ce001c0028039266631d404385ff085a0a3c623820702ae06840da819d007a086c4128827219222ac117861f01ba356a19ec0052ab10ace5528abf0bfa0aca192c08719b90c0e52287f71469099e1338abb1526082c3fb8a7e84cf285c505826714190be621682068567145c55f83251576312c53f42a38f3215ec4e983fb037e23a2147c42d188e021ca84820702920772133c6e305f105ae3549038800f2ee40038b04817b0a3c1468e98800f001c06882671322001c01c80d116e61784231898d0bfe0cf412284132b5a02f4825853d01ba021c0a08bfd06b62d0a0aed41101d70a8c4b14007800e2f5a070c5ab17a1037e1228a88800f2ee40038b04807f0d3ca62400781a2))) (q (ReplayFast.packedGroup 6 0x51a41fe83df088211441d282de81e303c41ad84a10e624e14aab816501ef0ab47a0400786c215643548d2b1e1a001a078c04b011b2ab40188255070e1a3a025c04b01e202349c585af0a450236078804b011a0b34812408d809603c46db8471011a0c9424b910f2a0e408c36d8db707ba03dc16689ea81ef163417c8a03136226fc613933b048a075c4ef81af1f4503c6025808d01e20514416938b08e24edc9848381085a4d1c189844908f6125436d9445064e429c811820d01ee1f6c5be8ba71626119c122837305421aec10d40f7841a305c5c98b7b161e1efc3c181af08120dd2078cc9f20ce012e02580f12716383a078c08d01e2012c16689f506c60b0c0e340f18ede383c025c0f10096154c0628cbb0a56110421f844301ee43b4a2a9169207903de3ca931881eb09145ab40f1809639fa063cab713c1012e046808700961564354816b0a1637a48958fc9234d030e37685c9115d023606387e117fa031c061808d01e203ce273877f039a4e1416689df1362441c68b83dc81e3030c9e385bf09ce1dfc063808d21c22ab45b9938501df441c5ca40c799922ee2061ccc91c1d02366648615043e33046e88cc1199202343e840bf865e2dca05ac52b087e3134062817c815f16bc028409d8af64e643cc94190dda3794a2a85b32801026665f814f055d02361ad80f7208501ce302801a80ab05a44f64051802a27ca022c461110900a600a89e4804f03cc94b80610281006e73f801580ba22fc002400780521bc426185ce800b2ee402280c300ba001c0288517018e00141a982e3016a14f408b80151062209c85981570a7a51cc00d401589420a941a984810bfe42c411981a101ba01549bc4005800e011402885170902030c23285ff0bc600140848027000a030c022800700a2145c02e80150a7a031c24084650bfe021c09e80dd05e208ca028c05d00a20d4c6ae81150a7a045c0464055827a01ec470915e80a3030c02e8073064e0d846528b1517ad006e02a8b72800f011424080c308ca17fc116805d000a1854003805106a6027428b80c707a2005429e8117010e04f406e82331062432441b882710d623ec85984af02ae132c05780c706a6021c09e80f5088a0264152847306ce4b0c16e801b1b2a00240a8861308064fa2057c217205a4eb438d8c0702ce2dea00ac5ff0bc6005204ec05d00a20a941a98007008a1204061808705661014046816b017e01740288087008a030c1a98481015e0aca046c4810186236c1a580ee80a3001c0228481018611942ff85e300ba001408480510a2e03c429e808700d60274013c32724b612bc435886d2192209c85882332a5e02340139002813b0144078853d00ba031c24085ff027a0374119883711f62d0c37c8c0080d7021c06383610da21aa4519813d0e9201ac956858d00661812028c4810186119402e80510b1a00cc04e813100e60c9c1b084af10da209c5f6946b16e501ce039809d81860aac652405180ba027429e812906c2045c04380508253030c2f18465013a04c42408073064e12bc439886917da16ac12940738a7a1204061811700e5027606184650bc62d0c1028c0080ab05a45f74007800e015404e809905e903c628b80b58bfe030c2f18005002b547c652861f115222ac8648827216254bc859808d004e31fc00a8808813b0154022815b01de045429e805d06a6045c04380f102d61aa41ed8a3280ab027402280070b1a15ac24080c308ca17fc2f181df064e496c46d85b5080a226c28c951b2ada01540a3808d21b102760228007010e045429e858d0066030c08b809d063604e204ec087022a14f408b80518d521992003c04500ba02740ad80c700a20d4c04c813f0a7a04a400380b480a301740ad80c70186060429e808700a1060623285ff0bc6099c5a1415ba0b204fe061834b194904c629f83ce813b011402e809d018e04c41a98099022a14f40438007027904c602281150a7a0274061805d02622d0c09f823b0d0904fe2f880c70da25694302413180ba0e1c3028bfc813b011404e811501de01741a9853d022e021c3548a330afa39ba08bc481018611942ff85e3080a546c9e9956c813b011424080c308ca17fc2f1805d022e0c9c1b088db095e1014212887310d2094c04e886f172d045e022848101860174098823b010e0acc2028117027304e45a141318902030c04386a914660acc2be84051cdd045e0618087063504562ff80c30bc6187c45488ab116643244138875216242cc8c681a102ae101426540ef8186021c240805d06a60acc18d840d1726204c5b840738556236a022caad008a2ee2028c4cf103e3a2c29a8e950ee60a02022c051008a01741a98115254a47f4628812f01de03cc4268072822b030c028805d03020d4c19383bf2aee496c0b48bef01860144193805d06a60efcabb925b02ae011406383f4808b01145dc408191962eea022c051155a01741a98181010e020408a92a523fa314409780ef01e601cc4de93e90a164bb40228c470f62475a08ac3bf00ba0604061846506a60d8419385e32aee496c0ab8169037a20e4aa78bed0a7e056a040c327026204541658080822b0efc02e83531d99020609880870186178c02e954f24b614f40ab8201037206cc9f4937509ae1ca409d40518102014205fc47318ae4a7a040c05d08662ab2028c38b022a) (q (ReplayFast.packedGroup 6 0xd9456080550282044c0954141800e2b041b290db14fd03d655680f50257102407b8b2681eb3204864886b08c244e407a4117972a441c556411588c250da083c00712dd01ae8ea9317044901667b381ff0495015613788c50d11012e3b3804a80a7057c02a400780a6001c6b7405380b20d8c98a80590ede345c083824f06f2154c1b1959b0c3a3f9c641828d04ee1a74728915b1fa9012e2338245082e0e6a003c06b00b2014c9c591fb000e299c4ff8d1716f2115c0af88252192045c5868115169a0d5c0258e71157245d45cf8423273232242df85cb1b52474429c8a04822f001c02c91fb00a64e2c533806b13fe345c5bc8457104a432433e8dc7157248045cf4115800e01648fd80532716299c03589ff08ae20944238d3b092e105c1948c7d048a2e7ca4e84230af61e64370843680d7016424b91fb000e4d1c21693b306ae12ec5a68441025645945cf8da316f1014e02c91fb000e418c02c849723f6001c3b78c9f268e4ecc193835d06ae299c5a68be1161a0a840298dcb054209141c24059a0ce383c02c8007279e2fda02cc059000e00cc0358b43022a2de42ff824f22ee18145af89f316ba2b5c207811680d701640038033020e093c26091771bbe181437086ed0aee43e403585ff13e6105474f883d022f39ac710886a80d7001c019824f0c0a26c453a8a7f15261054735873f10d50166003803316e601645dc81070f2e45dc6ef83230dda112421f844b08f615dc0a0806b022e2c8c51a8ac916920dcc20382450725045e52f8b05172a2fbc203811728d50506003803302820d8452f8b9517de43bc3b387b30eca18620a0cb4314be2f5c58288871729041e0038bf680b3001c02c852b087e0c8c5fb405980661f045fb860d0f2e1fac6ef832300b2361c376843f0b4a168c6058213045245742b294f91b62191403d86a3234d0166191843f036e07046d8822303f20642025c49306ae4c9c25f84430846279a003c58f000e22f40834007800e35bc02c804b064a04f62d789d4809704f402c914b0096297c2f189f316863214556413d80b20c9409e8b5b027a163402c803103ae0c9408389d503562d0c24b916519e104f602c813d027d025604a85af025226c209ec13d020e125c02c804b22ca050404ac9df148a025454941418b1a075c13281291f1206ac4d8413d820e125c3e08059064a001c025858d0cfa18442d480db1aae47f4654877f034207643598259087604f409fc5af139104f62ee813d027e16bc4ef413f8bba121409f85ab074627f44df85f113f627aa09fc0fb19d504f65c9848514d20e8c501405980b2001c6b74059820e0164a7f9309088204ae210849705450166083849727662dcc083934706ba125c21691652766012c095813d146a2c8c53f8ac92a1610241228059169104f65ca842d1b4504e650c812f82522912095c107268e0d7424b842d22ca4ecc09580070b52036c0979019195219cc31d825b0bad04ae003812b1add016602c8fba8257041c24b9347085a12ec22082a3020e001c0958b43092e4ecc0038abb16f604c60948b928257125c9d98d830cfa355c9528ca9268e10b4095863b04b63f42094c40901ed041e0039066812b178c6424007800e1dbc50d8007012a1814166876f13e502562ac809481cf06a463240c78d52357a04ac5af000e0d8c98a80070ede025406383a11362277c4ea84091dde281a063c5af000e1dbc04a81070922108c02589a9018e26c44ea80e706c60de430e86a908a9039e10589eb208a272407389be820f031c04a80070ede16bc078c9df136227542048eef01ee272a063c095000e1dbc1b18911004e00c413680c706f216bc4dc82452b35031e16686af13be26e498880c6812b025439a8006812b001c1b180f10ab218542c6800712221dbc1b1804b012a041c1bc833d0c3a09bc3548724820f0b344d589d9190220c441389ae81ef122c42e409592220cf424b87c10ede0d8c30885a901b612e432792a523fa45c425f921b20221eb404a843b0cc6524a055d38501ee02aa079c5af134d031e12289c506520994817409d8e6e1ebc3e940958e961d3c3768e7a800f383c003804b012a08b468b80c7090203cc09c85530c0a097c4f9956710624324413886b0252178cac5914d020e2d0c56b8b77013639ac04e840f16b904a651a8a3b18da289a063cd172306031c0e68a490dfa278208bc8271da5025609480070096045c19281150262178c09c860508f202544d88a7f14ea11fc3164139800e39fa098c9a914321b7416641298096001c08b83250252181423c8a99012b181404a4129800e031a08bc731039a0b344d8411580622a22046c44319ed018e45c85a8800f001c2a9804b039a2ee40318425093a50442bd93990f32506437685c90b7e172c457808d037e0b5c29b940104e21d62046d2df28d21df4a0086670d91018e046806b039a018a07ac58d0b5655746fd8b9a80c7018c864886b1d562e546fd8b42811b0734046406b839a154c0354007800e0d6c078c6f51a55001e154800705522234a0880f10096097c07a8481009615643548087032214342028b1f0c3a3f0407d8063219204544358e76822b20c4864882710d6307ca9184a881f7289c1228a3a81eb012c07882a9282222342ac86a9010e143458f861d1f8203ec2c68c8101ea1b4a061c0c307fe) (ReplayFast.packedGroup 6 0x4bc4dd80f0825f178c04f8c85137d04ae0838055000e04bc5fb8789025629fc51a8151168904ae926810700aa04ac50c8a45041a34dc418814594da382c513412b88d2178c9268107028a1efc246815b152629d41b9812a82b7178c0838d371062209c9ea8b04828b015455f810700aa001c1e48d36825f04bc51a812f1a1205142d58b48828b01540978a7f085a041c0a2815195924f9c41290c9029f09fc6344145800e2b2c9f3882521923204592814507a504be083812f029e28646d388311a12083402a8a6d144e0cb40908e0b0fc61aa42a786e1148a23543a2414f9a121634aac809f1b4e3174585412f829e28640a889bb025d0546083814f1432399c6d3414f9a12041c0038b05072e03220a3c42518c61eea0a2c6c711aa49fc4524141859a16c40a085f1027d05062d885af027e2fdc2a79417099e4f643b9818b28a904fe00389968263001c48641299a7a255202cc5f329ed015602c805520cd016602c91fb0b1e2fda02cc05900aa001c6504059a3f601645fb8c9f0b1d048669b80e309161ffa04ac121260e08ba02cc059000e11bc91f83510f1204a4a518095027d04a602c846f247e0d44083842d02820d4419380070f12041c0988aad0a8a10b42fd91fb070e040c13f8129028a2c8a094c129172904c624b835122ca10b4003810700aa04c453e8a910812099408183f11e7104c62168351000e041c8fd80550f12040c1f8814702622d020a3c3270bf60e1c0988b21028b10241d381af25c609ec1448f171e6a3d2480d947a82830c9c02a81410a8a297c55685e30f3215ec1c3827f029e026c0a38799273215ec6f487b70a0e1a0c0a294e928a9053e85a8fdc8283015455587990af601541c38141028f020c3db4141a732172c3cc857b064e37a43db85070d06515435a814505ca026c0a0853d0e5a46720a2c5bf0b923f2416d8582828336fc5a84059a3f62fdc2c791fb17ee041c0a08145028e2ab4154842d02721f4c609877f28b61e3c2e580590d7205440a7936b148905469b58ae2829f11a42f180a10581051e7b682a8828b041c0a08aad14be09fc2a285e30cfe2c120a0c05517f904e637b94711ff21eda095c2a1034d045603081d4820f001c4c8408b8a8a1504551405580aa022c699805523f62fdc045914b01b61b842d4877f0e62195c1c38115025616bc4d089a5020e268a095c0070e62452c6ab84b90d46184424b812a822b01548fd8bf70116452c06d86e10b521dfc39881390b5e178c0a089b3022a27020a0c9b9020e276209cc08b0e62452c6ab84b90d46184402a8497070e001c095c42d199a004412c80ec822b31f44e44107952a041a046c5411711022e0468055092e022c1ac923f01eb110c7a0408b800e01548fd8bf7011624cc4a7812912d5022e045808d9a5e0152045c055067a125c04586f506b2023491f408b80aa47ec5fb80f5022a075c0958055000e1cd4081849722ca022c0718f211e2606a44cf809f136d04ae02a811523f605bc5fb411580aa10b408a41178f761ef433484c2822b2ab402a91fb17ee03d45a18d41022a027c09c411582522b7a07ac05508e2125c19e80f50be6045c08a84e70dea4f1c1ac945d0f1e1ebc0cf85c917863d0208ac055193e47ec23880f5022e075c0038bf7022a29ec045c5af0206205404589c0822b05bc2d78114822f15ec211933d0e721ed207ac05523f62fdc2388c9f067a03d427386f5270a51743bf878f0f5e067ca0082cd0b5626b49b589da81eb015464f890f00aa47ec5fb8471193e4cec2d785ab01ea26b208ac12913b103d609489da819b0ea40ba405580aa001c6e28bb9000e264402a80f5270a033207ac05501ea4f3c2738e710efe27cc5568c67172903d602a80cd88c227cc5568b43082a033204bc3552209018e2308413069212a202ac00700aa04148678797100e1aa40038365070e1ecc97b918880ab050402a809717ee018c5c040ef8c72153c352406381b61b842d4877f00c61cc400385ab02a2053c132810706660bea04bcbf7025603d202ac0ef00aa2e542d4877f0e621a04003809712aa3734793409788260d240a2811480ab01545fb809701de045c095c4e70efe04ac54c411780aa025c07780f597ee2e045938129153103be5fb80ef09ce1dfc08b40ef81ea2ab202ac14100aa2fdc0778731028e2ee20a7c4b90d46128c308814f12ed054625c86a309461844594814f83ce1354a738508828f16a43bf8681000e2e540a389551bf64fec083414788fa104c1a484a9028b21ac42b8b43020f10246b840f79b0a2f5a077c0f71aba139c3bf810701de04ae9b58b80820f001c5498a6f0812051454c40f7820e03d407b812b162d03de0948b8081eb0e1c00380f512aa25bc17380f681eb03d41a48112820f1a04003892714fe2a740038107154a24cc6478a18828b11f45528a1913f229d20a0c57b0dda50642128799093a4e146f488a70d460e0a083c461082631ba02ac20f000e2fdc3e0838700aa1cc425c86110946355c11e863d0d46334466681c90022117423b836504b2462202ac5ab00aa357427393c70efe17245ca8373020e1024a0d4107800e29bc54e838714ea037c55a90eb0ece478202ac5ab0c3a0154549810701ea2dfc58b8b83066636fc0c285f30136313c115847715b503d62308b230826033202ac00701ea))))) (q (q (q (ReplayFast.packedGroup 6 0x11bc4698445120103c60038c988193038c48d40ab9dfe02aa063ca4524b22e32055c9f326ba027204fc0071322297c2f18d67155901560038054813b001c02e89f28067001c0194055a716006a024c00700ba26aa019c815187900366d79586800f00343958007177100360038e0f013a345c2968bf7111a0aa2003c0071ade306c006800700aa322c54491fb00622fdca6d813c801b001c02a8c8b001a11bc66a800700aa322c00680f516860ccc07191fb17ee34dc41a884b1066216c08894a300aa2d72006c00700aa322c8fd8bf7001a04f400380f500aa322c8fd8bf7193e28ec04f93e7168620948648c810b562ddc7b68b5c801b015456b4007813a1c34192934f00aa02743868031064a0034019800709ca29d4083804900aa0274386803100662864192800d084e2d0c19682a127ce0324050846b10561ae440b8845057a090c05587e30d52564492b877521361d1462f9030815735ec04e4033806602740838d1708da109ca2e89bb06be02ac3f186a91686038c24585ff24ae0ccc6b28e6e81570d7c4dd809d00aa11b468b842728ba003402480f30fc656443ba909a8067015404e846d1a2e109ca2e8033001a012429d8ced020e015404e846d000e345c213945d16860034019822d00920ac404f84e50a76318204ec05516e5012604e8049278218bc192409d80aa02740788ad31a120f7204ec0c700aa2a14078804908e2125c02a833d01f62d0c27386f506b24e14055945d0f1e33dc04e857f033e1b341ee40fb81ea03c402a8c4f01f60b344e740fb809211c4158832d02421b8460985bf01f61f4c3c78007018e0ba408180e3067a5004095930d0a7a339a095d401057503d602a800712c503c664f804980aa03d439a8d1715a603d40638d17009201548fd8bf719f22d0c542805501e103d660d80f4822306bc1f040f5892e56cc02a8ad300aa031c542805501ea2d0c8fd8bf701e2012207ac49706b23cbc9c280f481e3027c51c4049800e01540248d1712bd012600384972b66129402a80491272223432d40c780aa02963988030809347ec5fb8049000e30d2024c42d23f6001c02a9411111a01244ac8915125232044188827183e0edc4ae4055814a01546b740a580aa383c052835909260e1c00380f10256083c23880c717ee1e2412785f501f61aa42a788cd0e9a1f0c3c887b30eba11741888144818f03c4052812b018e323473f40c781e239fc052835901e204aca5b8471267a031c09783870bea03ec2d78110825f04c42d8813e825703c40528359070e001c095812f17ee1e2412793150d52153ca81874d0d3e05040a2c61d0e49050618c915b04e6558470c412f818e0aa2095c0f1028204c2088c58d03ae26fc4d889df048a0cfc0d78f9c818f015470780a506b2031c5fb8111049e048e4668773282d04460528bf709263cbc2208be3088610b41ac87e328b61e443cd8cac818f03c473f80a50b1a0d6406340f38a7a3392078cf470149032e354854f073a133c60c850300ca032c8bc91a328e5029602a8e0f014a03cc16689c9085a0e1c0788471268e0d7c99d94f9159221c459140f180aa029407982cd1392041c003812b14fe28d4078878913762c8c640840910623bbc4139259167503c60528a3501e6001c06b80a515920914083833f01e60b344e4888f070e4f54050882b1052205c42288550d5256443b392f714023b6414e861d0249029607982cd020e0e1c00380f1022211c469994f9024627ac4df8541014a09149ca8fc11d8e33a4097944d0c91048e0888f6301e104460788d3301e603c41668107025627ac4d492591b3e0542078c05501e60b341c3800702220d7c3c489bb268e03c2088c0f3059a0e1c0888123137e10b49db8ba10922191c0a7412381e60b34083812313d6313c4d84123822211c408380f3070e10b49db8ba1092253e432381231a062a4a091c055041a34dc6278831028a2fa2088c0f3020e048c196811117ee093c003810701e6048c196811117ee035c216924d05060554549896904ca1024771415580aa001c1068d37189e20c474981459c162e32091ca75070e34dc418882702aa2bea088d53108ce0a840918a1912d204449ea4123813e313c52a40f3824642f4079412f848a340c722807713bd048e1c380f308e217d407d8b05048a153cacd40fba3aa4c5c11540f3824628d4079800702b62fdc0918789020e015455889a9092a0e1c07d8417066601dc69a8241148a099414f812f028a20fa097cc2b1ee2351a091c0f3000e056c5fb8ab10f12041c091812f1056205c56489c9014218749f64123956204bc4158845092a05440af8829104620ac40b8417066601dc0fa861d03424d84091415188d205444df415b94be2d0c079812b020e3424097882b108a056c2d789be82b711a40a8c32d26d904ae0838387085a34cc94e84bf0882117c19386c319d204ac07d8a4508120a3c7dd412b870e04ac5648b23014210241228eca825704ac0a7cda315c504ae9f382a101420442079c107000e04ac079878902a229fc51a810700aa04bc41290c9029e2d520a8c151135228642ff861d19fd0546003812f104a20ac86488171a6e26c403b83330c3a3764092412f8bc64f5422b89be81e703cc53f8a3500aa178c097848f2b162722097c5af139503ce079810700aa0e1c2f1816f190a) (ReplayFast.packedGroup 6 0x14c2024c0031801011e0018a608067000c4c9400d88c206d2002cbe90007003401980a5000e012401c80ab1a2e0014239800d008e31641aa86d100061a4a023c047001a012400380390156345c0028105111a5562023c0470156001c0248d17000a16745a14047800e02ac0248d17000a2642006c007008e012401c8d17001a02643e080470092001c01c84a11b66345c04880ab000a1e242fd8b93013e031c85e8bb7019e2aac003918514d1033e48f8c9d1261031e00387a10c3e17845f2409f916621d445490c919022a6c87d89308133011c02480070072345c0068007009200e40558d17000a1e242fd80c70132027c06785450c3e21fc99940cf800e55fc0bb861e813f001c3d087f88133011c0248d1701321f040038039094236cc04880ab000a027a063c0470092345c04c87c1000e00e42508db3012202ac00287890bf60a94239820f217a060c66f87a11882326c04f861f0bba546411590dd059e513a04fc007116621d404f90fb1729027e45988751b2225ba04cc0470092001c01c8d17013200362158187001902663e080470092001c01c84a11b66345c04880ab000a1e242fd80cf013e026454c409f800e187c07f89748133001c00281ad0f110246239841d042a0eac1bd861b23860942023c007008e0054192804980662dca023c0330062011c1978a850156011c19780070132341a023c03300622ab40198b43008e11fc01880070bfe012404c80c7230a358c19b8d3701c6024421a88352192212c43582f704c6301406c90bd013e29a206cc00721f62e32063c99b00662d0c02380490132031c85e8789067255fc23f80071a2a496c2d5815709b2265a063c0990f122d0c023899b2a5a11fc36a85ff000e187c45490c9190208c46a2896e8133011c0198b43000e257c8c28091147642f45b440498bfe001c01c805d136a352c4814047806602ac0038047002a0c945af4047806600c409e4033809200cc02390cf1479011e01982cd0092077c023838701561f0406382110946036c260914b1b8a16a48fe86ed0c0a0262063c0f1008e02ac003803300921a040888d7910da209c22b80c71432299c2ff91770a2a04aa024c0f101b200cc00385e322a211fc22b882710da373c34b85af009203ec0838c0f157633ec5d1410794fa13045a540fb800e00cc06c8457104e21b439e80f1806616bc07880ab09822eca078c03301b2115c41290c90b5e00cc0558a99176648048bb8b80818f001c65b8a18809300cc166804903be011c1c385af17ee347c06385f10abe44dca388e46818f16bc3c480f0809300cc05580070b5e1e24683403393e600cc02484b922961cc42d4813f0efe011c055800700ba1a0400287890bf6031c07d85e30552516c2028ecd079655b4256861f021e21ac5ca8d99168503ee52283d91469031e4aa83d912dd0126019813f17fa03ec06c8d830bc6001c055800500ba1e242fd8611008e3cfc30f88ab1166209c43a946b2afa373c0ab896f1736012406340fb97fa03642f1800700ba02ac00284610f1217ec79f826712aa32c423e8d83164503660238a5e8093093411380d9037206cc6a4889c8067001c02880fb027e011c0908033219e35749c28bf7020e0122090c00700ba35740818f31024204a20a2cb59125904a64998ca714fd0486003805d1aba040c798811d84fe04a207dc0fb021b001c02841078bf61184003830f134a461448240fb8156011c09f800701f6017408385fb0f11041e5568007020e461452f4107aafe05444cd40fb81f626a202bca19126632c455d4047800e011c00d813f00ae043436c814f020d043664b8057800e0144023c0570c22083c3e08121059a325c2d78bf70f2e237c08e810d0a1e1444911868d008d048602b814513e5030e89c805c80af015c061813f000e048402e814d1362055606582cc829b001c02e814c8243015c061813f08c2001c85e8d5d0f1204442fd81212a2a24cc5528a7f0a820c22090c5fb000e0b3423083870242358c5a1412182ba243202bc0ab0186015c090800700ba083c3e08155136216bc5fb860d0f2e237ca1a810d2345055609f8007029b17fc4f98461082a32dc28c88dd17ed0486003805d0a5d015e0618477020a2fdc2fd90bd059a260409f8461029a2aeca8a89b11266015c0da805914fe048405b82fc829b2ff489d815081870e1c00380c30c1a1e5c082812f00ba17d4191843f114212c48df819b029a168a078c00700ba32ea061c13f000e030c02e8007020e27ca061c13f01e22fdc85e85fb2a323574230800701ee044430f916f115222cc19390c910ea373c2568405018624cc19b8a7e81872e54118849d0f3215ec9cc94190342030a0a8cf3f02a103c600380f100ba3a42078d0bd01e10546003861f116621d42408e2a81e3185407840eb81d624ca0a7c7970c1a083c3e0855f11be167c2878511021a011c89a868d264231520a2c4a30c220e1c3e0800700ba3fb43b1413d815604f20a0c007217a017209fc0ab177104f60818007039e25d2098c131132a0d0c5844131869e0d144a1407d9d16144403e412f800e093c082805c8257001c2d88ab50de62e6a090c48105fd01f6a1a84cf183201f483e91348223120411c4107955a32dc5fb40cfaa5254ec067918281f7001c4f2890d230a26c207ac007264a0172079c2a506a2)) (q (ReplayFast.packedGroup 6 0x14006841508c217fc28c81a10de632dc001878917ee07a45cb855f000a077c2528003059a17d4918836f2a96392422c929a809700141668051018a001c006841508c2504c43590c50bfe012c9bf877f0b621204a8d80dd0a32068465b85f517d6131416285510a6613cc09d4051800e003400285b1196e12943c481311955012e00285b100063022022c2cd0067032c018400d806200145dc85af17ee01cc02a8789001a2ab41668e09172a2c14418840b06e6119c429801c801b00c40038005059a2ee42d78bf700e601543c4800d08e2012419781df0016108c47385891e8600cc53a80df082e01dc731403380462c144289435282e055c0254023a18a43242fa8c6928964eb447f80dd03421b843bf9439099244d401181708063325c002401da86a0e64a0b400d977201544c840098b5e00164f98031000a00340a080330016001c02e8fed004e54540048b590023120c003954d0f062a4a004c0110016001c02e8fed054a11dc544820f0011004601980270016001c02e8fed2a2a1c840088a8d0a824582008c48300160a9423b8109041e001c24c804506aa051420086e1012e0074a27826904d6004487889c318ed011604591608013060c20e861b00121d52019c00b000e01747f680f51539003600180050016001c02e8fed155d00160a08027000e00c400685e1000a48cc5c6803100660034003800500ba002c24785e1004e083c02280630d8a2da2022c007036221aa019c00b000e017401980312a520032002c00d0bc20012006c0270bf6001c0248051001a009c024800724660232006c00700ba002c00683550092009c15284991bee22a40228092801b009c0248007246617ec0068b930a8a0142006c0530092001c02e820f0016003402c86c51829016600580270bf6001c45b861f0efe22a4864944b034236745b9400d8092014c0058499000e123c01385fb00ba0a94006804500b215042d58bda80b3002c0038cf52a3e04b437080dd1af9014e0138049000e48cc02e800b0006014c5c985450caa0972029c00b000e01740248033175a009c2fd80518c3e06c4454401d86aa0a9424c8e2d012e09ac00e938105bd00ce1a8884e80630434483800b000e01747f68933004e001c01992330016083c02e8f1f0062258c362896e8063001c005805d1fda009c4bd84610bf60e1c01880eb008b001c02e847700b202dc0c285f3043a088403f80a6806330d4013402986aa3072013c00700ba00543c4400b968600a4018838700921efc02881df059a009c084800b092a014c02285af0b621e245fb838f0132157ca1994670739026652c8aff0416115c2348d3505422094a4f8b8e808b00a40058007004e042402882cd0bea0d1c23892990452228405c86ad00ee3972005c049004e04240288029006201142d787891772002c7364045813201140aa80508133325c02840458092009c02880030e0204242d7878906d62ee41c48bfc804f01441668029006201240298099008a26441b18553014a17c40138007015e12342fe80ab08ae209486287cb0efe2fdc2af882f1da21ca40608459028502ae0228a5e814b16c40ef83870332001c0528a58813301440248029006201145dc8e6d10da209c22b8a5e808b014c02882cd03be00a404c8045132102660298051059a077c014800723b602bc2958c4d0dbe10fc2d88beb071a00dc195405380061c040248007204d01464f98049000e0264029805100ba4d3c5fe80ad14bd02664f98007002a014c024809900a255fc4cd8f3f1a710266003934f00b9014e0288049091a17f40148031070e001c055809913c2269c19b80d90bc60f34700925b13d226e40ab80530da207b204ccbb9000e01740148031013221cc4348049060a17f4246886d104e0cdc05a8bd714be178caa7925b1fba14f429240b582120aa43c440ab80a202d44f98029006201240558007002a01743c485fd08c222144cd86d101860e4424d881a818730d43c440ab800e0054abf85fd123602ac07b861e816b2784003801512e902ae1058461091a22a445588b3104e21d4abe84af05d612b2028c05113e63d8c014405180a205044f9405180a227cc084812f17ee012400380290062030c04988b310ea02645dc4093800e0c14070407395620df2028c00700a22642022c44f0aa602d2014caad1686001c0558015064a00a40248045021a1a5c5dc8b7306c6115c41290c5187e4eb2022c0070bfe0054192804500e61be431b8b7280e701cc00385e3002a0c9400d89ef1ad2274447a882701a101ce00380ae808b001c00a8325008a43cc0038457104a16c48628c28808b35a44e889ed0ff651aa014ca5f091617fc106800701560054192801b0006015406280490f7e03ec0148553015e2ee40868bf716e6157c2308093082a21ac28c8c952a3606940d186e70dca0394179885f06ee01145828821057e1ae46f28a46808b001c039402981f6001c02485ff01560054192801b005203c407f807d17ea01145b740ff800e00541928cb7035232bc7064029800e006c014807d00aa2eca014c029000e01540d488cb1c1903ee0558c97021903c600385ff002a03664f8804513a100a60038055005101f6062855100f9033e0018bf8818f000c5dd40ab81562ab2061c007018502ae5a18007111102960af8f6a813f000c55f409988c2) (q (ReplayFast.packedGroup 6 0x6e5c98ec9157500565d38113157d00464b78247126500360039115000e10942f7800d00d60dbc008801508260d247f0401586de0052008c36f00210056054894680231b6c5e68aef072a2f3457786bb175d00363eb90bb1ed202dc00b80e88017117497f921922020a6a002c007278a2dcc002876b000d00268e78006800b001c8e78b43000a0444003800b001a18040088abb0dc61f7400487cc8023038c3af8dfd0206411c796400d800e380c600400b800a001c499899b1c06267437187dd275a002647e887507ad00165a18005177200245568471261212343df820d023a4d3c5ca8373046a52ec5824009968600145dc847100122aec371930905c22a4a004c009000a2ee423880e32612411c9d08b94801300145dc847113362554371930905c225ba002c3030009001e0018bfa800b2eec7018bb50007001c0058005001a00e468b8473054a005401385fb0022084424f8cdf0006315c1aa8de30dde4414190806901f254c4004801d0036026ca9780f727b5006e1528473185a009416e40098092001400680110016001c01c80031bc6345c00a953106fe009c2fd87f31176278c30f400380060024241800d1a2e009c003801b0bc61194011802911c61e0c47a88fd2a9a209c43a952f023612ba014c01b00060024011805f001a001c01c8d1700220dfc5c940238012006c001800d000e345c013802311c623f443a840d0d7d008e0068d17000e00e400a801106fe25aa00dc0090006001c0068d17004e006c01188e30b7623f2011c00d000e00e468b801106fe011200dc00d000e345c00a800512410026001800d000e00e468b800b00220dfc01387f30012178c00d8bcd00962e1200dc00d000e00e468b800b002a1fcc4bd4009801a001c01c8d1700161fcc0028a4c8007003468b80270bf6001c00a80030012178c00d8465005211f40114029801a001c01c8d1700220dfc0018ba6804726740da8c168037003400380391a2e002c3f980c68023006c003800d0072345c00587f3002a041401380230bc600c41aa802900662a7449980110a822a9402895588067001c00680391026002a014c00d1a2e009c00380150072002c3f9923300522e148c2896e80530d54014845b016500c600d8007001a00e468b800b0fe6001400a80270bf600c40198a93153a122402b4033800e003401c8d1700161fcc00a80310046006c013800324662e4c12e805f12dd00c60058007001a37d401c4023800a286400d8007001a00e468b800b000a009c9198df51489006e0048007001a345c00a803900161fcc001899d157e46145e7400d96e60074006810d0b5e16c45f78457104e21b40248e6d104a001c00d800b0aa2133c5fb94171772124c1ab8d7700461ddc3b9857f1bee2ab2011c4e92b0100360068049004600742fe800b132200c43c48bf7006602742d88457104e21b47368bef17720d6409140338bc6001c0198457104e22ac865861e8067001c4df828b140500c64c8800b0b1a16bc74884cf0062280c1ce86a90a9e140c032809d06aa4ab46cb40318bc617f400580070516017c2a289bf13ca187c1a8846f11524314471933d13bd008e024800d0046001c16689eb079a2432011c2cd008d0036003805d001a10b4018400d803a008c0198991000e017408280270b56001c02e800b001a0134390918500a2001c02e835517365564354854f093210940dd8bf301de51a4377404d800e0174028955a801b009c2d5800700160134390918500be2aec603800d174501362f180270bf6002c003955b179a151430f88a9218a06c44718a9d001a2e12019c023003a178c003805d001600cc1a8846f1e5e4d7c02683cd17ca349c552404d801626144cd8d01126500ce2f1800713220f345d780f722c1008e026801d08d2178c01385ab0bf6002c003805d054a04140018c09133a133c0288c170a8a187c45488ab1166432441388751fba55f404d815718e250cc11f93130eee1dcc2ea86cb22f600cc249842d06a211bc9af845d0046054a019c1470065013600e84690bc6009c2fd80050006001c5f4899d009a013a028c4cf06aa0e74354854f00fe2fcc9568502801b1094006404b89121e0c2a2954c808f00144d44045800a2902019c003000e2f3c6e78ba6806343fc00540238016234c1a8846f054a270c24c82dd088a0b649fb80dd000a000c55f899d009e08bc07981a1114500760028a5e801b06ec7d481788013011c002c009017e0012004c005008a00340028007059a129420a8031001200740118aac803b072c62694071ff50026018802300120074556800b000a0b340198007001a17f4736886b218a4dfc3bf857129a500ce07c9438803b00240188003000a008c006809f17fe04142af8461082a000c0038033086221b442993fd00060b345d38373003900260048bf680670d3c1a28948804700141668033000a0b34025802300fa001c006800508c217fc3798cb7172200141668023018a001c006841508c2504c43590c50bfe01449bf877f192a1b84240804b0016546c06e94390a32068426486c08047001c0068005082a1184a09886b218a17fc028937f0efe3254370804b0902546c06e851903421bcc65b84a5059a002c3c48bf7172a50e411684c900460dbc14886c080a3012c0038005001a32dc166805100fa033a028c04b000e) (ReplayFast.packedGroup 6 0x1e5c04b80272335025e8fd93cf054e025c04cc01506d9025e191843f08924f3c2ba860d012e0f0c1dd87b1005a462204bc797012e009c3dd4097875e009c3d9406b8b2616447d740699f5616548454049854a11bc249845c805700ac024870b1e9a3a6c0858f0080933a747a7810b1e0500ae06387110e3a3d440858f06805300a4319802b00920176284850b0a9a023a024c14922c601bc3dd842d084610a404981d327ea0662015c7bd085a108c214809300b900a635486a1004e18cc88a8029012e18a427d807d0f56564c9a387af07ee18cc091802b1876567c7438ab105b643fc3d480690ea204ac73c8dcb01320f8c12280f31dae385c4408ede80571eac1fb87af03be18cc090846d2766552468c849305a233f408189910e0201ac02d812d1c2a3964726802b0ada1484024412d825a3c8c1428f20825b0fc4085876c82431ebc1fb86330241048e3198d7b02430b6c7e840978d4e1aa43d787ab004e024c04b879f07e6318c09081231b5104862488149032a11b486183bd1a5a0b4487f82c70e02176464340978126017461d81d70cee17ac8f384fb0615024e0298e07272a075a014c029085a108c21487b100ba014c703812080bb066480885eb116900a688a8633004e1a9c35487b7077204bc24990ff271a035c02e860b18761c3c31484bf20ba1b6c96e830d292a04ac73c80591b9602646678245209e10240148ee10f923b7202ed115025e124c9c690ff01ae1edc1dc8633004e1a843548149012618a49a3935b09ea110436d80a9025a2fdc00794e520360fec474805d21ce31e470f405da1fe124c9c6800100b6025c02e4093825e124c9c681210276460488a812f21fe1aa4249938d024204ec0cc86db0df61edc30383b9001e53948f58137276a024c47485d50b8e1764458413ba3ce13d41da41378d421a9caf79495229e0fec8bd81990af2114c14d86b3255104866d48120826338a471182791c4904be3508d530f6e0ee43198fd0825b4d1c1dc849321fe4edc9ad86db2b7e110c98d94550b961adc1838fd08257439c73c412398764fd403d41218292075c9ca8cbd0329015e02b8aba80bb1b6c08480591d9e2a0402e411b8c564792089c69500e2181c276405d80ba2bf2087c349021d044678781e51e2d043e1a683331655043603091c711e6075202fcdad03c6017a078c20101e103fe0f980fe820f041c0f281ef1c81041e7ac81e91c6d041628f8df081ff07ac72040fb80de4ab207cc0af1de2146c77940919b66024207bd491293101a60348fcb0f5103d6303921081e72a0452880a115e903c605689f281df10445ab40eb8b961892074c5210a3e3dfa036c06d28060fdcac1939c81cb0224032850281c30dec24883f881bf47f403392a481a30424008407b81a227ca028c07b00a103662f592b7263503460cc81da80bb0ac402e81e0819f3aec0f48e1a819b263c4bd87dd1339032e09b8f5503d63de204ecb7102be0272063c0c71d421c4475140c78e121c74752404d8ade0132062cbab0146292a061cfb103d23a3a060c0270e01029e0538bd4817f4c6c0cc40b99cae07a47ca40b79f2a07ac7fb40b58b82188a059c80113ae2732057d09d2146147477a40ad9c6a07bc0f28e3a81571f7455f40a98c0e167c2e0931c814f2f643718b3081030f1c0408b2e814b18a4003409f8bd6001a04ecb7102c6298a04cc3511609025e3e482968127124c236837b0fea0ef2010c301004102362a194d48117515ca33407d800a381c5fb40739d6e07c477a406b9caa3b3c0858f2a80d318e46a8405f80be07cc0f88e3080bf38fc0f78f5680bb28a40508a5680b32c4c60b86bb17d1015e5e58aa480ab28943d38a5280a73d84003405183f61c8a027c1f10005013688991948097164c80340038006487a024c00302d9011e00185b6808b000c2dc403f807e011413e8fb30b26427a022d06b0b263e9201fc787209100ce6ed8e5c80630a94a5690f4804f1aa43538023006216a43d785572b3e0db406d850719521ad4251876b0422009c31386090c524c6c9528f450a023ba4a548209033a0ecc6c990e71a4100c670180270aea1a84353802304de189c3548557004615d4018803f125a15d4081896b04ca00cc1b68039023a3cda01fc02312a900e619a833112f100ce2ba916d1ca647ec24b846f0dc21ebc0228bf680631b6c1b490e7006225ac1329065066a0ca44a2403181ae0da44a68953126e244c1a08eec804f00c408486a700461aa401385a90f5e567c5dc4027804e00cc2ba86a10d4e008c13786a900722aec07181090206042419982651e6e0db41b48e53092e11bc3d7935b1e7210444f94039806600c42ba86a10d4e008c13786a9067600e472987af021247ec5fb916d0dc2125c72981030aea099401f836908de01169ad89f3078a06ac2088fb4807f099419d8ca71e6d00e6084810306da02ec68740338aea2e52018c575172a009c35486a700462d4c08484a506da15d4350826f21b500a608480cc804f1a9c5a180238046009625092fc804740249e4401b8bde316a00ac557000d00460028bf71c0e001a006d31d000d00160018005278a2fea002cb73000a4ee40048bb9000e17bc4fb800d1c06005400887dd003500460088015802a2672008c31d00220dc44354015982e0d3c00a401d8c1632ca008c011007e)))) (q (q (ReplayFast.packedGroup 6 0x70e1b782b50131070606d873b1bd602620dfc149024241ba028c2070f5e0142095c55f2a8504060808a6081d307c4074411b8fba2ee2080c6e3145d01867ec8fd70e123f6a026c369059e12f201dc04d00760292026c17700c201940da80478b82053a01dc08509ee1404095900700763ff40ef858d003a00ec0fb81010386192c02680471132230c1438f7722b6500c3378f830d361c2414c82931f023dec6b58f6e8203426484f804d1ef900ee01d84fd020100ee01d81bf0cd6061c08d41bf89e63efc0df84f3003a3fc20dfc4ff09e60a4c80340e381c62cc20deceab26e506ee23295328183157c0d94079931e25ec1a589971266248403c8962800f0304003402f805e001a095c12b000d049e093800683735674003405180a2001a0dac83b000d06ce9558006828b051400341b18c62001a033c067000d044e0898006805300a4003405d80ba001a079c0f3000d03ae0758006815302a400340bf817e001a07ac0f5000d046e08d8006816b02d40034027804e001a00dc01b000d008e0118006804b009400341af8ebe001a0d6d1cd000d06ae6ba8006834f138400341a5a792001a0d1c575000d067e88a8006833723bc0034193a662001a0c8d323000d062ead48006830f571400341858e1e001a0c1d3f5000d060698d800682fb4dbc003417991da001a0bbc607000d05d6304800682e3182c003416f8a9a001a0a7c625000d052e3108006829317bc00341218bda001a086c203003a0802084c0070bd645ca07fc8c9000d03be00385cd0b8a189205cc0b91c72390a05cc1ef03d23d6a059c0ef016502de7c585931fe102ae701800681372a740558aba812b01d407f4093807e0a4c13c8fa680a713b4284403d9f9e3f841428e488017001c2f7931d0212024c003930f00160b241a880d113e64c8c01e8e03001201f42388053041e02dc25a875f0b9a0e7c1698513033602541f281d6812b18a4701805304921c0499180b909fa564c9ca814a8127001c987800b05aa0d4406889f30136380c004832700fa04240298e07012618a43af870117ee14f42fc81a9024202547c98f991f2a1c2c6f7400ba72a002a05bc7010206092405b8149021a395a090c0e326ee369a005c10900120da4249800726464c3c01e85ef1c0611c4107938d222a1d7cae99545289a04842e6839f001503fe71d81eb01c901f6003810900ee01f44f9407580ea07cc07240c1846e108c24893f508da1dec1bd90c3118e053c0c98cbd0f7a0ef43ce945b1ad64a8407f8c6321fe17640608c8682db2a0457980a18142293a0b5ca5f01462f5a0b4c22d10f2038c9bd8b1a81ff374c07f406ba2ba09d2034c06b00d103be20c80ee807300e41a5898e82cf41bca4881d482cb3b040f58ef482bf2f5c35d8b0482bb2ee40adc7dd180105569c88006820b01bc8e081da81f34cbc003402f8c0e447c017883a815f02bc08280f880ab015451186bb14a9054e532815f02a32ddc0b08a3a829f107c3bd94b4829b0a9424c90e515f1051e2aa8006828b181c43241438f5e152a09fc13f0b2a164478c4141a922077209fcf4b0b263c72077c0b313ae03ba09dc0d7054a428209bc349177100160028bf68083010429491aa82671644727412f80120c9c9a38349069a2eda080d1e7000d01162b6920522220112033c1030202019cad4412598222f143ee8c0e81cb392c0f48f8a81b30394286409188da109c68c408d89320242031c2891c7500762168007239e0072028cd8726390076096812500a2001c0fd81fd00ea0214043842b02562fdc0978133222a18a427e84f701b2152c3d6801d0a4e28544978ab3154211941a7808c803b182c8fe823d003a45fc066847b01321c640314133800e04b40fe81df0c52407c7b584fd00064012097c42b025e24ac5078a9b15060d34234808d222a2a5a097c60b23fa00748bf8099007202047f5412d800e1404314406396e22f54031886d104e49645344125800e473c0288125149201440968bf7025e049452e8a610fba48cc2128a40824b01d40038051010e04b4097813317ee07ec2028137222a18a429e84f70a961dfc09d8bd501463d7441588170692049209dc465069e02345ec87dd0ee104de5db812d17ee04dc09d9233084a2e0209dc137027504f62ca8f90827704bc0968bf703f610949578b86826f01d40038051010e04b4097813317ee180c0fd91150c5214f427b85010a96012c1a6877f0e222eec24787cf11f2205c7328ba882672fdc202898f026e04cc4be84250856259c777895a826711942408133131d04de202891912460d2c3ee8315084a245a097c087025a2fdc028812f131e24844ba8465090204ce202834b095221ac8648c81084a25ba097cbb9080a001c0288a5f0c1213841a4846509024504254412d800e07ec095c6070c52189427b8f3a82533afc2c98ef8824f181c2d085c10c49048e2ca8ebc81d7170c07540b19d72164c7734051800e00440fe85ef096211044768133016202d40284039821e00e44a5404b80963e42070c41b01c1030639c80c082430a9467940298aae00a208ec7dd063d00e619980388217049c37f40ffabde335a074cf8501d23ad2079c5ef11da00dc46840c79b52474204bc11d0251020e00393cf1d1a025c3cb93910c5202a427a87b3239e020a04bc097000d030e07f80c2812f) (q (ReplayFast.packedGroup 6 0x28e200dc00917f900660408f2c802727cc0bc8106800300540bb81710b7e00040898013003600d400480630032075c72d806f1aaa03ec15c91c107d24cb40e18fc909de05e402740198002018c4f98033002a0004031800913e605dc0b88175003100d600a801b002600042df85c9006a13cc27b845901b100d600089f302ee05c408280948037004c00089f302ee16fc2e4868709f213c4276858100de1ec404a4013800227cc0bb8171002601e46d480370069004e009803f003600044f98177007a076ca2884ed225e1a843dc403d82e2004c01f801b000227cc0bb82b9006a514401e401b8002044c4f9817702e2006c0c6817b1aaa01e404a83ad014a13d48d34079802a4a6a01fc0130002044c4f9817702e200fc00d817b0762355404a84f909e613dc65a83ff02f204947c7403f802600044f9817702e200fc6d482b92302024c0ed403f80c602b41d88094802700044f98013033200d40b8803f0002044c0bb8da900de13b435080a509ee4b2c8d3401393e616fc0458811044a004c03c80ac80270054000806500260222045c03f000205dc3c084ed0c82459a01fc00102ee00fc0458781007b13b4897803c811700044f981770b7e20441128079015a13e427984f716c501e60cf80d4807f00044f98177033200d4037916309da00f635087b2806b018c0564001800205dc5fb80a5010a051c01a89f302ea16b403c4035814a00044f985bf0b9200d403a80e5221a00f427e9294807b00544f98001006a474c045801502ee2fdc000803513e601d48e98085028e05c40ba85c91006063c04d8e3b0a023434084803e806b00540bb8bf70002152c042814713e605c40ba85bf0b921eb42c084fd0033033404d9262800305dc0b885c91b52075c00c8035014a00f415c83ef07d6024c0848000807b05c44f981770b7e172401c80c70ef605fc94a40398b9206cc27e81da806b00640bb81711b5246040eb89f3006a076c15c83ef07d602f201ac17702e2024a00cc17702e2024c00c817702e2075c6d48035014a05bc27d956b0f660fbc3de4035803200240b8817703ae36a42e685bf0a0a05bc46b80d5102200d4ab291bf0072026415c803c81ab00540bb81711ce900660b881770b9203546069433003103560b8817703ae17244f985bf01aa16142df84b1044a076c13083ef07d6000206ac5c9100605dc0b881d71b52559406a919f1fa103562e4880307de02f68cf800182ee2fdc00081330b223efc13d8fd2803300540bb81710b7e36a4606811500320352049c01528ae0452048c015020500e600a803880f3302460387dd177d01c609581b480c713dc0524061809a27ca01ac149041e11dc0a688108027004c01a80f280a304440f881eb1e11013e05e8fc0807f00fc0278293050e3e6c81a404f809e024c13c859320ed013e82b85931f4100e60878038808f038c54f402f80060034023953d005d011e88f80710d2a15f41769216805f000c724402ba2c6405c897400d801a37cc0bb80030d321424015842b1f923984023802e8057000c34c850b02de0242006c0030d32142c284800d1f92071c0c3400d97ee1a640018fb91cc20a5474085930b2238f41fb8e88800705e4015800d00a2013c00e802b001a01440ef800280a313f47f3402b82f214047f3400d83ee0032001d07f2106000c7bc4011802203e40158155001a081c212800917ee014408680a480a3469c88f92850a96012c14a85bd1cba1c4472b402b81f200341008189040e1094215800925ce0ee47e4934126ae467c0c988f1119e15f45fb8061000204f42ca80628023003410384250856080402680090236020c0288127223e469c6d293172682010c9ab82cf002223c40ce8079232200aa08dc00d040e1094215820117ee0014a8480a502de043408d91a707724bb43d9912f0a11046e2cd911f0a95043627a814281d7003407c80830156081c1008f9917ee10ac2ca80852a1244bc00040b788ca06ec9b98abc810f150c05192b10431003600680a509ee140400e8bf7009602dc08687bd07720a4c9424085a01a164c7cc407f809a016e004811b17f900ee1dc88ea801b00ec00684df0cbd00ae015805a809b0294075804d0392021c002801d00122fdc0b784f70a0201fc237846d1ee202140b680d70db63bec2c990150b223b041fb902080ff072428084fd00fe021c9a3801d00123464984835104da057c3de83b901d9057e0e4801d253a021c9a380091a320d44081809703be3ca478580031e4903ae0e480871321024608c87bc810b057c5fe40218042455a026c04d085a072a026c0090392021c01d84df003a1eec6f9879b22b601340488f7101d901360e48085003a00ec26f800d0b8206d40db9051156200249a38df30f761e6c8ad80eb010e43fc081804d01d9072621681c881ff13bc07f4101820229720e5c0a50a0207261048029040d013e7af8fe9009e3f8a0e3c09f0856165c63990d709fa052a0cad4570329039607281c709ee02dc0dc8bf6838f05e47f9416382a23aca050cc7902c62a04050416398f22a0457d41619f7a21dc06b40c9838a05840b18a13019228aa091c1c70b22048a0e3cec50b263bf20bcc53d014902f605e8e83052a4232092c0e717ed035640880d502f1026e09289f30352026a0a9c0e71c7505460a8838702c6054a0e2c567154d) (ReplayFast.packedGroup 6 0x2c00084831f8a069c5eb400594be00140198aad002a00840d0801100350086005800728964324435801b198a2ee2002c015006600140088c010106068c80d8027203e01b47ef872f050e3e1c7fd4005804200240058015006600140be8083034603ac0908bd501463b540df81408067006c00081a70066297c0058007155a2ee40b58bd7091e0d3c0b9403393e6300404181a317ee075c01940358b5a2fda014c001029d00860048a5c8027002404c40078002005402681af000e108c21481a7002600841088185031612540c1925f01de02fc65f81d91846019c069802900920284759402180020604010403381ce3e62010c001035e001c2118429009a27cc00981990042075c05c80a509ee02145fb4021800201340d7800708520664009842303ae27cc0568013009a001c4f98423024a000400a80070846004c0108bf7009a389c0d784290332075c4f985ad006607144c8403382a23c22010c001002a001c01092650f5a004c5fb80a509ee13f4280804d1c4e069c0d790410852066421181d713e600243f286db1ee219b401185bd01ce00dc7618eb1006a04a2010c001002a004c5fb80a5000e13dc0268e27034e06bc820842303ae04fc0918097264a00da009c001002a01340d78007085200840cc81a7002600cc99280d7006e3aca019c021005300040268007085206bc00fc15113e5004e000804d035e001c214802113e605440008015009a001c0098185227e06bc2148021033227cc71980770015004e00080150042020c0268007034e27cc0048429084610140d7801313224154064804700ee0d340b480871425004e00080150206001c00480830e0201340d78429004206640d389f30846004c91d82ef003e00a408080a7014638440f78ea6805338bc0f78f10803f005438081991212007c788401380020054003800901061c0402681af085200840cc81a713e600e408080a71212028c0199041002600a409340399e36079478840339d52079475340298002001c02681af085200840cc89f309ee02b2010c001000e06b401091f303721eb42778192804300042af81ad013e001c21481af009a00a472380c10f5a03fa003c0010302000400a80210f7a069c00381af009a00cca28808f0772162c284911f206100ce03081db002a00cc003804d007248ec89f818480730054026803300c2062c01c403d802a025a01cc0fd012e0142019c0210f7a01840ed80330cd2008400380330c72456c07640338926008461b88c080430184010812d03b50086000801500c206bc026802928a2162c0bc802109ea030a010c001002a00a40c58021034e018402681af28a2162c00586a1000e09cc18b80710086539403b8001002a01840c581a7035e04c404b90ff006e033c0f58e128043000400a802900c201340d794510b16062c0038bf701ce38ec014807500c1001e02689f300020054003879f0f7600cc0e880090d4e1edc9f58491034606bc0d380290d4257bc01c81ad029602d42e3814502f20084278877d27a21ccc8808bd700d6058407480ae8073001c3cf87bb09ea02a2010c46d218600846b640338b4a13d407a4007833e001c0048038800f000400a8033000e01840d7804d01ae41bc87f80e11d5a03dc02f4039a946000400a8033000e01840d181af0072055c5fb86db006e05944c8805900aa015c3558831104e08645eb4039800200cc0038061035e2fdc36d803700e6015c0d48eb103e23aea01bc015014100ce000801500c212440d7804d030a06c40c18c3b097601ec05f846f021602840b1400780c2001c0ed804d0125001e000804d1b5206bc0638007230100660c0800182ee2fdc0048000801700544c84001802a264400a80a50002018402685bf0b92006425f800b006600dc8e9807501ca443427e8459252a065201bc00100c200a401c4033802a00040528019097e002c0b7817700c201340b8803303ae00a40b3933b1af62f5c2378a8102c500ce00a8001014a12fc00583270a7a018402681710bf2474c03a819908da4e7c2d6847b09262a9c04b86ea80330054052817700020184026817102ea108c21481d7021a0064019867909ee06442a5804b010a16f40738f531f2a00d6388809c806705c4000804d02ee075c03080ad033201f40a9401982e2000402681770846075c05280610032498c0b88001009a05dc21181d70b7e172427e84f70b021eb42a5401982e200040738060800b00245ff4001800205c45564001802a00d401b81750066047c0bb8001000a00245fb81710032415464990c910d600f452e933701022cdc05b403d800201fc01b4019802a00d401b800902ea00cc3808171020600f43ee80bb003100f600a8035006e00cc0bb8001000a05c42fc8cdb164e28bc2328097219900d600a803702ea00cc000800902e225d44c789090fba00d4706403782ea3002019c175180200540bb8001000a00245fb85cd091e00cc4ba898f0fba48cc01b886b023a00f45118917011a12ac48a403d802a00cc4ba8009131e1f7401b886b069606ea01bc01500660004004898f091e05c42fc803680670054247800102e217e402d801b177200cc01e8cc48067005400d8bb9069e016c0bb8bf72466123c000800502e217e45208033007b21ac01bd0c9046200d60d08010806700540bb80050b9a54cc0de8461011a))) (q (ReplayFast.packedGroup 4 0xbc74290911f5a01142c9908709de4222000c027033e001c026858d0016004c0068001008e000c0178fad0b261654844909304ae44bc01080388003003400380130346002c000802713e6029401d84f7026a0ee401a403b800e27cc0058027009a01a43d6803b0195003600380130346002c013804d0b1a005c00689f3009600442d4805d0f5a1a2a006c017000e004c0058027033e0134001800d2112164484987ad023100fe01f804a802f01342c680fb22c606aa007c04d0b1a18e42768065001e005c00c80ab032e03c200dc0e700990016002815b0035013600d8007000a2fdc041815c8097020c0d181d6802b005408d4041802a0102024c0150275002e09b800a80632a040054009801200c2023c0d10015010e0048ca8807f0054661403982b2002a01bc015227d00d6610800a80670adc005402d802a4102000c0010059008600a906e80230054a714005800206bc0038005002200845dd800b000e05f407c808323fa037c01b812117ee04bc4f980330b5a0312010c011000a008401a8a61006f001c05281c11fdd00d60058009025e0d3c4f98a6b01f2020c01a8a628043002c0088005000e04dc0104033802a53aca488ed4804300040d38179000e3fbc009800b033603741868f75034a2fa2008c00b000e04dc52f80071772) (q (ReplayFast.packedGroup 3 0x52004c04d13e616b400c8bee800700040d280250046009c0d18007001600243de81390cce1de40018199003e02cc7bc4003809a1634001802b0a110026003800b004e003400080070346002c0d284a10046009c0cf804d085e2f5c00880a5001e0024016804900821422004c0b1006211cc0044011800e068c0058027009a163403680111cc1000601380070002002c009800d805e3fa2000c03f0002068c003800b002600344f98033094e006c01040338346001c01380010f7a004c006842f033e27cc019800b0f82024401b80db0946010c09a86b5073d0086253803d1e290036003800b004e029402681df0006) (ReplayFast.packedGroup 2 0x1000e00145dc4001809a1634013800100463d9c0d286f7000619ac08b800b075a00a40a4809f00125424029400b8002009c01180030cd6002407880170a1100260008003004e069437b8117003a0022001c0ab0032000400181a5060e0024013800b09c603b2005c04d0b1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37573 : (runProg 6 (evenMask 217) (s37573,get4 s37573 0) p37573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h62 h80 h84 h100 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4641 u39 39) u62 62) u103 103) u126 126)
  have u81 := (R (R (R (R Z4642 u39 39) u62 62) u103 103) u126 126)
  have u33 := (R (R (R (R Z4643 u39 39) u62 62) u103 103) u126 126)
  have u97 := (R (R (R (R Z4644 u39 39) u62 62) u103 103) u126 126)
  have u20 := (R (R (R (R (R Z5395 u39 39) u62 62) u84 84) u103 103) u126 126)
  have good : Claims4 f s37573 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R (R Z7450 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R (R Z613 u80 80) u108 108),Z5046,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1411,(R (R (R (R Z5837 u39 39) u62 62) u103 103) u126 126),Z1411,Z1411⟩,⟨(R u45 Z2394 45),Z6666,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z178,Z3639,Z7635,Z178⟩,⟨(R u20 Z995 20),Z5234,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u29 Z1556 29),Z6086,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2591 49),Z6820,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4734,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1175,(R (R Z5482 u39 39) u103 103),Z1175,Z1175⟩,⟨(R u100 Z1863 100),Z6282,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2837 u103 103),Z7022,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z496,Z4869,Z496,Z496⟩,⟨(R u93 Z1292 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2183 u108 108),Z6440,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3012,Z7260,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3427,(R (R Z7481 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z714,Z5093,Z714,Z714⟩,⟨Z1445,Z5964,Z1445,Z1445⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6733 u16 16) u80 80),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z261,Z3733,Z7706,Z261⟩,⟨(R u29 Z1044 29),Z5278,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u93 Z1594 93),Z6132,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z6874,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4766 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1198,Z5528,Z1198,Z1198⟩,⟨Z1943,(R (R Z6312 u16 16) u80 80),Z1943,Z1943⟩,⟨Z2853,(R (R Z7069 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z512,Z4906,Z512,Z512⟩,⟨Z1337,Z5697,Z1337,Z1337⟩,⟨(R Z2237 u108 108),Z6480,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3037,Z7314,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3512,Z7506,(R u65 Z68 65)⟩,⟨Z776,(R (R Z5130 u39 39) u103 103),Z776,Z776⟩,⟨(R u93 Z1485 93),Z5998,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2512 113),Z6771,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z286,Z3795,Z286,Z286⟩,⟨Z1118,Z5420,Z1118,Z1118⟩,⟨(R (R Z1658 u80 80) u128 128),Z6184,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2757,Z6927,Z2757,Z2757⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4805 u39 39) u103 103),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u20 Z1214 20),(R (R Z5562 u39 39) u103 103),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2045,(R (R (R Z6346 u16 16) u80 80) u128 128),Z2045,Z2045⟩,⟨Z2882,Z7109,Z2882,Z2882⟩⟩,⟨⟨Z547,Z4967,Z547,Z547⟩,⟨Z1357,Z5737,Z1357,Z1357⟩,⟨(R u109 Z2314 109),Z6520,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7403 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,Z7570,(R u65 Z116 65)⟩,⟨(R Z934 u81 81),(R (R Z5171 u39 39) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1501 29),Z6036,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2553 113),Z6794,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z305,Z3852,Z305,Z305⟩,⟨Z1144,Z5447,Z1144,Z1144⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),(R Z6232 u128 128),(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,⟨Z2787,Z6957,Z2787,Z2787⟩⟩,⟨⟨Z472,Z4831,Z472,Z472⟩,⟨Z1243,Z5602,Z1243,Z1243⟩,⟨(R u109 Z2115 109),(R Z6398 u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2934 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z567,(R (R Z5004 u39 39) u103 103),Z567,Z567⟩,⟨Z1386,(R (R Z5805 u62 62) u126 126),Z1386,Z1386⟩,⟨(R u45 Z2331 45),Z6562,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3284,(R (R Z7423 u16 16) u80 80),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3372,(R (R Z7457 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R (R Z617 u80 80) u108 108),Z5058,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u20 Z1415 20),(R (R Z5852 u62 62) u126 126),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2411 109),Z6694,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3645,Z7654,(R Z188 u84 84)⟩,⟨(R u20 Z999 20),(R (R Z5245 u62 62) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u29 Z1566 29),Z6096,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2605 113),Z6827,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z353,Z4744,Z353,Z353⟩,⟨Z1182,Z5490,Z1182,Z1182⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z6293 u16 16) u80 80),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2841,Z7037,Z2841,Z2841⟩⟩,⟨⟨Z500,(R (R Z4876 u39 39) u103 103),Z500,Z500⟩,⟨Z1309,(R (R Z5672 u39 39) u103 103),Z1309,Z1309⟩,⟨Z2187,(R Z6448 u128 128),Z2187,Z2187⟩,⟨(R Z3023 u60 60),(R (R Z7294 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,(R (R Z7486 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z721 u80 80),Z5101,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u124 Z1452 124),Z5974,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6737,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z265,Z3758,(R Z7811 u128 128),Z265⟩,⟨(R u93 Z1077 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1627 u16 16),Z6146,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u124 (R u100 Z2671 100) 124),Z6885,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩⟩,⟨⟨Z382,Z4771,Z382,Z382⟩,⟨(R u20 Z1202 20),Z5535,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1963,(R (R Z6318 u16 16) u80 80),Z1963,Z1963⟩,⟨Z2859,(R (R Z7076 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z519,(R (R Z4919 u62 62) u126 126),Z519,Z519⟩,⟨Z1344,(R (R Z5717 u39 39) u103 103),Z1344,Z1344⟩,⟨Z2241,Z6488,Z2241,Z2241⟩,⟨Z3051,Z7332,Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z87,Z3538,Z7513,Z87⟩,⟨Z900,(R (R Z5140 u39 39) u103 103),Z900,Z900⟩,⟨(R u93 Z1489 93),Z6012,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2524 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z290,Z3813,Z290,Z290⟩,⟨Z1124,(R (R Z5429 u62 62) u126 126),Z1124,Z1124⟩,⟨(R (R Z1734 u33 33) u36 36),Z6192,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,⟨Z2764,(R (R Z6934 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),Z4812,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1218 20),(R (R Z5570 u62 62) u126 126),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R (R Z2053 u36 36) u39 39),Z6350,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨Z2889,Z7122,Z2889,Z2889⟩⟩,⟨⟨Z554,(R (R Z4977 u62 62) u126 126),Z554,Z554⟩,⟨Z1362,Z5743,Z1362,Z1362⟩,⟨(R u109 Z2318 109),(R Z6530 u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3216,(R (R Z7408 u16 16) u80 80),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,Z7578,(R u65 Z126 65)⟩,⟨Z979,(R (R Z5188 u62 62) u126 126),Z979,Z979⟩,⟨(R u29 Z1506 29),Z6050,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2557 113),Z6801,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3861,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1148,(R (R Z5456 u39 39) u103 103),Z1148,Z1148⟩,⟨(R u100 Z1799 100),Z6244,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2810 u39 39),Z6974,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z478,Z4840,Z478,Z478⟩,⟨(R Z1250 u84 84),(R (R Z5623 u62 62) u126 126),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R Z2133 u97 97),Z6408,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2966,(R (R Z7200 u16 16) u80 80),Z2966,Z2966⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z5021 u39 39) u103 103),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1392,(R (R Z5816 u62 62) u126 126),Z1392,Z1392⟩,⟨(R u45 Z2338 45),Z6584,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3320,(R (R Z7428 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3385,(R (R Z7463 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5064,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u20 Z1421 20),(R (R Z5862 u62 62) u126 126),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2424 109),Z6713,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3675,Z7675,(R u65 Z221 65)⟩,⟨(R u20 Z1003 20),Z5254,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u93 Z1580 93),Z6108,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2615 113),Z6833,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z359,Z4751,Z359,Z359⟩,⟨Z1187,Z5505,Z1187,Z1187⟩,⟨(R u109 Z1906 109),(R (R Z6300 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2845,Z7049,Z2845,Z2845⟩⟩,⟨⟨Z504,(R (R (R (R Z4881 u39 39) u62 62) u103 103) u126 126),Z504,Z504⟩,⟨Z1323,(R (R Z5681 u39 39) u103 103),Z1323,Z1323⟩,⟨(R u44 Z2197 44),Z6456,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3028 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3462,Z7490,(R u1 Z45 1)⟩,⟨(R Z747 u16 16),Z5108,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1468 29),Z5982,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2492 49),Z6748,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z275,Z3763,Z275,Z275⟩,⟨Z1095,Z5292,Z1095,Z1095⟩,⟨(R Z1631 u16 16),Z6162,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2713 113),Z6901,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z391,Z4780,Z391,Z391⟩,⟨(R u20 Z1206 20),(R (R Z5551 u39 39) u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1971,(R (R Z6330 u16 16) u80 80),Z1971,Z1971⟩,⟨Z2867,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z536,(R (R Z4935 u62 62) u126 126),Z536,Z536⟩,⟨Z1349,(R (R Z5725 u39 39) u103 103),Z1349,Z1349⟩,⟨(R u44 Z2255 44),Z6496,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 Z3093 124),Z7345,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3563,Z7519,(R u1 Z91 1)⟩,⟨Z926,Z5158,Z926,Z926⟩,⟨(R u93 Z1493 93),Z6020,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2528 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z294,Z3823,Z294,Z294⟩,⟨Z1134,Z5434,Z1134,Z1134⟩,⟨(R u100 Z1750 100),Z6202,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2776,(R (R Z6942 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z447 65),Z4819,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1229,(R (R Z5582 u62 62) u126 126),Z1229,Z1229⟩,⟨(R u100 Z2069 100),Z6366,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2893,Z7163,Z2893,Z2893⟩⟩,⟨⟨Z558,(R (R Z4983 u39 39) u103 103),Z558,Z558⟩,⟨Z1370,(R (R Z5789 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u109 Z2322 109),Z6538,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3258 u128 128),(R (R Z7412 u16 16) u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,Z7583,(R u65 Z130 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z5213,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u93 Z1529 93),Z6058,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2576 49),Z6807,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z329,Z3880,Z329,Z329⟩,⟨Z1158,Z5463,Z1158,Z1158⟩,⟨(R u100 Z1847 100),Z6252,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2818,Z6982,Z2818,Z2818⟩⟩,⟨⟨Z483,Z4848,Z483,Z483⟩,⟨Z1254,(R (R Z5628 u39 39) u103 103),Z1254,Z1254⟩,⟨(R u44 Z2152 44),Z6416,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z2972 u60 60) u62 62),Z7210,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z5032 u39 39) u103 103),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1400,(R (R Z5822 u39 39) u103 103),Z1400,Z1400⟩,⟨(R u109 Z2360 109),Z6594,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3325,(R (R Z7435 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3412,(R (R (R Z7467 u16 16) u80 80) u128 128),(R u65 Z28 65)⟩,⟨(R Z693 u16 16),(R (R Z5071 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u20 Z1430 20),Z5954,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u44 Z2441 44),Z6719,(R u44 Z2441 44),(R u44 Z2441 44)⟩⟩,⟨⟨Z244,Z3699,Z7688,Z244⟩,⟨(R u20 Z1007 20),(R (R Z5260 u39 39) u103 103),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u93 Z1590 93),Z6120,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2628,Z6857,Z2628,Z2628⟩⟩,⟨⟨Z366,Z4757,Z366,Z366⟩,⟨Z1193,Z5523,Z1193,Z1193⟩,⟨Z1928,(R (R Z6304 u16 16) u80 80),Z1928,Z1928⟩,⟨Z2849,Z7059,Z2849,Z2849⟩⟩,⟨⟨Z508,Z4888,Z508,Z508⟩,⟨Z1330,Z5689,Z1330,Z1330⟩,⟨Z2229,Z6470,Z2229,Z2229⟩,⟨(R u124 Z3032 124),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,Z7496,(R u65 Z64 65)⟩,⟨(R Z771 u80 80),(R (R Z5119 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1474 29),Z5990,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2506 113),(R Z6763 u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z282,Z3773,Z282,Z282⟩,⟨Z1111,(R (R Z5301 u62 62) u126 126),Z1111,Z1111⟩,⟨(R Z1654 u128 128),(R (R Z6174 u16 16) u80 80),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2734,Z6920,Z2734,Z2734⟩⟩,⟨⟨(R Z400 u80 80),Z4800,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1210,(R (R Z5557 u62 62) u126 126),Z1210,Z1210⟩,⟨Z1975,(R (R Z6338 u16 16) u80 80),Z1975,Z1975⟩,⟨Z2873,Z7096,Z2873,Z2873⟩⟩,⟨⟨Z543,(R (R Z4958 u39 39) u103 103),Z543,Z543⟩,⟨Z1353,(R (R (R (R Z5730 u39 39) u62 62) u103 103) u126 126),Z1353,Z1353⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u60 60),Z6510,(R (R u44 (R Z2268 u36 36) 44) u60 60),(R (R u44 (R Z2268 u36 36) 44) u60 60)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7399 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,Z7552,(R u1 Z101 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5165 u39 39) u103 103),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u93 Z1497 93),(R Z6028 u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2549 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z298,Z3830,Z298,Z298⟩,⟨Z1139,Z5442,Z1139,Z1139⟩,⟨Z1755,Z6220,Z1755,Z1755⟩,⟨Z2783,Z6953,Z2783,Z2783⟩⟩,⟨⟨Z460,Z4826,Z460,Z460⟩,⟨Z1236,Z5589,Z1236,Z1236⟩,⟨(R u100 Z2075 100),Z6383,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u113 Z2921 113),Z7180,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z562,(R (R Z4994 u39 39) u103 103),Z562,Z562⟩,⟨Z1382,(R (R Z5795 u39 39) u103 103),Z1382,Z1382⟩,⟨(R u109 Z2326 109),Z6554,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3263,(R (R Z7418 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3632,Z7606,(R Z163 u36 36)⟩,⟨(R u20 Z991 20),Z5224,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1552 u126 126),Z6070,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2586 49),Z6813,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z340,Z3884,Z340,Z340⟩,⟨Z1170,Z5477,Z1170,Z1170⟩,⟨(R u100 Z1854 100),Z6270,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2831,Z7003,Z2831,Z2831⟩⟩,⟨⟨Z489,Z4855,Z489,Z489⟩,⟨(R Z1278 u17 17),(R (R Z5641 u62 62) u126 126),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2172,Z6432,Z2172,Z2172⟩,⟨(R u124 Z2987 124),Z7227,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z594,Z5037,Z594,Z594⟩,⟨Z1407,(R (R Z5827 u39 39) u103 103),Z1407,Z1407⟩,⟨Z2382,Z6656,Z2382,Z2382⟩,⟨Z3335,(R (R Z7442 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,(R (R Z7451 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R (R Z614 u80 80) u108 108),(R (R Z5052 u62 62) u126 126),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1412,Z5839,Z1412,Z1412⟩,⟨(R u45 Z2395 45),Z6680,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u100 Z180 100),Z3641,Z7637,(R u100 Z180 100)⟩,⟨(R u20 Z996 20),Z5236,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u29 Z1557 29),Z6090,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2602 113),Z6821,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4738,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1179,(R (R Z5484 u39 39) u103 103),Z1179,Z1179⟩,⟨(R (R u100 Z1865 100) u108 108),Z6284,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R Z2838 u103 103),Z7023,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z497,Z4872,Z497,Z497⟩,⟨(R u93 Z1293 93),Z5656,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2184 u108 108),Z6442,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3018,Z7261,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,(R (R (R Z7482 u16 16) u80 80) u128 128),(R u1 Z38 1)⟩,⟨(R Z718 u80 80),(R (R Z5094 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u124 Z1446 124),Z5966,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6734,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z262,Z3735,Z7707,Z262⟩,⟨(R u29 Z1051 29),Z5281,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u93 Z1595 93),Z6134,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u124 Z2665 124),(R Z6877 u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z378 u16 16),Z4767,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1199,(R (R Z5530 u62 62) u126 126),Z1199,Z1199⟩,⟨Z1948,(R (R Z6314 u16 16) u80 80),Z1948,Z1948⟩,⟨Z2854,(R (R Z7071 u16 16) u80 80),Z2854,Z2854⟩⟩,⟨⟨Z513,Z4907,Z513,Z513⟩,⟨Z1341,(R (R Z5703 u62 62) u126 126),Z1341,Z1341⟩,⟨(R Z2238 u108 108),Z6482,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3041,Z7315,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3527,Z7507,(R u65 Z69 65)⟩,⟨Z883,Z5131,Z883,Z883⟩,⟨(R u93 Z1486 93),Z6000,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2515 113),(R Z6778 u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z287,Z3799,Z287,Z287⟩,⟨Z1119,(R (R Z5423 u39 39) u103 103),Z1119,Z1119⟩,⟨Z1712,Z6186,Z1712,Z1712⟩,⟨(R Z2758 u62 62),Z6928,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R Z405 u80 80),Z4806,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1215,(R (R (R (R Z5564 u39 39) u62 62) u103 103) u126 126),Z1215,Z1215⟩,⟨Z2046,(R (R (R Z6347 u16 16) u80 80) u128 128),Z2046,Z2046⟩,⟨Z2885,Z7110,Z2885,Z2885⟩⟩,⟨⟨Z548,Z4970,Z548,Z548⟩,⟨Z1358,Z5739,Z1358,Z1358⟩,⟨(R u109 Z2315 109),Z6524,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7405 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3594,Z7572,(R u65 Z117 65)⟩,⟨Z936,Z5174,Z936,Z936⟩,⟨(R u29 Z1502 29),Z6038,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2554 113),Z6795,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,Z3854,Z308,Z308⟩,⟨Z1145,(R (R Z5452 u62 62) u126 126),Z1145,Z1145⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R Z6234 u16 16) u80 80),(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,⟨Z2796,Z6960,Z2796,Z2796⟩⟩,⟨⟨Z475,(R (R Z4836 u62 62) u126 126),Z475,Z475⟩,⟨Z1247,(R (R Z5606 u62 62) u126 126),Z1247,Z1247⟩,⟨(R u109 Z2116 109),Z6402,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2939 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z568,Z5008,Z568,Z568⟩,⟨Z1388,Z5807,Z1388,Z1388⟩,⟨(R u45 Z2333 45),(R Z6568 u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3317,(R (R Z7424 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3373,(R (R Z7459 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z5059,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1416,Z5853,Z1416,Z1416⟩,⟨(R u109 Z2412 109),Z6696,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z194,Z3647,Z7658,Z194⟩,⟨(R u20 Z1000 20),Z5246,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u29 Z1567 29),(R Z6098 u128 128),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2612 113),(R Z6828 u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z354,Z4745,Z354,Z354⟩,⟨Z1183,(R (R Z5492 u62 62) u126 126),Z1183,Z1183⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R Z6294 u16 16) u80 80),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2842,(R (R Z7038 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨Z501,(R (R Z4877 u39 39) u103 103),Z501,Z501⟩,⟨Z1310,Z5673,Z1310,Z1310⟩,⟨(R Z2188 u108 108),Z6450,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3024 u60 60),(R (R Z7296 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,(R (R (R Z7487 u16 16) u80 80) u128 128),(R u1 Z42 1)⟩,⟨Z722,Z5102,Z722,Z722⟩,⟨(R u124 Z1455 124),Z5977,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6740,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z267,Z3759,Z267,Z267⟩,⟨(R u93 Z1082 93),(R (R Z5288 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1628,Z6154,Z1628,Z1628⟩,⟨Z2681,(R (R Z6886 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z385,Z4773,Z385,Z385⟩,⟨Z1203,Z5538,Z1203,Z1203⟩,⟨Z1966,(R (R Z6320 u16 16) u80 80),Z1966,Z1966⟩,⟨Z2860,(R (R Z7077 u16 16) u80 80),Z2860,Z2860⟩⟩,⟨⟨Z522,(R (R Z4929 u39 39) u103 103),Z522,Z522⟩,⟨Z1345,Z5718,Z1345,Z1345⟩,⟨(R u44 Z2243 44),(R Z6490 u128 128),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3080 124),Z7334,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨Z88,Z3540,Z7516,Z88⟩,⟨Z901,Z5141,Z901,Z901⟩,⟨(R u93 Z1490 93),Z6014,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2525 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z291,Z3816,Z291,Z291⟩,⟨Z1128,Z5430,Z1128,Z1128⟩,⟨(R (R Z1735 u33 33) u36 36),Z6194,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨Z2770,(R (R Z6935 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),Z4815,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1219 20),Z5573,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R (R Z2055 u36 36) u39 39),Z6354,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R Z2890 u128 128),Z7143,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z555,Z4978,Z555,Z555⟩,⟨Z1364,(R (R Z5745 u62 62) u126 126),Z1364,Z1364⟩,⟨(R u109 Z2319 109),(R Z6532 u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3234,(R (R Z7409 u16 16) u80 80),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,Z7579,(R u65 Z127 65)⟩,⟨Z980,Z5189,Z980,Z980⟩,⟨(R u29 Z1508 29),Z6052,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2558 113),Z6803,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3866,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1152,Z5457,Z1152,Z1152⟩,⟨(R u100 Z1800 100),Z6246,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2813 u39 39),Z6976,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z479,(R (R Z4841 u39 39) u103 103),Z479,Z479⟩,⟨Z1251,Z5624,Z1251,Z1251⟩,⟨Z2136,Z6410,Z2136,Z2136⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R (R Z7201 u16 16) u80 80) u128 128),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z5027 u62 62) u126 126),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1394,(R (R Z5817 u39 39) u103 103),Z1394,Z1394⟩,⟨(R u109 Z2356 109),Z6586,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3321,(R (R Z7430 u16 16) u80 80),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,(R (R Z7464 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5065 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u20 Z1424 20),(R (R Z5864 u62 62) u126 126),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2433 u103 103),Z6715,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R u65 Z227 65),Z3689,Z7676,(R u65 Z227 65)⟩,⟨(R u20 Z1004 20),(R (R Z5256 u62 62) u126 126),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u93 Z1581 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2616 113),Z6834,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z360,Z4754,Z360,Z360⟩,⟨Z1190,(R (R Z5508 u62 62) u126 126),Z1190,Z1190⟩,⟨(R u109 Z1917 109),(R (R Z6301 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2846,(R (R Z7053 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z505,(R (R Z4882 u39 39) u103 103),Z505,Z505⟩,⟨Z1327,(R (R Z5683 u39 39) u103 103),Z1327,Z1327⟩,⟨(R u44 Z2198 44),Z6458,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3029 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨Z61,Z3463,Z7491,Z61⟩,⟨(R Z748 u16 16),Z5111,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1469 29),Z5984,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2496 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z276,Z3764,Z276,Z276⟩,⟨Z1098,Z5294,Z1098,Z1098⟩,⟨(R Z1632 u16 16),(R Z6166 u128 128),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2719 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z392,(R (R Z4782 u62 62) u126 126),Z392,Z392⟩,⟨(R u20 Z1207 20),Z5552,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1972,(R (R Z6332 u16 16) u80 80),Z1972,Z1972⟩,⟨Z2869,Z7082,Z2869,Z2869⟩⟩,⟨⟨Z539,Z4952,Z539,Z539⟩,⟨Z1350,(R (R Z5726 u39 39) u103 103),Z1350,Z1350⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),Z6498,(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z7347,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,Z7520,(R u1 Z92 1)⟩,⟨Z927,Z5161,Z927,Z927⟩,⟨(R u93 Z1494 93),Z6022,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2530 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z295,Z3824,Z295,Z295⟩,⟨Z1135,(R (R Z5435 u39 39) u103 103),Z1135,Z1135⟩,⟨(R u100 Z1751 100),Z6210,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2779,(R (R Z6944 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z452 65),Z4822,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1230,Z5583,Z1230,Z1230⟩,⟨Z2072,Z6368,Z2072,Z2072⟩,⟨(R u49 Z2895 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z559,Z4984,Z559,Z559⟩,⟨Z1376,(R (R Z5790 u39 39) u103 103),Z1376,Z1376⟩,⟨(R u109 Z2323 109),Z6546,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3259 u128 128),(R (R Z7414 u16 16) u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3618,Z7585,Z139⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5214 u39 39) u103 103),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u93 Z1531 93),Z6062,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2577 49),Z6808,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z331,Z3881,Z331,Z331⟩,⟨Z1164,(R (R Z5473 u39 39) u103 103),Z1164,Z1164⟩,⟨(R u100 Z1848 100),Z6254,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2820,Z6984,Z2820,Z2820⟩⟩,⟨⟨Z485,Z4850,Z485,Z485⟩,⟨(R u29 Z1255 29),(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z6418,Z2156,Z2156⟩,⟨(R u124 Z2975 124),Z7212,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R (R Z5034 u39 39) u62 62) u103 103) u126 126),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1402,(R (R Z5823 u39 39) u103 103),Z1402,Z1402⟩,⟨(R u109 Z2362 109),Z6596,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3326,(R (R Z7436 u16 16) u80 80),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3413,(R (R Z7475 u16 16) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z694 u16 16),Z5072,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1440,Z5956,Z1440,Z1440⟩,⟨(R u44 Z2446 44),Z6720,(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨Z247,Z3726,Z7689,Z247⟩,⟨(R u20 Z1008 20),Z5264,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u93 Z1591 93),Z6122,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2649 u36 36) u60 60),Z6869,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨Z369,(R (R Z4760 u39 39) u103 103),Z369,Z369⟩,⟨Z1195,(R (R Z5524 u39 39) u103 103),Z1195,Z1195⟩,⟨Z1936,(R (R Z6306 u16 16) u80 80),Z1936,Z1936⟩,⟨Z2850,Z7064,Z2850,Z2850⟩⟩,⟨⟨Z509,(R (R Z4899 u62 62) u126 126),Z509,Z509⟩,⟨Z1333,(R (R Z5691 u62 62) u126 126),Z1333,Z1333⟩,⟨Z2232,Z6472,Z2232,Z2232⟩,⟨(R u124 Z3033 124),Z7307,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,Z7498,(R u65 Z65 65)⟩,⟨(R Z772 u80 80),(R (R Z5125 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1477 29),Z5992,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z283,Z3774,Z283,Z283⟩,⟨Z1114,(R (R Z5308 u62 62) u126 126),Z1114,Z1114⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6176 u16 16) u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2750,Z6921,Z2750,Z2750⟩⟩,⟨⟨(R Z401 u80 80),Z4801,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1211,Z5558,Z1211,Z1211⟩,⟨Z1976,(R (R Z6342 u16 16) u80 80),Z1976,Z1976⟩,⟨Z2876,Z7101,Z2876,Z2876⟩⟩,⟨⟨Z544,Z4959,Z544,Z544⟩,⟨Z1354,(R (R Z5731 u39 39) u103 103),Z1354,Z1354⟩,⟨(R u45 Z2303 45),Z6512,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R Z7400 u16 16) u80 80),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,(R Z7556 u128 128),(R u1 Z103 1)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5166 u39 39) u103 103),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u93 Z1498 93),Z6030,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2550 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z299,Z3843,Z299,Z299⟩,⟨Z1140,Z5443,Z1140,Z1140⟩,⟨Z1756,Z6222,Z1756,Z1756⟩,⟨(R Z2784 u126 126),Z6954,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z465,Z4827,Z465,Z465⟩,⟨Z1237,(R (R Z5590 u39 39) u103 103),Z1237,Z1237⟩,⟨(R Z2080 u103 103),Z6386,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u113 Z2927 113),(R Z7187 u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z563,Z4995,Z563,Z563⟩,⟨Z1383,Z5798,Z1383,Z1383⟩,⟨(R u109 Z2328 109),Z6556,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3272,(R (R Z7419 u16 16) u80 80),Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z172,Z3633,Z7618,Z172⟩,⟨(R u20 Z992 20),(R (R Z5227 u39 39) u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1553,Z6078,Z1553,Z1553⟩,⟨(R u49 Z2587 49),Z6815,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z343,Z3885,Z343,Z343⟩,⟨Z1171,(R (R Z5479 u62 62) u126 126),Z1171,Z1171⟩,⟨(R u100 Z1856 100),Z6276,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2834 u103 103),Z7004,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z491,(R (R Z4857 u62 62) u126 126),Z491,Z491⟩,⟨(R u93 Z1281 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2179,Z6434,Z2179,Z2179⟩,⟨(R u124 Z2988 124),Z7229,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z599,Z5038,Z599,Z599⟩,⟨Z1408,(R (R (R (R Z5830 u39 39) u62 62) u103 103) u126 126),Z1408,Z1408⟩,⟨(R u45 Z2383 45),Z6658,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3337,(R (R (R Z7443 u16 16) u80 80) u128 128),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,(R (R (R Z7452 u16 16) u80 80) u128 128),(R u1 Z5 1)⟩,⟨(R Z615 u108 108),Z5053,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1413,(R (R Z5841 u62 62) u126 126),Z1413,Z1413⟩,⟨(R u45 Z2398 45),Z6690,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u100 Z182 100),Z3642,Z7638,(R u100 Z182 100)⟩,⟨(R u20 Z997 20),(R (R Z5239 u39 39) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u29 Z1564 29),Z6092,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2603 113),Z6823,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4739,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1180,(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126),Z1180,Z1180⟩,⟨(R (R u100 Z1866 100) u108 108),Z6286,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R Z2839 u103 103),(R Z7026 u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z498,(R (R Z4874 u62 62) u126 126),Z498,Z498⟩,⟨(R Z1304 u81 81),(R (R Z5661 u62 62) u126 126),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2185 u108 108),Z6444,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3020 u60 60),Z7267,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,(R (R Z7484 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z719 u80 80),Z5098,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u124 Z1449 124),(R (R Z5970 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6735,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z263,Z3739,Z7718,Z263⟩,⟨(R u93 Z1070 93),(R (R Z5283 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1606,Z6136,Z1606,Z1606⟩,⟨(R u100 Z2666 100),(R Z6880 u128 128),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R Z379 u16 16),Z4769,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1200,Z5531,Z1200,Z1200⟩,⟨Z1956,(R (R Z6315 u16 16) u80 80),Z1956,Z1956⟩,⟨Z2856,(R (R Z7072 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z517,Z4909,Z517,Z517⟩,⟨Z1342,Z5704,Z1342,Z1342⟩,⟨(R Z2239 u108 108),Z6484,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3042,Z7321,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3531,(R Z7511 u128 128),(R u65 Z70 65)⟩,⟨(R u20 Z894 20),(R (R Z5136 u62 62) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1487 93),Z6006,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z6779 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z288,Z3810,Z288,Z288⟩,⟨Z1121,Z5424,Z1121,Z1121⟩,⟨Z1731,Z6188,Z1731,Z1731⟩,⟨(R Z2760 u62 62),Z6930,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z406,Z4809,Z406,Z406⟩,⟨Z1216,(R (R Z5565 u39 39) u103 103),Z1216,Z1216⟩,⟨Z2050,(R (R (R Z6348 u16 16) u80 80) u128 128),Z2050,Z2050⟩,⟨(R Z2887 u128 128),Z7112,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z550,(R (R Z4971 u39 39) u103 103),Z550,Z550⟩,⟨Z1359,(R (R Z5741 u62 62) u126 126),Z1359,Z1359⟩,⟨(R u109 Z2316 109),Z6526,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7406 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3595,Z7573,(R u65 Z118 65)⟩,⟨(R u20 Z941 20),(R (R Z5176 u62 62) u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1503 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2555 113),Z6796,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z314,Z3855,Z314,Z314⟩,⟨Z1146,Z5453,Z1146,Z1146⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),Z6238,(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,⟨Z2802,(R Z6970 u128 128),Z2802,Z2802⟩⟩,⟨⟨Z476,Z4837,Z476,Z476⟩,⟨(R Z1248 u84 84),(R (R Z5617 u39 39) u103 103),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u109 Z2121 109),Z6404,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2942,(R (R Z7194 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z5010 u62 62) u126 126),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1389,(R (R Z5812 u62 62) u126 126),Z1389,Z1389⟩,⟨(R u45 Z2334 45),Z6578,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,(R (R Z7425 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3375,(R (R (R Z7460 u16 16) u80 80) u128 128),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u45 (R u29 Z634 29) 45),Z5061,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u20 Z1418 20),Z5856,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2420 109),(R Z6706 u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3649,Z7661,(R u1 Z195 1)⟩,⟨(R u20 Z1001 20),Z5249,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u29 Z1568 29),Z6102,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2613 113),Z6829,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z356,(R (R Z4749 u62 62) u126 126),Z356,Z356⟩,⟨Z1184,(R (R Z5497 u62 62) u126 126),Z1184,Z1184⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R Z6295 u16 16) u80 80),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2843,Z7041,Z2843,Z2843⟩⟩,⟨⟨Z502,(R (R Z4878 u39 39) u103 103),Z502,Z502⟩,⟨Z1321,(R (R Z5678 u62 62) u126 126),Z1321,Z1321⟩,⟨Z2189,Z6452,Z2189,Z2189⟩,⟨Z3025,(R (R Z7298 u16 16) u80 80),Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,(R (R (R Z7488 u16 16) u80 80) u128 128),(R u1 Z43 1)⟩,⟨Z724,Z5106,Z724,Z724⟩,⟨(R u124 Z1458 124),Z5978,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2490 49),Z6742,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z269,Z3761,Z269,Z269⟩,⟨(R u93 Z1083 93),(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1629 u16 16),Z6156,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2682 49),Z6889,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z386,(R (R Z4776 u39 39) u103 103),Z386,Z386⟩,⟨Z1204,(R (R Z5540 u62 62) u126 126),Z1204,Z1204⟩,⟨Z1967,(R (R Z6326 u16 16) u80 80),Z1967,Z1967⟩,⟨Z2864,(R (R Z7078 u16 16) u80 80),Z2864,Z2864⟩⟩,⟨⟨Z524,Z4930,Z524,Z524⟩,⟨Z1347,Z5721,Z1347,Z1347⟩,⟨(R u44 Z2246 44),(R Z6492 u128 128),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z3082 124),Z7337,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3542,Z7517,(R u1 Z89 1)⟩,⟨Z903,(R (R Z5146 u62 62) u126 126),Z903,Z903⟩,⟨(R u93 Z1491 93),Z6016,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2526 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z292,Z3818,Z292,Z292⟩,⟨Z1132,Z5431,Z1132,Z1132⟩,⟨(R (R Z1736 u33 33) u36 36),Z6198,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨Z2772,(R (R Z6938 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z441 65),Z4817,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1220 20),(R (R Z5575 u62 62) u126 126),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u100 Z2067 100),Z6358,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2891 u128 128),Z7158,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z556,Z4980,Z556,Z556⟩,⟨Z1368,(R (R Z5748 u62 62) u126 126),Z1368,Z1368⟩,⟨(R u109 Z2320 109),Z6534,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3235,(R (R (R Z7410 u16 16) u80 80) u128 128),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,Z7580,(R u65 Z128 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5192 u62 62) u126 126),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u93 Z1527 93),Z6054,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2574,(R Z6805 u128 128),Z2574,Z2574⟩⟩,⟨⟨(R Z325 u39 39),Z3868,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1154,Z5458,Z1154,Z1154⟩,⟨(R (R Z1817 u97 97) u103 103),Z6248,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2815,Z6977,Z2815,Z2815⟩⟩,⟨⟨Z481,Z4842,Z481,Z481⟩,⟨(R Z1252 u84 84),(R (R Z5625 u39 39) u103 103),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u44 Z2150 44),Z6412,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z2969 u60 60) u62 62),Z7204,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z579,(R (R Z5029 u39 39) u103 103),Z579,Z579⟩,⟨Z1395,(R (R Z5819 u39 39) u103 103),Z1395,Z1395⟩,⟨(R u109 Z2357 109),Z6588,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3323,(R (R Z7432 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3393,(R (R Z7465 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5066,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1425,(R (R Z5868 u62 62) u126 126),Z1425,Z1425⟩,⟨Z2435,(R (R Z6716 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z232 65),Z3690,(R Z7677 u128 128),(R u65 Z232 65)⟩,⟨(R u20 Z1005 20),Z5257,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u93 Z1582 93),Z6114,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2617 113),Z6836,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z363,Z4755,Z363,Z363⟩,⟨Z1191,(R (R Z5519 u62 62) u126 126),Z1191,Z1191⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z6302 u16 16) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2847,Z7056,Z2847,Z2847⟩⟩,⟨⟨Z506,Z4885,Z506,Z506⟩,⟨Z1328,(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126),Z1328,Z1328⟩,⟨(R u44 Z2199 44),Z6460,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3030 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,Z7492,(R u65 Z62 65)⟩,⟨Z750,(R (R Z5113 u62 62) u126 126),Z750,Z750⟩,⟨(R u29 Z1470 29),Z5986,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2499 49),Z6752,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z277,Z3765,Z277,Z277⟩,⟨Z1107,(R (R Z5296 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1637,Z6170,Z1637,Z1637⟩,⟨(R u113 Z2720 113),Z6909,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z395,Z4783,Z395,Z395⟩,⟨(R u20 Z1208 20),Z5553,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1973,(R (R Z6334 u16 16) u80 80),Z1973,Z1973⟩,⟨Z2870,Z7084,Z2870,Z2870⟩⟩,⟨⟨Z541,Z4953,Z541,Z541⟩,⟨Z1351,(R (R Z5727 u39 39) u103 103),Z1351,Z1351⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),Z6500,(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7349,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3566,(R Z7521 u128 128),(R u1 Z99 1)⟩,⟨Z928,(R (R Z5163 u62 62) u126 126),Z928,Z928⟩,⟨(R u93 Z1495 93),Z6024,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2531 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z296,Z3826,Z296,Z296⟩,⟨Z1137,Z5439,Z1137,Z1137⟩,⟨(R u100 Z1752 100),Z6216,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2781 u126 126),(R (R (R Z6945 u16 16) u80 80) u128 128),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z455,(R (R Z4824 u62 62) u126 126),Z455,Z455⟩,⟨Z1231,(R (R Z5586 u62 62) u126 126),Z1231,Z1231⟩,⟨(R u100 Z2073 100),Z6378,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u49 Z2907 49),Z7176,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z560,(R (R Z4989 u62 62) u126 126),Z560,Z560⟩,⟨Z1380,(R (R Z5792 u39 39) u103 103),Z1380,Z1380⟩,⟨(R u109 Z2324 109),Z6548,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3260 u128 128),(R (R Z7415 u16 16) u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3619,(R Z7587 u128 128),Z141⟩,⟨(R Z988 u81 81),(R (R Z5220 u62 62) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1532 93),Z6066,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2578 49),Z6810,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z332,Z3882,Z332,Z332⟩,⟨Z1167,Z5474,Z1167,Z1167⟩,⟨(R u100 Z1850 100),Z6256,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2822,Z6987,Z2822,Z2822⟩⟩,⟨⟨Z486,(R (R Z4851 u39 39) u103 103),Z486,Z486⟩,⟨(R u29 Z1260 29),(R (R Z5631 u39 39) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2170,Z6426,Z2170,Z2170⟩,⟨(R u124 Z2976 124),Z7213,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z5035 u39 39) u103 103),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1403,(R (R Z5824 u39 39) u103 103),Z1403,Z1403⟩,⟨(R u109 Z2364 109),(R Z6598 u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3327,(R (R Z7438 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3417,(R (R Z7477 u16 16) u80 80),Z35⟩,⟨(R Z695 u16 16),Z5088,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1442,Z5958,Z1442,Z1442⟩,⟨(R u44 Z2452 44),Z6723,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨Z255,Z3729,Z7692,Z255⟩,⟨(R u20 Z1009 20),(R (R Z5266 u62 62) u126 126),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u93 Z1592 93),Z6126,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u124 Z2659 124),Z6870,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z372,Z4761,Z372,Z372⟩,⟨Z1196,Z5525,Z1196,Z1196⟩,⟨Z1937,(R (R Z6308 u16 16) u80 80),Z1937,Z1937⟩,⟨Z2851,Z7066,Z2851,Z2851⟩⟩,⟨⟨Z510,(R (R Z4903 u62 62) u126 126),Z510,Z510⟩,⟨Z1335,Z5692,Z1335,Z1335⟩,⟨Z2235,Z6476,Z2235,Z2235⟩,⟨(R u124 Z3034 124),Z7308,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R Z7500 u128 128),(R u65 Z66 65)⟩,⟨(R Z773 u80 80),Z5127,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1483 29),Z5994,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2508 113),Z6767,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z284,Z3793,Z284,Z284⟩,⟨Z1116,Z5309,Z1116,Z1116⟩,⟨(R (R Z1656 u80 80) u128 128),Z6178,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2753,Z6923,Z2753,Z2753⟩⟩,⟨⟨Z402,Z4802,Z402,Z402⟩,⟨(R u20 Z1212 20),(R (R Z5559 u39 39) u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2030,(R (R Z6344 u16 16) u80 80),Z2030,Z2030⟩,⟨Z2878,(R Z7106 u128 128),Z2878,Z2878⟩⟩,⟨⟨Z545,Z4960,Z545,Z545⟩,⟨Z1355,Z5734,Z1355,Z1355⟩,⟨(R u45 Z2312 45),Z6516,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R Z7401 u16 16) u80 80),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3577,Z7558,(R u1 Z104 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5168 u39 39) u103 103),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u93 Z1499 93),Z6032,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2551 113),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3847,Z300,Z300⟩,⟨Z1142,Z5445,Z1142,Z1142⟩,⟨(R Z1763 u97 97),Z6224,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2785 u126 126),Z6955,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z466,Z4829,Z466,Z466⟩,⟨Z1241,(R (R Z5596 u62 62) u126 126),Z1241,Z1241⟩,⟨(R Z2107 u33 33),Z6390,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2928 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z564,Z4996,Z564,Z564⟩,⟨Z1384,(R (R Z5800 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2329,Z6558,Z2329,Z2329⟩,⟨Z3273,(R (R Z7421 u16 16) u80 80),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3635,(R Z7622 u128 128),(R u100 Z174 100)⟩,⟨(R u20 Z993 20),Z5231,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u29 Z1554 29),Z6080,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2589 49),(R Z6817 u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z347,Z3886,Z347,Z347⟩,⟨Z1172,Z5480,Z1172,Z1172⟩,⟨(R u100 Z1857 100),Z6278,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2835,Z7007,Z2835,Z2835⟩⟩,⟨⟨Z492,Z4858,Z492,Z492⟩,⟨(R u93 Z1286 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,Z6436,Z2180,Z2180⟩,⟨(R Z2997 u126 126),Z7239,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z605,(R (R Z5040 u62 62) u126 126),Z605,Z605⟩,⟨Z1409,(R (R (R (R Z5833 u39 39) u62 62) u103 103) u126 126),Z1409,Z1409⟩,⟨(R u45 Z2385 45),Z6660,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3339,(R (R Z7444 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3359,(R (R Z7455 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R (R Z616 u80 80) u108 108),(R (R Z5056 u62 62) u126 126),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1414,(R (R Z5848 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u109 Z2409 109),Z6692,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u100 Z185 100),Z3644,Z7646,(R u100 Z185 100)⟩,⟨(R u20 Z998 20),Z5243,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u29 Z1565 29),Z6094,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2604 113),Z6824,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4743 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1181,(R (R Z5487 u39 39) u103 103),Z1181,Z1181⟩,⟨(R u100 Z1867 100),(R Z6290 u128 128),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2840,Z7027,Z2840,Z2840⟩⟩,⟨⟨Z499,Z4875,Z499,Z499⟩,⟨Z1307,Z5662,Z1307,Z1307⟩,⟨(R Z2186 u108 108),(R Z6446 u128 128),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3022 u60 60),(R (R Z7293 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,(R (R (R Z7485 u16 16) u80 80) u128 128),(R u1 Z40 1)⟩,⟨(R Z720 u80 80),(R (R Z5100 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1451,(R (R Z5972 u16 16) u80 80),Z1451,Z1451⟩,⟨(R (R Z2485 u80 80) u128 128),Z6736,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z264,Z3756,(R Z7722 u128 128),Z264⟩,⟨(R u93 Z1076 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1624,Z6138,Z1624,Z1624⟩,⟨(R u124 (R u100 Z2668 100) 124),Z6884,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩⟩,⟨⟨Z380,Z4770,Z380,Z380⟩,⟨Z1201,(R (R Z5534 u39 39) u103 103),Z1201,Z1201⟩,⟨Z1962,(R (R Z6316 u16 16) u80 80),Z1962,Z1962⟩,⟨Z2858,(R (R Z7074 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z518,(R (R Z4913 u39 39) u103 103),Z518,Z518⟩,⟨Z1343,(R (R Z5707 u62 62) u126 126),Z1343,Z1343⟩,⟨(R Z2240 u108 108),Z6486,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3044,Z7326,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,Z7512,(R u65 Z71 65)⟩,⟨(R u20 Z898 20),Z5139,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u93 Z1488 93),Z6008,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2523 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z289,Z3811,Z289,Z289⟩,⟨Z1122,Z5427,Z1122,Z1122⟩,⟨(R (R Z1733 u33 33) u36 36),Z6190,(R (R Z1733 u33 33) u36 36),(R (R Z1733 u33 33) u36 36)⟩,⟨Z2763,(R (R Z6932 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4811 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1217,Z5566,Z1217,Z1217⟩,⟨(R (R Z2052 u36 36) u39 39),Z6349,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R Z2888 u128 128),(R Z7117 u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z551,Z4972,Z551,Z551⟩,⟨Z1360,Z5742,Z1360,Z1360⟩,⟨(R u109 Z2317 109),Z6528,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3211,(R (R Z7407 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3596,(R Z7577 u128 128),(R u65 Z125 65)⟩,⟨(R Z962 u17 17),(R (R Z5181 u62 62) u126 126),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u29 Z1505 29),Z6046,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2556 113),Z6800,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z317,Z3856,Z317,Z317⟩,⟨Z1147,Z5455,Z1147,Z1147⟩,⟨(R (R Z1789 u33 33) u36 36),Z6242,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2805,Z6973,Z2805,Z2805⟩⟩,⟨⟨Z477,Z4838,Z477,Z477⟩,⟨(R Z1249 u84 84),Z5621,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u109 Z2122 109),Z6406,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,(R (R Z7199 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z573,Z5011,Z573,Z573⟩,⟨Z1391,Z5813,Z1391,Z1391⟩,⟨(R u45 Z2336 45),Z6580,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3319,(R (R Z7426 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,(R (R Z7462 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z5062,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1419,(R (R Z5858 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u109 Z2421 109),(R Z6708 u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3651,(R Z7666 u128 128),(R u1 Z207 1)⟩,⟨(R u20 Z1002 20),(R (R Z5250 u39 39) u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u29 Z1569 29),Z6106,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2614 113),Z6831,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z357,Z4750,Z357,Z357⟩,⟨Z1186,(R (R Z5504 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u109 Z1905 109),(R (R Z6298 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2844,Z7042,Z2844,Z2844⟩⟩,⟨⟨Z503,(R (R Z4879 u39 39) u103 103),Z503,Z503⟩,⟨Z1322,(R (R Z5680 u39 39) u103 103),Z1322,Z1322⟩,⟨(R u44 Z2193 44),Z6454,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u124 Z3026 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3460,Z7489,(R u1 Z44 1)⟩,⟨(R Z746 u16 16),(R (R Z5107 u39 39) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1460 u84 84),Z5980,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u49 Z2491 49),Z6744,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z270,Z3762,Z270,Z270⟩,⟨(R Z1091 u81 81),(R (R Z5291 u39 39) u103 103),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1630 u16 16),Z6158,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2708 113),Z6893,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z389,Z4777,Z389,Z389⟩,⟨Z1205,Z5541,Z1205,Z1205⟩,⟨Z1969,(R (R Z6328 u16 16) u80 80),Z1969,Z1969⟩,⟨Z2866,(R (R Z7080 u16 16) u80 80),Z2866,Z2866⟩⟩,⟨⟨Z531,Z4931,Z531,Z531⟩,⟨Z1348,(R (R Z5723 u62 62) u126 126),Z1348,Z1348⟩,⟨(R u44 Z2249 44),Z6494,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 Z3087 124),Z7341,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3559,Z7518,(R u1 Z90 1)⟩,⟨(R Z908 u17 17),(R (R Z5157 u39 39) u103 103),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1492 93),Z6018,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2527 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z293,Z3821,Z293,Z293⟩,⟨Z1133,Z5432,Z1133,Z1133⟩,⟨(R u100 Z1749 100),Z6200,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2773,(R (R Z6941 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4818 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1221,Z5576,Z1221,Z1221⟩,⟨(R u100 Z2068 100),Z6362,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2892 u128 128),Z7159,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z557,Z4982,Z557,Z557⟩,⟨Z1369,(R (R Z5752 u62 62) u126 126),Z1369,Z1369⟩,⟨(R u109 Z2321 109),Z6536,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3237,(R (R Z7411 u16 16) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,Z7582,(R u65 Z129 65)⟩,⟨(R (R Z984 u81 81) u84 84),Z5211,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u93 Z1528 93),Z6056,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2575,Z6806,Z2575,Z2575⟩⟩,⟨⟨Z328,Z3875,Z328,Z328⟩,⟨Z1155,(R (R Z5462 u62 62) u126 126),Z1155,Z1155⟩,⟨(R u100 Z1845 100),Z6250,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2817,(R Z6981 u128 128),Z2817,Z2817⟩⟩,⟨⟨Z482,(R (R Z4847 u62 62) u126 126),Z482,Z482⟩,⟨(R Z1253 u84 84),(R (R Z5626 u39 39) u103 103),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u44 Z2151 44),Z6414,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2970 u60 60),Z7206,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z5030 u39 39) u103 103),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1396,(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126),Z1396,Z1396⟩,⟨(R u109 Z2359 109),Z6592,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3324,(R (R (R Z7433 u16 16) u80 80) u128 128),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,(R (R Z7466 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z671,Z5069,Z671,Z671⟩,⟨(R u20 Z1427 20),(R (R Z5871 u62 62) u126 126),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u44 Z2440 44),Z6717,(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨(R u65 Z233 65),Z3691,(R Z7684 u128 128),(R u65 Z233 65)⟩,⟨(R u20 Z1006 20),Z5259,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u93 Z1583 93),Z6118,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2626,(R Z6838 u128 128),Z2626,Z2626⟩⟩,⟨⟨Z365,Z4756,Z365,Z365⟩,⟨Z1192,Z5521,Z1192,Z1192⟩,⟨Z1924,(R (R Z6303 u16 16) u80 80),Z1924,Z1924⟩,⟨Z2848,Z7057,Z2848,Z2848⟩⟩,⟨⟨Z507,(R (R Z4887 u62 62) u126 126),Z507,Z507⟩,⟨Z1329,(R (R Z5686 u39 39) u103 103),Z1329,Z1329⟩,⟨Z2209,Z6462,Z2209,Z2209⟩,⟨(R u124 Z3031 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,Z7495,(R u65 Z63 65)⟩,⟨Z767,Z5114,Z767,Z767⟩,⟨(R u29 Z1473 29),Z5988,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6756,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z281,Z3767,Z281,Z281⟩,⟨Z1108,Z5297,Z1108,Z1108⟩,⟨(R Z1653 u80 80),Z6172,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2731,Z6912,Z2731,Z2731⟩⟩,⟨⟨Z398,Z4799,Z398,Z398⟩,⟨Z1209,Z5555,Z1209,Z1209⟩,⟨Z1974,(R (R Z6336 u16 16) u80 80),Z1974,Z1974⟩,⟨Z2872,Z7095,Z2872,Z2872⟩⟩,⟨⟨Z542,Z4954,Z542,Z542⟩,⟨Z1352,(R (R Z5728 u39 39) u103 103),Z1352,Z1352⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u60 60),Z6502,(R (R u44 (R Z2267 u36 36) 44) u60 60),(R (R u44 (R Z2267 u36 36) 44) u60 60)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R Z7398 u16 16) u80 80),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,Z7533,(R u1 Z100 1)⟩,⟨Z929,Z5164,Z929,Z929⟩,⟨(R u93 Z1496 93),(R Z6026 u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2532 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z297,Z3829,Z297,Z297⟩,⟨Z1138,(R (R Z5441 u62 62) u126 126),Z1138,Z1138⟩,⟨(R u100 Z1753 100),Z6218,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2782 u126 126),Z6949,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z459,Z4825,Z459,Z459⟩,⟨Z1235,Z5587,Z1235,Z1235⟩,⟨(R u100 Z2074 100),Z6382,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u49 Z2908 49),Z7177,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z561,Z4991,Z561,Z561⟩,⟨Z1381,(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126),Z1381,Z1381⟩,⟨(R u109 Z2325 109),Z6552,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3261 u128 128),(R (R Z7417 u16 16) u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3620,Z7599,(R u20 Z158 20)⟩,⟨(R u20 Z990 20),Z5221,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1534 93),Z6068,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2579 49),Z6812,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z334,Z3883,Z334,Z334⟩,⟨Z1169,Z5475,Z1169,Z1169⟩,⟨(R u100 Z1851 100),Z6258,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2828,(R Z6991 u128 128),Z2828,Z2828⟩⟩,⟨⟨Z488,Z4852,Z488,Z488⟩,⟨(R u29 Z1261 29),(R (R Z5636 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2171,Z6428,Z2171,Z2171⟩,⟨(R u124 Z2986 124),Z7218,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z593,Z5036,Z593,Z593⟩,⟨Z1406,(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126),Z1406,Z1406⟩,⟨(R Z2381 u126 126),Z6606,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3332,(R (R Z7440 u16 16) u80 80),Z3332,Z3332⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3422,(R (R (R Z7478 u16 16) u80 80) u128 128),(R u1 Z36 1)⟩,⟨Z696,Z5090,Z696,Z696⟩,⟨(R u124 Z1443 124),Z5962,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2459 u16 16),Z6726,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z256,Z3730,Z7699,Z256⟩,⟨(R u20 Z1010 20),(R (R Z5277 u39 39) u103 103),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u93 Z1593 93),Z6130,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u100 Z2660 100),(R Z6873 u128 128),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R Z374 u16 16),Z4764,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1197,Z5526,Z1197,Z1197⟩,⟨Z1940,(R (R Z6310 u16 16) u80 80),Z1940,Z1940⟩,⟨Z2852,(R (R Z7068 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z511,Z4904,Z511,Z511⟩,⟨Z1336,(R (R Z5696 u62 62) u126 126),Z1336,Z1336⟩,⟨(R Z2236 u108 108),Z6478,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3035 124),Z7309,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3509,Z7501,(R u65 Z67 65)⟩,⟨(R Z774 u80 80),Z5129,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1484 93),Z5996,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2511 113),Z6768,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z285,Z3794,Z285,Z285⟩,⟨Z1117,(R (R Z5312 u62 62) u126 126),Z1117,Z1117⟩,⟨(R (R Z1657 u80 80) u128 128),Z6182,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2755 u62 62),Z6926,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z403 u80 80),Z4804,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u20 Z1213 20),(R (R Z5560 u39 39) u103 103),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2044,(R (R (R Z6345 u16 16) u80 80) u128 128),Z2044,Z2044⟩,⟨Z2879,Z7108,Z2879,Z2879⟩⟩,⟨⟨Z546,(R (R Z4964 u62 62) u126 126),Z546,Z546⟩,⟨Z1356,(R (R Z5736 u62 62) u126 126),Z1356,Z1356⟩,⟨(R u109 Z2313 109),Z6518,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7402 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,Z7567,(R u65 Z115 65)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R (R (R Z5170 u39 39) u62 62) u103 103) u126 126),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1500,Z6034,Z1500,Z1500⟩,⟨(R u113 Z2552 113),Z6793,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z302,Z3848,Z302,Z302⟩,⟨Z1143,(R (R Z5446 u39 39) u103 103),Z1143,Z1143⟩,⟨Z1765,Z6226,Z1765,Z1765⟩,⟨(R Z2786 u126 126),Z6956,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z471,(R (R Z4830 u39 39) u103 103),Z471,Z471⟩,⟨Z1242,(R (R Z5600 u39 39) u103 103),Z1242,Z1242⟩,⟨(R u109 Z2110 109),Z6394,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2933 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z565,(R (R Z5000 u62 62) u126 126),Z565,Z565⟩,⟨Z1385,Z5803,Z1385,Z1385⟩,⟨(R u45 Z2330 45),Z6560,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3274,(R (R (R Z7422 u16 16) u80 80) u128 128),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3637,Z7633,(R u100 Z176 100)⟩,⟨(R u20 Z994 20),(R (R Z5233 u62 62) u126 126),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u29 Z1555 29),Z6082,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2590 49),Z6818,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4733,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1173,(R (R Z5481 u39 39) u103 103),Z1173,Z1173⟩,⟨(R u100 Z1860 100),Z6280,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2836 u103 103),Z7011,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z495,(R (R Z4868 u39 39) u103 103),Z495,Z495⟩,⟨(R u93 Z1287 93),Z5654,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,Z6438,Z2182,Z2182⟩,⟨Z2999,Z7249,Z2999,Z2999⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5045 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1410,(R (R Z5834 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u45 Z2386 45),Z6664,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3351,(R (R Z7445 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37573 ok37573)
