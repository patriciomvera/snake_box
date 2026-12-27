import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s24638 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 1026919682631049348) (lf 112162400469046) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1646665) (lf 140746884644876) (lf 1646665) (lf 1646665)) (lf 15906726091)) (node (node (lf 24740957888523) (lf 85772107743256) (lf 24740957888523) (lf 24740957888523)) (node (lf 12953444525) (lf 1753174) (lf 12953444525) (lf 12953444525)) (node (lf 53331750363153) (lf 108863999754296) (lf 53331750363153) (lf 53331750363153)) (lf 16577880275)) (node (node (lf 14161191059) (lf 112160655638556) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 16845553686) (lf 101717107859607) (lf 101717107859607)) (lf 1549285556453179416) (lf 2105473)) (node (node (lf 7896026205551489900678) (lf 9371864818334892130348) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953559197) (lf 1153059506604736582) (lf 12953559197) (lf 12953559197)) (lf 133056612319460) (lf 3359023))) (node (node (node (lf 2483134469) (lf 83572547584016) (lf 2483134469) (lf 2483134469)) (node (lf 1908903) (lf 9372026953419035902006) (lf 1908903) (lf 1908903)) (node (lf 57729259970569) (lf 114358739402766) (lf 57729259970569) (lf 57729259970569)) (lf 1080994218402152652)) (node (node (lf 112710479126669) (lf 7084369463003828371480) (lf 112710479126669) (lf 112710479126669)) (node (lf 1974417) (lf 138004682096667) (lf 1974417) (lf 1974417)) (node (lf 5839167571) (lf 127557308317776) (lf 5839167571) (lf 5839167571)) (lf 17114783987)) (node (node (lf 117110136283283) (lf 7084324430306089467934) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953542169) (lf 16845930564) (lf 35737953542169) (lf 35737953542169)) (lf 2056403) (lf 3187075)) (node (node (lf 101165338640532) (lf 100067235512366) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953575607) (lf 1044912086343319560) (lf 12953575607) (lf 12953575607)) (lf 15906676933) (lf 3350935))) (node (node (node (lf 1543626759) (lf 94567664025616) (lf 1543626759) (lf 1543626759)) (node (lf 1053937981860438154) (lf 116561118134336) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15772262603) (lf 114359142055956) (lf 15772262603) (lf 15772262603)) (lf 140203773452463)) (node (node (lf 9961448981879698046982) (lf 131951596797976) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64325255864357) (lf 138004547862536) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 8707746009480191049784) (lf 134704470204565) (lf 134704470204565)) (lf 17249001705)) (node (node (lf 7822230220957885309060) (lf 105563719991326) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515701) (lf 1130512369127571492) (lf 1515701) (lf 1515701)) (lf 1826911) (lf 3244303)) (node (node (lf 85837127663780156267462668) (lf 116559910174766) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441222253865320504) (lf 13959299080) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 6912794663) (lf 3490125))) (node (node (node (lf 9739988966106397196292) (lf 112159850332176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15906218125) (lf 139651399532616) (lf 15906218125) (lf 15906218125)) (node (lf 114912724033677) (lf 7305658333195195957270) (lf 114912724033677) (lf 114912724033677)) (lf 132507192107241)) (node (node (lf 44531361898509) (lf 8855211860285916020764) (lf 44531361898509) (lf 44531361898509)) (node (lf 6936804533563976614036) (lf 1130512367651176462) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 135804116066455) (lf 2089211)) (node (node (lf 100615985504407) (lf 131951999451166) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564827) (lf 1130533261190987832) (lf 1564827) (lf 1564827)) (lf 141302345474257) (lf 3473695)) (node (node (lf 999886538786652302) (lf 112162266251316) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1026937276964864197) (lf 1062958370958917640) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1621357445551800392) (lf 3211625)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 1324114368627269638) (lf 116560447045686) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 40136939708425) (lf 5534689832924518449166) (lf 40136939708425) (lf 40136939708425)) (lf 15772246187)) (node (node (lf 24740957888517) (lf 86871619387416) (lf 24740957888517) (lf 24740957888517)) (node (lf 1433745) (lf 1966192) (lf 1433745) (lf 1433745)) (node (lf 114912724066449) (lf 108864805060676) (lf 114912724066449) (lf 114912724066449)) (lf 64328208916533)) (node (node (lf 1220629) (lf 117658213859356) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 1130511268676403222) (lf 105015642742935) (lf 105015642742935)) (lf 614427) (lf 70926084087873)) (node (node (lf 31337759301653) (lf 139649520484396) (lf 31337759301653) (lf 31337759301653)) (node (lf 864795044384964764) (lf 1130534362313244752) (lf 864795044384964764) (lf 864795044384964764)) (lf 7047258181) (lf 3424565))) (node (node (node (lf 4630814725) (lf 5829873768000938803216) (lf 4630814725) (lf 4630814725)) (node (lf 1908921) (lf 109964048269376) (lf 1908921) (lf 1908921)) (node (lf 7047028745) (lf 135249460641806) (lf 7047028745) (lf 7047028745)) (lf 1067481769849749676)) (node (node (lf 6346382602072256233604) (lf 105563317338136) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7717953587) (lf 137998641561608) (lf 7717953587) (lf 7717953587)) (node (lf 14295916691) (lf 140751448047696) (lf 14295916691) (lf 14295916691)) (lf 17114783959)) (node (node (lf 99516071190661) (lf 95668115193886) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639157) (lf 16846225512) (lf 12416639157) (lf 12416639157)) (lf 6510321749) (lf 3285391)) (node (node (lf 237595) (lf 105564793733166) (lf 237595) (lf 237595)) (node (lf 12819292335) (lf 9932275720) (lf 12819292335) (lf 12819292335)) (lf 15369543845) (lf 3506497))) (node (node (node (lf 4764917767) (lf 98965710602256) (lf 4764917767) (lf 4764917767)) (node (lf 59927477723173) (lf 131954281152576) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679437) (lf 140747421515796) (lf 1679437) (lf 1679437)) (lf 1144046262788374702)) (node (node (lf 96216999387271) (lf 117657945423896) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593337380) (lf 698136016963354636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098995421161226388) (lf 8781587028970692018232) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17248985273)) (node (node (lf 30238650343447) (lf 8855355976573503766558) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515673) (lf 1130504672680280102) (lf 1515673) (lf 1515673)) (lf 8523604055) (lf 3490065)) (node (node (lf 990895282651873428) (lf 139649654702126) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151800) (lf 16509747208) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16577847527) (lf 3318163))) (node (node (node (lf 9740205143287027277830) (lf 116557896908816) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 61026049810447) (lf 139651667968076) (lf 61026049810447) (lf 61026049810447)) (node (lf 8117504253868195217548) (lf 91270471270436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175194321)) (node (node (lf 1225023080250851340) (lf 95667980976156) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9002857884217955877012) (lf 1130538755930636302) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1108003719927611542) (lf 70927023792239)) (node (node (lf 118209782161559) (lf 98967589650476) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056363) (lf 1130512371275055172) (lf 2056363) (lf 2056363)) (lf 1153045214564942032) (lf 3195173)) (node (node (lf 29140078338053) (lf 116560312827956) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026937276964839556) (lf 1062977062656868360) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1908967) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 15503646887) (lf 139650191573046) (lf 15503646887) (lf 15503646887)) (node (lf 7047028807) (lf 7305586271203111387150) (lf 7047028807) (lf 7047028807)) (lf 62129722662957)) (node (node (lf 112709673787531) (lf 94568200896536) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174669969) (lf 131955623329876) (lf 16174669969) (lf 16174669969)) (node (lf 132506252353737) (lf 135253084520516) (lf 132506252353737) (lf 132506252353737)) (lf 16443547829)) (node (node (lf 46732801155093) (lf 7896161312436369653788) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 1130534358420930582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810635) (lf 141304358904033)) (node (node (lf 3825410071) (lf 123156845821996) (lf 3825410071) (lf 3825410071)) (node (lf 4362592287) (lf 1130538761970434152) (lf 4362592287) (lf 4362592287)) (lf 7852564549) (lf 3178809))) (node (node (node (lf 11074183301) (lf 7822122127965194256400) (lf 11074183301) (lf 11074183301)) (node (lf 7181017131) (lf 112163071557696) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035269) (lf 7674737325460087685134) (lf 128107132035269) (lf 128107132035269)) (lf 69826572574767)) (node (node (lf 7527046286980775231620) (lf 109961363914776) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 137999849668616) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 130857722298476) (lf 1744981) (lf 1744981)) (lf 16577650871)) (node (node (lf 117108525670533) (lf 98966650126366) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 16509747227) (lf 12953526455) (lf 12953526455)) (lf 6241820701) (lf 3482023)) (node (node (lf 1302683) (lf 112161863598126) (lf 1302683) (lf 1302683)) (node (lf 17114325167) (lf 747680004065902600) (lf 17114325167) (lf 17114325167)) (lf 7986815079) (lf 3293509))) (node (node (node (lf 13355835527) (lf 7527136352371890192400) (lf 13355835527) (lf 13355835527)) (node (lf 11068532857727317475340) (lf 8855355999663247949896) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551661581) (lf 108861718052886) (lf 59928551661581) (lf 59928551661581)) (lf 70926084202601)) (node (node (lf 6420178585566483398790) (lf 7526983236581629083676) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 99517816152213) (lf 1130512367516958732) (lf 99517816152213) (lf 99517816152213)) (node (lf 7986667603) (lf 8560226106682844512324) (lf 7986667603) (lf 7986667603)) (lf 1153056760913526968)) (node (node (lf 47832447049751) (lf 131951999451166) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 1130531060959739942) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 17114603743) (lf 3375389)) (node (node (lf 10551816850382935736334) (lf 8855301945472603127860) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11953940565910847266820) (lf 1062940778772611080) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16577781927) (lf 3490145))) (node (node (node (lf 9597722763) (lf 139647641436176) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852390) (lf 117661435084876) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898083468) (lf 107763280150566) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175145169)) (node (node (lf 114908697059469) (lf 100066027552796) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424767508519) (lf 1130504671472320532) (lf 65424767508519) (lf 65424767508519)) (lf 5839167513) (lf 115457101795695841518534718)) (node (node (lf 100615985488007) (lf 7896026213243641315372) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575925) (lf 1130538759554515012) (lf 4362575925) (lf 4362575925)) (lf 942181) (lf 3260711)) (node (node (lf 1315106070263537668) (lf 7379562420672666271798) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12027736550504451858438) (lf 5534689831825006821388) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1908965) (lf 3482023)))) (node (node (node (node (lf 872488965) (lf 6715299469142098378768) (lf 872488965) (lf 872488965)) (node (lf 1368229) (lf 8855401025763917086774) (lf 1368229) (lf 1368229)) (node (lf 57729796874309) (lf 90169483231246) (lf 57729796874309) (lf 57729796874309)) (lf 130307900154029)) (node (node (lf 86321394720901) (lf 7084360455804573614104) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174817453) (lf 131956428636256) (lf 16174817453) (lf 16174817453)) (node (lf 1008921229187940496) (lf 129755660517446) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 69826975260727)) (node (node (lf 99516071190675) (lf 117658213859356) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 16845668388) (lf 1515577) (lf 1515577)) (lf 1827019) (lf 17248821441)) (node (node (lf 3825410057) (lf 7084369475098456277038) (lf 3825410057) (lf 3825410057)) (node (lf 8523341879) (lf 1130538762775740532) (lf 8523341879) (lf 8523341879)) (lf 16443580645) (lf 3391803))) (node (node (node (lf 1006706695) (lf 8855148803294062952464) (lf 1006706695) (lf 1006706695)) (node (lf 15772000427) (lf 131954281152576) (lf 15772000427) (lf 15772000427)) (node (lf 127557309112518) (lf 6124994653782087483412) (lf 127557309112518) (lf 127557309112518)) (lf 140203907735787)) (node (node (lf 17043571204103) (lf 8855355973274968883224) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339638579237) (lf 114359611817992) (lf 31339638579237) (lf 31339638579237)) (node (lf 117112149942421) (lf 140753461313646) (lf 117112149942421) (lf 117112149942421)) (lf 9372058511608756486326)) (node (node (lf 7822122132367603810436) (lf 100066161770526) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526453) (lf 17181139072) (lf 12953526453) (lf 12953526453)) (lf 15101304989) (lf 3211529)) (node (node (lf 10478020865789331144716) (lf 117659421818926) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1441187619047702584) (lf 1062931982679457800) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449927751) (lf 3293511))) (node (node (node (lf 13745036271623) (lf 7527172381168909221904) (lf 13745036271623) (lf 13745036271623)) (node (lf 12684992677) (lf 1638472) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082829) (lf 130851950936086) (lf 114912724082829) (lf 114912724082829)) (lf 13577380161132323242088)) (node (node (lf 783713206245908614) (lf 6641602571436743295004) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702591025301) (lf 1130538755796418572) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 9445831958406169002064) (lf 65426780905495) (lf 65426780905495)) (lf 140753864818872)) (node (node (lf 87421443301523) (lf 8855401012569777553438) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548443) (lf 1130538757541249062) (lf 1548443) (lf 1548443)) (lf 17114587295) (lf 3490077)) (node (node (lf 86441664369572064459407374) (lf 7896107282434980642868) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377215173) (lf 936856480001851400) (lf 125908377215173) (lf 125908377215173)) (lf 13282160193960349040712) (lf 3195235))) (node (node (node (lf 13624270987) (lf 139647641436176) (lf 13624270987) (lf 13624270987)) (node (lf 16040452239) (lf 131955623329876) (lf 16040452239) (lf 16040452239)) (node (lf 62128917192781) (lf 129753513033766) (lf 62128917192781) (lf 62128917192781)) (lf 111830139851395719213236274)) (node (node (lf 1543675923) (lf 105563585773596) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 1130533258775068692) (lf 65424633159703) (lf 65424633159703)) (lf 6510256201) (lf 9445881521099734106302)) (node (node (lf 6715326495144419672198) (lf 105564659515436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074909) (lf 1130533262130511942) (lf 4094074909) (lf 4094074909)) (lf 1990885) (lf 3391789)) (node (node (lf 12148056197) (lf 105565330604086) (lf 12148056197) (lf 12148056197)) (node (lf 117661167575174) (lf 107761535320076) (lf 117661167575174) (lf 117661167575174)) (lf 1925227) (lf 3277175))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 7822338321638029361206) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 8707691942095406694412) (lf 44535120453701) (lf 44535120453701)) (lf 15906726059)) (node (node (lf 24740957921293) (lf 85772107743256) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745468561) (lf 139652339056726) (lf 11745468561) (lf 11745468561)) (node (lf 62128917192721) (lf 114361557975096) (lf 62128917192721) (lf 62128917192721)) (lf 16577880243)) (node (node (lf 12013723795) (lf 8855355975473992138780) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 1130493676490096662) (lf 135802102669463) (lf 135802102669463)) (lf 1549291054145536024) (lf 70927023743073)) (node (node (lf 7896026205551422750854) (lf 116559775957036) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058221) (lf 1044949473161969744) (lf 12685058221) (lf 12685058221)) (lf 1876069) (lf 3408175))) (node (node (node (lf 4630618117) (lf 7822104113566684741648) (lf 4630618117) (lf 4630618117)) (node (lf 15637880999) (lf 139650191573046) (lf 15637880999) (lf 15637880999)) (node (lf 7047094345) (lf 127552879132686) (lf 7047094345) (lf 7047094345)) (lf 1080994218402152620)) (node (node (lf 95118293049477) (lf 7379517368183718068248) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174817425) (lf 138005219033115) (lf 16174817425) (lf 16174817425)) (node (lf 5839151123) (lf 129756331606096) (lf 5839151123) (lf 5839151123)) (lf 16577880279)) (node (node (lf 86321931657349) (lf 7527046288075924013086) (lf 86321931657349) (lf 86321931657349)) (node (lf 1405154423445291032) (lf 16845946950) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 2056395) (lf 3219847)) (node (node (lf 101165338640532) (lf 9371765740242601426990) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953575599) (lf 9529573384) (lf 12953575599) (lf 12953575599)) (lf 15906676901) (lf 3375425))) (node (node (node (lf 2617368583) (lf 9371720687753653223440) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 8855401031261475225664) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 127553281785876) (lf 13758980235) (lf 13758980235)) (lf 1144046262788374758)) (node (node (lf 87420906365067) (lf 1245208) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325524299813) (lf 138004682096648) (lf 64325524299813) (lf 64325524299813)) (node (lf 1098999269653364932) (lf 7674737348549831868472) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17249001657)) (node (node (lf 1237015) (lf 7527172388865490616350) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 1130534359360454692) (lf 12416622745) (lf 12416622745)) (lf 6510338135) (lf 3326223)) (node (node (lf 103914386137229) (lf 117659421818926) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441222253865304120) (lf 15570108424) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 16040927463) (lf 3539277))) (node (node (node (lf 79791760533807327459983364) (lf 8855355968876922372112) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709974640019669132) (lf 116561923440716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 8707691947592964833302) (lf 130306960629957) (lf 130306960629957)) (lf 132507192107217)) (node (node (lf 44531361898505) (lf 94568469331996) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424759972) (lf 1130531059349127182) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1108007568553951430) (lf 2056435)) (node (node (lf 118208171548823) (lf 9372026940224896368670) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056383) (lf 1130534360702631992) (lf 2056383) (lf 2056383)) (lf 1153045214564942032) (lf 3490079)) (node (node (lf 999903581552459926) (lf 117659824472116) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 954875284611965060) (lf 1044949469739221000) (lf 954875284611965060) (lf 954875284611965060)) (lf 1621357445551784008) (lf 3260777)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 1324114369164140550) (lf 117659958689846) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 5436416071) (lf 82472901722126) (lf 5436416071) (lf 5436416071)) (lf 9224444023324234301610)) (node (node (lf 42334217805837) (lf 8855148807692109463576) (lf 42334217805837) (lf 42334217805837)) (node (lf 1974447) (lf 139654083887216) (lf 1974447) (lf 1974447)) (node (lf 132506252353741) (lf 114362363281476) (lf 132506252353741) (lf 132506252353741)) (lf 16443662549)) (node (node (lf 46731190509587) (lf 131951865233436) (lf 46731190509587) (lf 46731190509587)) (node (lf 135801968320663) (lf 1130512368188047382) (lf 135801968320663) (lf 135801968320663)) (lf 104576584825608356753915930) (lf 17249067249)) (node (node (lf 1677910037) (lf 7896161321232462676012) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 1130533264412213352) (lf 1564735) (lf 1564735)) (lf 7047258149) (lf 3359031))) (node (node (node (lf 10000375941) (lf 6641530507245635469328) (lf 10000375941) (lf 10000375941)) (node (lf 127555698213028) (lf 112163071557696) (lf 127555698213028) (lf 127555698213028)) (node (lf 114912455614661) (lf 140747018862606) (lf 114912455614661) (lf 114912455614661)) (lf 1080994217999302828)) (node (node (lf 7526974222789667537028) (lf 8855301930079440338968) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282405043) (lf 137998775795720) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 129757942218856) (lf 16309215443) (lf 16309215443)) (lf 17114783927)) (node (node (lf 117108257235077) (lf 8855220868584682405918) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107974297) (lf 15838961772) (lf 101717107974297) (lf 101717107974297)) (lf 6510321741) (lf 3293443)) (node (node (lf 253979) (lf 9371810776238875213870) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 747678904554258440) (lf 12819292319) (lf 12819292319)) (lf 9003074085041038983332) (lf 3522881))) (node (node (node (lf 4765048839) (lf 7822230214356251344912) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 9372026958916594040896) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 91269531746326) (lf 59928820162629) (lf 59928820162629)) (lf 1144046262788341934)) (node (node (lf 96217938927759) (lf 131951596797976) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025198314593337364) (lf 1130484879725854732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 9445669815625443835960) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443580601)) (node (node (lf 47830836387863) (lf 112160789856286) (lf 47830836387863) (lf 47830836387863)) (node (lf 516157) (lf 1130511269750145062) (lf 516157) (lf 516157)) (lf 6376054815) (lf 3522835)) (node (node (lf 990895282651873420) (lf 7379517383576880857140) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 17180917768) (lf 1613893) (lf 1613893)) (lf 16040911047) (lf 3375457))) (node (node (node (lf 9740205143287027277828) (lf 117657408552976) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 34637770711055) (lf 7896161338824648720460) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707800064226900869260) (lf 108862657576996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175177961)) (node (node (lf 1225023080250851336) (lf 7379508363183486566428) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9002857885867424645268) (lf 16845537300) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1108007568553853078) (lf 69826975227967)) (node (node (lf 100615985488019) (lf 9371756731943835041836) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056347) (lf 1130517868833275972) (lf 2056347) (lf 2056347)) (lf 140752589668560) (lf 3309861)) (node (node (lf 55528894341157) (lf 117659824472116) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1071986461069115400) (lf 1630279) (lf 1630279)) (lf 16175145189) (lf 3162479)))) (node (node (node (node (lf 1204363) (lf 5756068777307456864272) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 7896161326730020814902) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899528713) (lf 7674521152677973508110) (lf 4899528713) (lf 4899528713)) (lf 62129722466349)) (node (node (lf 95118293049483) (lf 94568200896536) (lf 95118293049483) (lf 95118293049483)) (node (lf 1581229) (lf 139652204838996) (lf 1581229) (lf 1581229)) (node (lf 123709085524113) (lf 140750642741316) (lf 123709085524113) (lf 123709085524113)) (lf 16443416757)) (node (node (lf 46732801187861) (lf 8855392004271011168284) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 1130537656955863062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2056413) (lf 141304358772929)) (node (node (lf 31337759285257) (lf 131952938975276) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523358271) (lf 1130534364192292972) (lf 8523358271) (lf 8523358271)) (lf 7852564517) (lf 3211577))) (node (node (node (lf 13221666949) (lf 85771570872336) (lf 13221666949) (lf 13221666949)) (node (lf 7181033515) (lf 116561118134336) (lf 7181033515) (lf 7181033515)) (node (lf 1044949476249747652) (lf 9076689875064563744782) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 69826438324271)) (node (node (lf 7527046286980976582788) (lf 7822320290746845429784) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16308953267) (lf 138001057775624) (lf 16308953267) (lf 16308953267)) (node (lf 7852433477) (lf 135255768875116) (lf 7852433477) (lf 7852433477)) (lf 140204310421719)) (node (node (lf 117110136348821) (lf 98966650126366) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639129) (lf 16510050422) (lf 12416639129) (lf 12416639129)) (lf 6241755165) (lf 3514795)) (node (node (lf 1269907) (lf 7896125293534955274286) (lf 1269907) (lf 1269907)) (node (lf 17114325151) (lf 891795194289242120) (lf 17114325151) (lf 17114325151)) (lf 7047274567) (lf 3162439))) (node (node (node (lf 11208417415) (lf 105562780467216) (lf 11208417415) (lf 11208417415)) (node (lf 11068532865973856059404) (lf 116561655005256) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344237589254090412032012) (lf 114359276273686) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129856913489)) (node (node (lf 711647915559436422) (lf 86871887822876) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702322573477) (lf 1130531059214909452) (lf 134702322573477) (lf 134702322573477)) (node (lf 7986667591) (lf 8707800059272789360708) (lf 7986667591) (lf 7986667591)) (lf 140753999134904)) (node (node (lf 84023517546408279848181778) (lf 1294366) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1564861) (lf 1130533259983028262) (lf 1564861) (lf 1564861)) (lf 15101321375) (lf 3391773)) (node (node (lf 10551960965571011592206) (lf 105565196386356) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747322053) (lf 1062950674377408520) (lf 117111747322053) (lf 117111747322053)) (lf 15503777959) (lf 3514795))) (node (node (node (lf 11476770955) (lf 116557896908816) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 131955086458956) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1712209) (lf 108862791794726) (lf 1712209) (lf 1712209)) (lf 17248952529)) (node (node (lf 14026940559) (lf 100066027552796) (lf 14026940559) (lf 14026940559)) (node (lf 65424767508503) (lf 1130512368053829652) (lf 65424767508503) (lf 65424767508503)) (lf 6510272585) (lf 141304358887615)) (node (node (lf 118208171532423) (lf 100067101294636) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575917) (lf 1153059506470518852) (lf 4362575917) (lf 4362575917)) (lf 1594336947366314084) (lf 3309863)) (node (node (lf 10773348927599370608644) (lf 7527136373262611120182) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 127008023060679) (lf 8707529812508821061644) (lf 127008023060679) (lf 127008023060679)) (lf 16175145161) (lf 3539315)))) (node (node (node (node (lf 1409359877) (lf 7084234350616960499728) (lf 1409359877) (lf 1409359877)) (node (lf 12416508069) (lf 117659958689846) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 91268994875406) (lf 44535120437257) (lf 44535120437257)) (lf 132507057823949)) (node (node (lf 95117487743109) (lf 7379508360984463310872) (lf 95117487743109) (lf 95117487743109)) (node (lf 16174653585) (lf 139653010145376) (lf 16174653585) (lf 16174653585)) (node (lf 1080978823225868432) (lf 130855172161606) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 69826975031351)) (node (node (lf 117108257235091) (lf 131951865233436) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558581) (lf 11141341222) (lf 35737953558581) (lf 35737953558581)) (lf 2056415) (lf 141303419248833)) (node (node (lf 101715094462613) (lf 100067235512366) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228243487) (lf 9395339272) (lf 4228243487) (lf 4228243487)) (lf 15638241477) (lf 3473723))) (node (node (node (lf 1543577607) (lf 86871082516496) (lf 1543577607) (lf 1543577607)) (node (lf 11745452171) (lf 1572928) (lf 11745452171) (lf 11745452171)) (node (lf 127557309112516) (lf 7674521155976508391444) (lf 127557309112516) (lf 127557309112516)) (lf 140203907735783)) (node (node (lf 25840603766799) (lf 112160387203096) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987412517) (lf 138002668584968) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319253) (lf 135256305746036) (lf 134704470319253) (lf 134704470319253)) (lf 17249001717)) (node (node (lf 7822230220957885309074) (lf 9371765731446508404766) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115288703129) (lf 17181925504) (lf 106115288703129) (lf 106115288703129)) (lf 14832804045) (lf 3260681)) (node (node (lf 10478164980977407000588) (lf 131953073193006) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11806492703664705601592) (lf 12348489736) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7449927719) (lf 3342663))) (node (node (node (lf 40133315338247) (lf 109960827043856) (lf 40133315338247) (lf 40133315338247)) (node (lf 11611185293) (lf 139651399532616) (lf 11611185293) (lf 11611185293)) (node (lf 130305886871749) (lf 134150485868566) (lf 130305886871749) (lf 130305886871749)) (lf 13577380161132323242064)) (node (node (lf 783713206178758790) (lf 7084324429206577840156) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103915996881045) (lf 1130484879860072462) (lf 103915996881045) (lf 103915996881045)) (lf 135804116164807) (lf 2056315)) (node (node (lf 100615582834835) (lf 117658348077086) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056381) (lf 1130511270958104632) (lf 2056381) (lf 2056381)) (lf 1843297) (lf 3359007)) (node (node (lf 105014031999119) (lf 109963242962996) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111478853765) (lf 1044942872669356040) (lf 117111478853765) (lf 117111478853765)) (lf 1621357445551800420) (lf 3309923))) (node (node (node (lf 13624500363) (lf 5829873772398985314328) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971407) (lf 1736788) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395921) (lf 130853024677926) (lf 53331750395921) (lf 53331750395921)) (lf 16577896691)) (node (node (lf 82814444134824463330082835) (lf 109961632350236) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855638) (lf 1130534358286712852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510256153) (lf 9445881521099733975230)) (node (node (lf 7895918115861830975622) (lf 9371810775139363586092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094009373) (lf 1130534361642156102) (lf 4094009373) (lf 4094009373)) (lf 1925351) (lf 3457325)) (node (node (lf 99517413499013) (lf 9371810780636921724982) (lf 99517413499013) (lf 99517413499013)) (node (lf 126457260597382) (lf 114358605185036) (lf 126457260597382) (lf 126457260597382)) (lf 7449976939) (lf 3342711))))) (node (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 30239724199943) (lf 7896125297933001785398) (lf 30239724199943) (lf 30239724199943)) (node (lf 4899528773) (lf 8781478918390379118604) (lf 4899528773) (lf 4899528773)) (lf 16040943819)) (node (node (lf 42333143965709) (lf 6715326495137909162008) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174669997) (lf 131956428636256) (lf 16174669997) (lf 16174669997)) (node (lf 123709085556937) (lf 130854232637496) (lf 123709085556937) (lf 123709085556937)) (lf 9224480056519836713138)) (node (node (lf 14161207443) (lf 112160655638556) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 1130494776001740822) (lf 100617327796375) (lf 100617327796375)) (lf 778333) (lf 70927023743041)) (node (node (lf 1253401) (lf 131952938975276) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 1130531063778312272) (lf 12685058205) (lf 12685058205)) (lf 7315726437) (lf 3457327))) (node (node (node (lf 2483200005) (lf 8855121781696298680336) (lf 2483200005) (lf 2483200005)) (node (lf 1515685) (lf 109964048269376) (lf 1515685) (lf 1515685)) (node (lf 5436416009) (lf 129751902421006) (lf 5436416009) (lf 5436416009)) (lf 8855504637150434525356)) (node (node (lf 112710479093893) (lf 100065759117336) (lf 112710479093893) (lf 112710479093893)) (node (lf 1080969475363537040) (lf 137998104625160) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 14430150867) (lf 130855843250256) (lf 14430150867) (lf 14430150867)) (lf 16577880247)) (node (node (lf 99516339658901) (lf 94568603549726) (lf 99516339658901) (lf 99516339658901)) (node (lf 1405158271937331224) (lf 13959913552) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 9224371956932425629850) (lf 3227907)) (node (node (lf 12349284502) (lf 105564793733166) (lf 12349284502) (lf 12349284502)) (node (lf 12953575583) (lf 882783596853706760) (lf 12953575583) (lf 12953575583)) (lf 16443547845) (lf 3408193))) (node (node (node (lf 4764852231) (lf 95667175669776) (lf 4764852231) (lf 4764852231)) (node (lf 59926403964965) (lf 117660629778496) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772246155) (lf 129752305074196) (lf 15772246155) (lf 15772246155)) (lf 9372026984762366017710)) (node (node (lf 96216999387275) (lf 139648178307096) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987297813) (lf 138005084798984) (lf 64324987297813) (lf 64324987297813)) (node (lf 990909030104334484) (lf 8781541992974418231352) (lf 990909030104334484) (lf 990909030104334484)) (lf 16577798329)) (node (node (lf 17044108140563) (lf 109961766567966) (lf 17044108140563) (lf 17044108140563)) (node (lf 1581241) (lf 1130537657895387172) (lf 1581241) (lf 1581241)) (lf 8523620447) (lf 3408145)) (node (node (lf 846763051944411276) (lf 123156980039726) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17248559293) (lf 15838576648) (lf 17248559293) (lf 17248559293)) (lf 15638257863) (lf 3277145))) (node (node (node (lf 9740205138888510980100) (lf 112159850332176) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 131955086458956) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 7674737329858134196246) (lf 130305886822541) (lf 130305886822541)) (lf 16175194349)) (node (node (lf 44531361882121) (lf 9371720694350722990108) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857885867424759956) (lf 1130533258372415502) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 999917328870719638) (lf 2056427)) (node (node (lf 100615582834823) (lf 139648580960286) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466539) (lf 1130537659237564472) (lf 1466539) (lf 1466539)) (lf 123709958095056) (lf 3522847)) (node (node (lf 999903581552459918) (lf 131953475846196) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1026932878649892996) (lf 1062963868517138440) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 132506789404873) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 131953610063926) (lf 12282355879) (lf 12282355879)) (node (lf 57729796874311) (lf 6124994650483552600078) (lf 57729796874311) (lf 57729796874311)) (lf 1941613)) (node (node (lf 86321394720907) (lf 86871619387416) (lf 86321394720907) (lf 86321394720907)) (node (lf 12953444497) (lf 2080894) (lf 12953444497) (lf 12953444497)) (node (lf 123709085556881) (lf 127556503011396) (lf 123709085556881) (lf 123709085556881)) (lf 16443662517)) (node (node (lf 29139004497941) (lf 1277980) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 1130531059885998102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1827037) (lf 17249067233)) (node (node (lf 31337759301641) (lf 116559775957036) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592311) (lf 1130534363923857512) (lf 4362592311) (lf 4362592311)) (lf 7315693637) (lf 3408183))) (node (node (node (lf 11074117765) (lf 7084252365015470014480) (lf 11074117765) (lf 11074117765)) (node (lf 3154485291) (lf 7822338327135587500096) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 7305793436785970806798) (lf 128106595147973) (lf 128106595147973)) (lf 1957999)) (node (node (lf 7527046280383705464964) (lf 105563317338136) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 2056200) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 130857453863016) (lf 14430134419) (lf 14430134419)) (lf 16577781975)) (node (node (lf 117110136316053) (lf 95668115193886) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639157) (lf 16846258284) (lf 12416639157) (lf 12416639157)) (lf 6510321693) (lf 3326211)) (node (node (lf 221203) (lf 109962840309806) (lf 221203) (lf 221203)) (node (lf 17114325175) (lf 936830091722391560) (lf 17114325175) (lf 17114325175)) (lf 1892455) (lf 3547567))) (node (node (node (lf 10134610055) (lf 98965710602256) (lf 10134610055) (lf 10134610055)) (node (lf 11068316684945203691532) (lf 139650862661696) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535388872717) (lf 101165136543766) (lf 44535388872717) (lf 44535388872717)) (lf 1974385)) (node (node (lf 96217938911371) (lf 139648178307096) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740197) (lf 16845471756) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653250196) (lf 7674737355146901635140) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17248886969)) (node (node (lf 47832447000599) (lf 9371864810638310735902) (lf 47832447000599) (lf 47832447000599)) (node (lf 499755) (lf 1130512369261789222) (lf 499755) (lf 499755)) (lf 8523603999) (lf 3162391)) (node (node (lf 8117414155484147122316) (lf 100067638165556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 1062939679260966920) (lf 46734412161093) (lf 46734412161093)) (lf 16040911015) (lf 3408225))) (node (node (node (lf 1138699) (lf 131951059927056) (lf 1138699) (lf 1138699)) (node (lf 61026049777679) (lf 116561923440716) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 114360215797796) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17248952557)) (node (node (lf 1225023080250834952) (lf 98966515908636) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1499191) (lf 1130493676355878932) (lf 1499191) (lf 1499191)) (lf 6510272597) (lf 115457138711704186634616894)) (node (node (lf 118208171532435) (lf 100067101294636) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 1130531062973005892) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 140752589652176) (lf 3326245)) (node (node (lf 1315079681447600132) (lf 131953475846196) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1468229559387750471) (lf 1099008059235991560) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 132506789388489) (lf 3285391)))) (node (node (node (node (lf 80273610948740) (lf 5829855753602429288464) (lf 80273610948740) (lf 80273610948740)) (node (lf 127005875364007) (lf 116560447045686) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 8559964868217642598414) (lf 57729259986953) (lf 57729259986953)) (lf 13429734148749317144652)) (node (node (lf 112710479093899) (lf 95667712540696) (lf 112710479093899) (lf 112710479093899)) (node (lf 1417361) (lf 131955757547606) (lf 1417361) (lf 1417361)) (node (lf 132505178546321) (lf 114362497499206) (lf 132505178546321) (lf 132505178546321)) (lf 1103514964915290292)) (node (node (lf 46732801122309) (lf 116558702215196) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653869361651826838) (lf 1130538756467507222) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810587) (lf 17248952545)) (node (node (lf 1677893641) (lf 139649520484396) (lf 1677893641) (lf 1677893641)) (node (lf 4228309039) (lf 1130537662727225452) (lf 4228309039) (lf 4228309039)) (lf 6778560549) (lf 3277113))) (node (node (node (lf 13221798021) (lf 6346391609265000529936) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 117660629778496) (lf 11745468587) (lf 11745468587)) (node (lf 114362699792580) (lf 82473304375316) (lf 114362699792580) (lf 114362699792580)) (lf 69826438291503)) (node (node (lf 1171471) (lf 109961363914776) (lf 1171471) (lf 1171471)) (node (lf 1089971177462849682) (lf 138001863180296) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5704818709) (lf 140753327095916) (lf 5704818709) (lf 5704818709)) (lf 140204310323415)) (node (node (lf 117110136283269) (lf 100066161770526) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515703) (lf 16509788278) (lf 1515703) (lf 1515703)) (lf 15101305045) (lf 3547567)) (node (node (lf 1269899) (lf 112161863598126) (lf 1269899) (lf 1269899)) (node (lf 9371810785588483047582) (lf 936831191234035720) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 7047274535) (lf 3211591))) (node (node (node (lf 13355901063) (lf 8855301925681393827856) (lf 13355901063) (lf 13355901063)) (node (lf 11068532865973856010252) (lf 117661166649416) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114947084) (lf 127553416003606) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129722695761)) (node (node (lf 783705509597364358) (lf 8855148809891132719132) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702322573461) (lf 1130533258238197772) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839052823) (lf 8781713137456840015942) (lf 5839052823) (lf 5839052823)) (lf 135256306679992)) (node (node (lf 84023517546404981246148614) (lf 139648580960286) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548467) (lf 1130534359494672422) (lf 1548467) (lf 1548467)) (lf 17114587351) (lf 3440925)) (node (node (lf 10551960982613777399830) (lf 109963242962996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907840344261) (lf 1071957873766367240) (lf 125907840344261) (lf 125907840344261)) (lf 9076870068535266164902) (lf 3539297))) (node (node (node (lf 13624254603) (lf 123154966773776) (lf 13624254603) (lf 13624254603)) (node (lf 11745419407) (lf 139651667968076) (lf 11745419407) (lf 11745419407)) (node (lf 53331750395977) (lf 114360350015526) (lf 53331750395977) (lf 53331750395977)) (lf 7986913395)) (node (node (lf 14026940557) (lf 7527136358968959959068) (lf 14026940557) (lf 14026940557)) (node (lf 65424633258007) (lf 1130517865612050452) (lf 65424633258007) (lf 65424633258007)) (lf 6510272537) (lf 140204310388927)) (node (node (lf 118209782210711) (lf 9371765739143089799212) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575901) (lf 1130517868967493702) (lf 4362575901) (lf 4362575901)) (lf 1892581) (lf 3326247)) (node (node (lf 12148121765) (lf 105565330604086) (lf 12148121765) (lf 12148121765)) (node (lf 118210990497927) (lf 6789077436038792790028) (lf 118210990497927) (lf 118210990497927)) (lf 1974505) (lf 3162487)))) (node (node (node (node (lf 2483101701) (lf 7379382255796850196496) (lf 2483101701) (lf 2483101701)) (node (lf 15637733541) (lf 123157516910646) (lf 15637733541) (lf 15637733541)) (node (lf 7047028805) (lf 107761669537806) (lf 7047028805) (lf 7047028805)) (lf 132507057823917)) (node (node (lf 112709673787525) (lf 98966247473176) (lf 112709673787525) (lf 112709673787525)) (node (lf 1581201) (lf 139654083887216) (lf 1581201) (lf 1581201)) (node (lf 1080987069898653840) (lf 135253218738246) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 13798732086116386390070)) (node (node (lf 99516339626131) (lf 139648446742556) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813337) (lf 16845684774) (lf 31339772813337) (lf 31339772813337)) (lf 1826971) (lf 1157564758318907584)) (node (node (lf 101165338640532) (lf 7896026214343152943150) (lf 101165338640532) (lf 101165338640532)) (node (lf 8523341871) (lf 882782497342062600) (lf 8523341871) (lf 8523341871)) (lf 15638241445) (lf 3506491))) (node (node (node (lf 2617319431) (lf 7084324422609508073488) (lf 2617319431) (lf 2617319431)) (node (lf 15772016811) (lf 139650862661696) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 8559964871516177481748) (lf 1663051) (lf 1663051)) (lf 140203907735727)) (node (node (lf 25840603750411) (lf 116558433779736) (lf 25840603750411) (lf 25840603750411)) (node (lf 33538930286629) (lf 127553751547912) (lf 33538930286629) (lf 33538930286629)) (node (lf 134705007206597) (lf 140753998184566) (lf 134705007206597) (lf 134705007206597)) (lf 16577896681)) (node (node (lf 7822230218758660702340) (lf 105563719991326) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526453) (lf 1130504672546062372) (lf 12953526453) (lf 12953526453)) (lf 14832803997) (lf 3293449)) (node (node (lf 10478164998020038606868) (lf 1425454) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11806492703664705601592) (lf 13153894408) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7986798663) (lf 3391821))) (node (node (node (lf 13745036271621) (lf 8855337954478412857360) (lf 13745036271621) (lf 13745036271621)) (node (lf 15906218149) (lf 117661166649416) (lf 15906218149) (lf 15906218149)) (node (lf 121510062301381) (lf 135249997512726) (lf 121510062301381) (lf 121510062301381)) (lf 13577380161132323209296)) (node (node (lf 1187857) (lf 7527046286976412385308) (lf 1187857) (lf 1187857)) (node (lf 134702859460757) (lf 1130494775464869902) (lf 134702859460757) (lf 134702859460757)) (lf 118211661586583) (lf 1040507)) (node (node (lf 118207768879251) (lf 9371909846634584522782) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 1130512370469748792) (lf 1564851) (lf 1564851)) (lf 12987084341976450695248) (lf 3408159)) (node (node (lf 122606218043535) (lf 9371846808334429126708) (lf 122606218043535) (lf 122606218043535)) (node (lf 125908377247941) (lf 1062957271447273480) (lf 125908377247941) (lf 125908377247941)) (lf 13282160193960349040712) (lf 3342691))) (node (node (node (lf 7453250302387237781643) (lf 6715317487938654404632) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 139652204838996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418129) (lf 135251071254566) (lf 62127843418129) (lf 62127843418129)) (lf 16443662547)) (node (node (lf 10134659219) (lf 7822320292945868685340) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 1130538756333289492) (lf 101717107957911) (lf 101717107957911)) (lf 5704851481) (lf 9445881521099197104318)) (node (node (lf 7896026205551489900690) (lf 112161729380396) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953559221) (lf 1130537660177088582) (lf 12953559221) (lf 12953559221)) (lf 1990887) (lf 3506477)) (node (node (lf 125906229502117) (lf 109963377180726) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789254) (lf 129751768203276) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7449960491) (lf 3449251))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3383707) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1324114369164197927) (lf 112162400469046) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 57729259987013) (lf 8707800028486463782924) (lf 57729259987013) (lf 57729259987013)) (lf 16040943787)) (node (node (lf 42334217707533) (lf 7084261376612771282968) (lf 42334217707533) (lf 42334217707533)) (node (lf 1581231) (lf 1835104) (lf 1581231) (lf 1581231)) (node (lf 132505178579145) (lf 135252279214136) (lf 132505178579145) (lf 132505178579145)) (lf 2007157)) (node (node (lf 7748434236364146507923) (lf 116558702215196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 1130504671606538262) (lf 135801968418967) (lf 135801968418967)) (lf 778315) (lf 70927023611969)) (node (node (lf 13745439023113) (lf 1409068) (lf 13745439023113) (lf 13745439023113)) (node (lf 12684992669) (lf 1130533262801600592) (lf 12684992669) (lf 12684992669)) (lf 7852597349) (lf 3391797))) (node (node (node (lf 4630683653) (lf 83572547584016) (lf 4630683653) (lf 4630683653)) (node (lf 1908901) (lf 8855337980866691924032) (lf 1908901) (lf 1908901)) (node (lf 57729796874249) (lf 130851414065166) (lf 57729796874249) (lf 57729796874249)) (lf 1080994218401956012)) (node (node (lf 112711552966797) (lf 7527136356769936703512) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691421747) (lf 137998238859272) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 135253889826896) (lf 16309199059) (lf 16309199059)) (lf 17114783975)) (node (node (lf 117108525703317) (lf 94568603549726) (lf 117108525703317) (lf 117108525703317)) (node (lf 1405158271937314840) (lf 16846028880) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 1810525) (lf 3260675)) (node (node (lf 12349284500) (lf 8855301942174068244526) (lf 12349284500) (lf 12349284500)) (node (lf 17114341567) (lf 891790796242665480) (lf 17114341567) (lf 17114341567)) (lf 16443547813) (lf 3473729))) (node (node (node (lf 2617434119) (lf 95667175669776) (lf 2617434119) (lf 2617434119)) (node (lf 59926403964941) (lf 123158187999296) (lf 59926403964941) (lf 59926403964941)) (node (lf 128656552321162) (lf 135249863294996) (lf 128656552321162) (lf 128656552321162)) (lf 1080995317913796782)) (node (node (lf 87420906365063) (lf 116558433779736) (lf 87420906365063) (lf 87420906365063)) (node (lf 93089501971846011145191444) (lf 138005219033096) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653364884) (lf 8560226100085774745656) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17248985321)) (node (node (lf 17044108140551) (lf 112160789856286) (lf 17044108140551) (lf 17044108140551)) (node (lf 12953526425) (lf 1130538757407031332) (lf 12953526425) (lf 12953526425)) (lf 6510338079) (lf 3457297)) (node (node (lf 990878240020267148) (lf 131953073193006) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17248559289) (lf 15972810760) (lf 17248559289) (lf 17248559289)) (lf 15638257831) (lf 3391835))) (node (node (node (lf 9740205143286557491204) (lf 9371864802941729341456) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026049810471) (lf 1671244) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132676) (lf 9445669796933746163734) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17248952559)) (node (node (lf 1224988445433233416) (lf 95667980976156) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002839869819446395028) (lf 1071934784021946382) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1108007568553951382) (lf 2089087)) (node (node (lf 118207768879239) (lf 7084360466799689891884) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056371) (lf 1130538758749208632) (lf 2056371) (lf 2056371)) (lf 140752589668572) (lf 3178789)) (node (node (lf 8191210140077751713934) (lf 1474612) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276696404100) (lf 1153035862406725640) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15638257865) (lf 3342697)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 15503581351) (lf 1490998) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453641) (lf 7231799294908138962958) (lf 44535120453641) (lf 44535120453641)) (lf 59930564993069)) (node (node (lf 95117487743115) (lf 6641602569237720039448) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174817455) (lf 117661971955796) (lf 16174817455) (lf 16174817455)) (node (lf 132505178579089) (lf 129755526299716) (lf 132505178579089) (lf 132505178579089)) (lf 16443547861)) (node (node (lf 46731190542357) (lf 139648446742556) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 1130533258909286422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810643) (lf 17249067201)) (node (node (lf 1677910025) (lf 117659287601196) (lf 1677910025) (lf 1677910025)) (node (lf 4362592303) (lf 1130537662458789992) (lf 4362592303) (lf 4362592303)) (lf 7315693605) (lf 3424567))) (node (node (node (lf 13221601413) (lf 85771570872336) (lf 13221601413) (lf 13221601413)) (node (lf 3020251147) (lf 8855355995265201438784) (lf 3020251147) (lf 3020251147)) (node (lf 128107132035271) (lf 8560172033800502018062) (lf 128107132035271) (lf 128107132035271)) (lf 69826572574823)) (node (node (lf 7527046286980976582794) (lf 7527172385566955733016) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16308936883) (lf 137999715434504) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771796639890) (lf 135255500439656) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16577781943)) (node (node (lf 99516339626117) (lf 9371729702649489375262) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719513) (lf 16846323828) (lf 106115288719513) (lf 106115288719513)) (lf 6241820749) (lf 3350935)) (node (node (lf 1286299) (lf 109962840309806) (lf 1286299) (lf 1286299)) (node (lf 12819226783) (lf 10066509832) (lf 12819226783) (lf 12819226783)) (lf 7449944167) (lf 3195205))) (node (node (node (lf 11208351879) (lf 100065222246416) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865973856059428) (lf 112163608428616) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928820162573) (lf 107762206408726) (lf 59928820162573) (lf 59928820162573)) (lf 62129856946281)) (node (node (lf 96217938911367) (lf 6346391615862070296604) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740181) (lf 1130494775330652172) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 8707755023276515573828) (lf 1761367) (lf 1761367)) (lf 140753999134952)) (node (node (lf 30238650327059) (lf 117658348077086) (lf 30238650327059) (lf 30238650327059)) (node (lf 516139) (lf 1130517866820010022) (lf 516139) (lf 516139)) (lf 15101321431) (lf 3277079)) (node (node (lf 1302559) (lf 105565196386356) (lf 1302559) (lf 1302559)) (node (lf 11953940561512800755716) (lf 891803990382395400) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16577781959) (lf 3473761))) (node (node (node (lf 1006739467) (lf 1179664) (lf 1006739467) (lf 1006739467)) (node (lf 11142112669538808283150) (lf 9371900864724097204300) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854107422429315212) (lf 135250937036836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175177937)) (node (node (lf 9731956877) (lf 98966515908636) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 1130494775867523092) (lf 31339772698647) (lf 31339772698647)) (lf 5839167561) (lf 115457138711704186097745982)) (node (node (lf 118209782145171) (lf 7822239236948668891180) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 1130533261996294212) (lf 1548349) (lf 1548349)) (lf 843877) (lf 3162407)) (node (node (lf 1315106069726666756) (lf 139650057355316) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1468229558448218118) (lf 78074720927756) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 15638241481) (lf 3457393)))) (node (node (node (node (lf 1089541) (lf 6641512492847125954576) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 9371900852629469298742) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436416069) (lf 9076473702282449567758) (lf 5436416069) (lf 5436416069)) (lf 132507057873101)) (node (node (lf 112711552835723) (lf 95667712540696) (lf 112711552835723) (lf 112711552835723)) (node (lf 1974445) (lf 139652339056726) (lf 1974445) (lf 1974445)) (node (lf 132506252353681) (lf 127556637229126) (lf 132506252353681) (lf 132506252353681)) (lf 2023543)) (node (node (lf 86321931657363) (lf 8855401011470265925660) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 1153059503383511062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1827027) (lf 17248952513)) (node (node (lf 3825410069) (lf 98967723868206) (lf 3825410069) (lf 3825410069)) (node (lf 4228309023) (lf 1130538762373087342) (lf 4228309023) (lf 4228309023)) (lf 15906709733) (lf 3359035))) (node (node (node (lf 1105927) (lf 7526983229984559317008) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 123158187999296) (lf 11611234443) (lf 11611234443)) (node (lf 127556839325892) (lf 6051207677487115059220) (lf 127556839325892) (lf 127556839325892)) (lf 110621361578709332567834670)) (node (node (lf 17043571204107) (lf 112160387203096) (lf 17043571204107) (lf 17043571204107)) (node (lf 1482805) (lf 138001997414408) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 135255903092846) (lf 134704470319301) (lf 134704470319301)) (lf 140204310192311)) (node (node (lf 6641530511650192507012) (lf 7896026205547059920926) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639129) (lf 16846340214) (lf 12416639129) (lf 12416639129)) (lf 15101305037) (lf 3178761)) (node (node (lf 1286173) (lf 9371864819434403758126) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1044917583901540360) (lf 1581121) (lf 1581121)) (lf 7986864231) (lf 3260743))) (node (node (node (lf 13356032135) (lf 105562780467216) (lf 13356032135) (lf 13356032135)) (node (lf 11611234445) (lf 131954818023496) (lf 11611234445) (lf 11611234445)) (node (lf 114912724082885) (lf 129752439291926) (lf 114912724082885) (lf 114912724082885)) (lf 70926084153425)) (node (node (lf 783713206245908618) (lf 86871887822876) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 101716973625493) (lf 1130537656284774412) (lf 101716973625493) (lf 101716973625493)) (node (lf 7986667543) (lf 9445795929609149972560) (lf 7986667543) (lf 7986667543)) (lf 140753999036600)) (node (node (lf 84023517546408279848181766) (lf 116558836432926) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548459) (lf 1130537658029604902) (lf 1548459) (lf 1548459)) (lf 14967038111) (lf 3473693)) (node (node (lf 10551960982613777399822) (lf 7822320306140008218676) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 112713432342661) (lf 891820483057057800) (lf 112713432342661) (lf 112713432342661)) (lf 1908841) (lf 3162467))) (node (node (node (lf 11476787339) (lf 131951059927056) (lf 11476787339) (lf 11476787339)) (node (lf 16040452263) (lf 117661971955796) (lf 16040452263) (lf 16040452263)) (node (lf 44535388905489) (lf 127554489745446) (lf 44535388905489) (lf 44535388905489)) (lf 7986896947)) (node (node (lf 114358941237388) (lf 105563585773596) (lf 114358941237388) (lf 114358941237388)) (node (lf 65425170161703) (lf 1130531059751780372) (lf 65425170161703) (lf 65425170161703)) (lf 5839069209) (lf 9445881521099734106334)) (node (node (lf 118209782145159) (lf 7527136367765052981292) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074925) (lf 1130531063107223622) (lf 4094074925) (lf 4094074925)) (lf 1925349) (lf 3375405)) (node (node (lf 15369347237) (lf 8855301946572114755638) (lf 15369347237) (lf 15369347237)) (node (lf 126458200129735) (lf 8707538819708075819020) (lf 126458200129735) (lf 126458200129735)) (lf 1908937) (lf 3252619)))) (node (node (node (node (lf 4630585349) (lf 7526956208386795044880) (lf 4630585349) (lf 4630585349)) (node (lf 1515687) (lf 131953610063926) (lf 1515687) (lf 1515687)) (node (lf 4899512329) (lf 108861181181966) (lf 4899512329) (lf 4899512329)) (lf 132507057627309)) (node (node (lf 95118293082253) (lf 98966247473176) (lf 95118293082253) (lf 95118293082253)) (node (lf 1974465) (lf 16844546056) (lf 1974465) (lf 1974465)) (node (lf 1080987069898621072) (lf 140750776959046) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 13798700558169410289718)) (node (node (lf 117108525670547) (lf 6641602572536254922782) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558553) (lf 16845832248) (lf 35737953558553) (lf 35737953558553)) (lf 1728715) (lf 3162371)) (node (node (lf 10268885140) (lf 8855256906177794457646) (lf 10268885140) (lf 10268885140)) (node (lf 8523341855) (lf 891789696731021320) (lf 8523341855) (lf 8523341855)) (lf 16443613413) (lf 3522875))) (node (node (node (lf 4764803079) (lf 94567664025616) (lf 4764803079) (lf 4764803079)) (node (lf 15771984011) (lf 8855392024062220468288) (lf 15771984011) (lf 15771984011)) (node (lf 5167996939) (lf 101165002326036) (lf 5167996939) (lf 5167996939)) (lf 140203773485231)) (node (node (lf 9961448974183116652550) (lf 117657945423896) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638464533) (lf 138004279394312) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 7674728341350577111096) (lf 121510330671253) (lf 121510330671253)) (lf 16577896633)) (node (node (lf 7822230220957683957892) (lf 8855301933377975222302) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622745) (lf 891802896575283236) (lf 12416622745) (lf 12416622745)) (lf 14832738461) (lf 3326217)) (node (node (lf 10478164998020038606860) (lf 139649654702126) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441222253865320508) (lf 13288128520) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 7986798631) (lf 3457357))) (node (node (node (lf 40133852274697) (lf 109960827043856) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684992653) (lf 131954818023496) (lf 12684992653) (lf 12684992653)) (node (lf 130306155323589) (lf 140747555733526) (lf 130306155323589) (lf 130306155323589)) (lf 13577380161132188991568)) (node (node (lf 9346855575561) (lf 94568469331996) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322458773) (lf 882790748645785614) (lf 134702322458773) (lf 134702322458773)) (lf 135804653068487) (lf 1007731)) (node (node (lf 87421443301511) (lf 123155906297886) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564843) (lf 1130531062167699512) (lf 1564843) (lf 1564843)) (lf 141302345490641) (lf 3440927)) (node (node (lf 855771350710796430) (lf 112162266251316) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 117111747289221) (lf 936857579513495560) (lf 117111747289221) (lf 117111747289221)) (lf 1621353597059760200) (lf 3178857))) (node (node (node (lf 1155085) (lf 7379400274593406222360) (lf 1155085) (lf 1155085)) (node (lf 1433773) (lf 131955757547606) (lf 1433773) (lf 1433773)) (node (lf 62128917192777) (lf 140748629475366) (lf 62128917192777) (lf 62128917192777)) (lf 16443662515)) (node (node (lf 12013707411) (lf 109961632350236) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 10403102742) (lf 105015777091735) (lf 105015777091735)) (lf 6510157849) (lf 9408965512754617893054)) (node (node (lf 7896026202252887867526) (lf 112161729380396) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559213) (lf 1130538759688732742) (lf 12953559213) (lf 12953559213)) (lf 1990891) (lf 3522861)) (node (node (lf 125906229436549) (lf 9371846809433940754486) (lf 125906229436549) (lf 125906229436549)) (node (lf 126458200121478) (lf 135249326424076) (lf 126458200121478) (lf 126458200121478)) (lf 16040960235) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p24638 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x162420e85de8edf0c8c3b787ff0f21307607e81389837058c2ab81e6816715641d986fc815f02bc00580b2983311ec0744c0b8756342a57fc53b07a611a254dc6e10aaa1adc37d4a9983560e5c0a481d4948f15743f5c3bf0fa21f4c3d441e38362078a3e2c3a70df905065238a990e0a2a6a09dc13b001a05023cac03307c5116603a845901590c9602a83248e531b8435086fb0a2e1a12391c55d0dde171e40287ca864b13846a240d987621bfa02dc59b07c100de01d803d007e00e406e805b00b203942e380d9192a307c6288c7304ea00dc2d683248e43162c0f743258442325c0008219043e31ac640858b064900de01b8221192e000410f8217190208641858c6b193a162c2d883258bbe1f843f187230e521da43ca81ef064a090c12583b7193219bc15240d981ba00ec01e8039006e1c8457f8c0b189609d42e980d907fe35042ab83ab03c51c8607280dd007a00e401b87211832308463a87eb0f893066390805900b6037401e8039006e1fac60c8c7b0b9631a41fd842b18e1306601b85d3044235043e2830b1846309c61486690b620fec323842b0bfe30746978c248fd71fac60d827918f51fae13b8275184d1c862e380e500b2016c06e803d007200dc0008721184231d413a82211a823284180830b043216bc6418c6d0b16177c3f087e30e461ca43b4879503de0c94121824b076e0a94651872f8cda1b5a390c0dd007a00e401b87210fd61cbc11087c518451fae6b18c768e5f09d41108c228e43171c02c805b01ba00f401c80370e421cbc60d8c6901b231c421583f902ea058c451472f81ba00dc2e9872f0f8b35042e980d902ea0ffa390c5af00b2016c06e803d007200dc1328c1918d2356c21583fb1ae60fe42e78c79099e31f42fd864f0b0a178c3ef87e30e421ca43f587c50c6e140c374855b1b0631fa60cc2750ba600dc397c3fb085630743978219183136161d686f89b0719cc24f44bd8cd2192225bc4b7097a14926c0c5af0ca217826bfc53b08d935f634986d49af717141fe4d7785560c3a6b2c03302791e4e6b387929abb1ca43e285009aab090c1524b1b81fa05fa37fc6e10dfd1f5e3f687948b8f00ec01e8039006e0bb42e387d71816312c13a8d408b8f0bb4072805b007a00fc01c80370002325460f8c7304ea085c2ba857b0b5a17342e382191936325c635858b0e5e177c6aa87e10e461da40f78243049635dc64c47d781ca016402d80dd007a00e401b8d7b18ea2c6c60d8b1d0fae036406a81dd001601e46348c7108560fec1fc857509ba0f9422e852498d300dc6b18c7701ba31a463d85cb07fe13846b285b118f91f5e6bd803d006e039463a80391836358c63b805900b60374132827918f631a46ad842b07f635cc2e78c790fae31f2634c0371ac631dc2d780dd1aca0ffc2ba857b0b9e31f46ae844908a21cbc63c8c690cde09743124d65806e358c63b8589099e138463e8d5d089211442ef8d6518f135ee17680e5007200dc6a08d7b04ea30826bdc03705da35042e9803d007235ec6ad842b07f535ee17680371a82016c01c827704ea088410c8c2718461cbc60c4d79894a14926bbc45f0cde18926bac42d1a7d35ce22f8d718cde126a6b7cd6b0bbd35b63ff87ea9ad7359c3f04d698b5200d41f247d78b6e161432785fb0bbe1f7c39087d70fd615cc34c86368f631f243d84d6790021da26b2c7e30cde1ca424e87c50ab6140a6b1c42f1a7f17141fd476d896a22ca397c5af0b12000469f85df010e1f9c0f7872f0ed901f60da807c9ac334ac1e84d2f88a234ba6afc7e31a9b1fb43e2476580f2034a39ac7650aba1cd43ea475b9a9a1d6a6aec5b11a5d356e60e827518e1356637082170b9a174437f4d578ba60fea6aacc891a8231c26a9c0fd02f13546242856499cf14e46734d4f870e07226a6c8070f95352e098811f0029352608d812b0029072629e81c89a8f14ec2624d458b9e0ffa6a1c5d307fd34e60d78d389a83174c10b4d3f8b5e34ba69bc1af1a6d34f640087ae9a771d4c3e6477990061de269cc53f1a6f0e040e54d358f621f243b54ce98bee10ea3c4c53f19d11d563c487fd0ea934ce0b181a49a630d142fb86d68df31b8437c4d2f800216241e78d2d8bbe34ae3d788010fc134a62ff86229a4f15f42bf86429a4b15d42bb86428fdf04d41ef84cc8e631cc43f74317862e0d9413e4d2388861492688c38d1a213486398874701d1347e3d2875390061d4a3a4c0b50e671ea407487330e9134763d2878790061e1a68dc5cb00aa0fea68cc2ab1a2f08d41c1836c9a2b0e1409283c09a27072c0e383850279344615382fa9a1f0ccc0d24d0d825a069a685c1b102c2078a684c5a507cd341e3b3864b8ffe1dba324c6490af6192a06bc0d7001e0362682c81107761eae39a87aa9a071c843eb85729a030ccc67fc16503491e163f887848f03201c3c04cfd81fa005267dc1b103c933e625284c699ef06ac1c883bf03ae33d63d18cf3900e1d6a678c80f0ec71f4c3b14805900e2012677c5730fbe1ffc3eb4ced877e33ae40288070f4533a60d780a719cf0e1c0e54ce5871e338e1ba81a9077e020c3d481bf19c31ccc3ac47458352020c0df83c381d21d4c4018744839306bc09381c8878306bc0e4434b87860d2c1e04cdf835214b41ba81bc99bb06ac2a3839103a9336e18f838d0781) (q (ReplayFast.packedGroup 6 0x35866d68589004e35826ebccf303a936fe2da82089b5b16242ee4d13889a31a233dc6d90cf61b5a688c08d0029201e2a98cfa900714e41c281ca90031c342b547ff8a72071a3fcc5510e1a14dc2b447f78b6a1fda3f9c03d1bad1fc620a8dde8fdf06bc6df47ed835e344a3a2c37b0e891f762da8e348fb716e46fb476f807a1dba330c04b0cc11f4e2088dac8fa30bc440047c9809637c23e3c04b1bf11f0629d87ee837b06a40de41d1835607420ebc1ab03ad06fe0d481be838306a40e041b9835206e20ddc1a903751eb618d8d1083b306ac0ec41d5835607520e9c1ab03a51bc636e86f08ddb1b7437646ef8dba1bba07dc7ad01f51efe3e987d08f431f4c3e0472d8f421cb23a1c7a10e851cae3e4872a8f7b1fc43df47478fe21d1a285c8030a151c9e40187268f37200c3de478b900e1e2a3ccc7ed0ff11c7e3ff871e8cf31fcc33c45738fba15ca3a5c7db0ae5142e3e3850a86a31e6c1a847278f320d4207dc74b01f5001e39380068e4b1c94003471f8e3e001a395c72b000d1cb639680069c3306bc70c4e0b808a382a727c5391b1d381e2098e069b47163c6d14d838096360a60dc1b118351f1637087c499cf06bc67341078366041a342c6e30d091bde37086f68df71b8437d46fd8dc21bf20e2c1af0389071e0d781c6839b06bc0e6460b8dca182a0f0c1b103c1079e0d881e683bf06c40ef4e1d8b9e387254dc3ad153502ce37080b29a83015c6a04e4d88c20f926f3c5b31bce0fb2725c4a509c539260ac80149c8f030c00a4e37883a38da722c5891c8716d463c820a85ab0b541b64df381fa37ca718c41d1c61390626783f89c1b172c1fd4d198b4238323cec3a91a311d663ac83510fa61e723bac7a10ee938fe28784e29c7b05fc00980d49c77155406c4327876e0c9a71cc5c90bfe160271bc0270f2234ac71847238a8a1c8a71acd8718f331e42ef4e338b1216cc6d2462b8a7e18aa718c5891bc5387e01e85df1c3e3892717cd1f0771350e02b8d429b6f040429244bf897e36da716c59f0c41384e2da8e1287df16cc1f74df79c1609b46fb4e2b84ca38126f4c5b31bd138a606f80649c4f014c18582169c4b006c0ca80669c4713541f8407580ea1492710c05107fd36b62c38dbc8c031804292473f8e7e36b42ee4e1f9b5a1cfa26fc7af00cd136e26f84da9c3b015427083fc8313011c0c44e1b8a76131a400c03d0b7e20023b7c2f10ede361a3cbc8070f2e0d423dcc5f10b01198626a87b88c4b165c2ff86610c4915fe2bf86468f7317043dc8df985de37e2400cd870cea1a7c4008774899b1ac418944c98992143c26645bd809616f23dcc7b907e1386629e81c69c2f15dc3234e158a3e1464271474d8ffe1d32709c2ef041538360178e0c8b7b16f43dc8d869c2300fc3ddc7bb00cd383e13280d49be30be426c8df90f7337c43dc4e0d88ca0f9226dc4db0a49382e2dc83ee9c131a842c04e07807e16f2400c7a10ff51f6640087d90ae51fd63ff87f49c0b01c407780d49c0700f46c3c5bf1b0d01ae2ff862480d301a4000806a9c03007c1e847bb8e7e1e843dd8d829bff17fc3234b1b83362c6a2e1c6610b86191a6fec7530eb931fe11e836c8f5f31fc3d74dfb803e12ca6fcc5c1041537de3dc8df1041116f62de84d307e137d61d9855903c537863f285de84bf37843ba425784be095c1b64df385b204f26f8c7c90ee537be28c84669bdb098423280ac9bd716142ef4de98e7e1e843dd83ee9bcf177c2c8cc6b0fbd12ce2c884b307a113ae2fb843889d313a428b84ea9aaf015c6ab4de5894a139a6f1c4b507a1000e01d81550006019a6eac2f91ba937863d087e70bb513662de84d907e1377e6de803f1bbb1f9439ec067062b1f2439e431386260d7418a47f785e2082c63c85e08e831fdc3a04ddb801a00240bc4dd9801205ea6ebc2091a16019a6eac5b5008e082a0c4c0f903120bbc10581550ee21d3e3f6874e9ba701441fd42eb83f204d4173c2eb06aa0b9a6e8c5351b9f153c2b24dcd82c6155c2734dcb824e14f42634dc993a630fe1b8837312d106060cc8195187d05f60c0801102f936163558d849b8f371c61f81911869371e0cb818b1899371607e81369b8712446d84dc18a6a1592315c013012a344a313c62b0aee189a3bdc7f10ef536fe0e380fd1a251dfe3d6877e9b7b16cc2ef4dbb845a09ca6dcc5a9040136de25c852486b301c405441e586b20d4c2a981e49b6b16a4100811d0266005404a83e89b670ea41864db18e2a15aa6d7c0fd02f536b63d087e69b5716846944da99b22178a6d3c5b5009636966c885de9b47008412581ee9b4303f409e4d9f80e203526cec0710159366e1b686838d060ad26ccc51b06d9364e08f8d92842f174410b4d978e3215aa2b6c0d5046e01c4131456b8ada14342b5481190221e7e1a887ad0f3d1ff617d880b0f1f1ff43c74d958b4a0fa429e84c10781364e29e83c09b231f7c63583ee839706bc0e54d8f8aa615926c6c0710155362e03880d29b1308dc00a4c77807e31da6c3c2f10415360e2e083ee9ae7012c1f84d5b85560db2697c0330271342e3258736990301943b4c76918ff200439c4c7b8bba082463cc64b0fbd31de1f780650f671ecc3ff873698e7160437186810a4931c61ba83bc98d71ffc3d94c698b1210641e74c4b857e162c01281f08f23) (ReplayFast.packedGroup 6 0xf3a7d8c42b1f093ebe215845f1ad13eb6196834302f93eae33285cd04ee37fa7d4c16903413e9e2e486469f4b13047c44d079a0e07ba640cc8103dd3e8e13c80d69f4306340344d91883236427cfc54d03ad3e7600480da9f3716142ee4f9999ea0ef27cbc7a507711cfe213858b0e7d3e563bd87a69d8f20fc04588608bff063c26a8ec68b8717fc2e145b98b7231da7b0c0311ec13e4e2678f8a9f230c543f28e569f1b16847c64ea38fca3a8a7c7c0331b893e3622f806a9f1700fc1f84f8985be04fa7c2c5a11f093e1e2d885de9f0b117c1f24f83807e3e060cc80669eff15ec3144f7d8c9e176a7bccf791b453dee2288421079d3de63b58315006d3dde1c883bc9eeb37840324f73811606fa7b8c12d0c370cfc0d146178c2e186c2c04f6f8b42167c2614f6d8aae1ac40ba84e69ed71b94302852480f314f403c80710a4a0d6c0e54f698a5a3b7a6aec1351ab93d9e24383d708753d960b681730029142e2a286dd035214b42854f63894a13127b0c2df1e8d3d7e1d5855702ea078a7aec43b086a17141ff4f5b8a5a198a7acc3ab02c2077a7abc55702c607827aac55702c6078a7a9c3ab02e2077a7a8c52d0cc63d3e69d855c8bcb17941f984329e9b02940e642558a3e1464273425184aa0d34128466386f6020c0df406b8cc601aa7a5c3731e353d262eb86d49e8f169c1004f458bea1b5a7a1c3b11e831aa42aa86fa9e7f049c70c4681870a1a0279ec20d06253cee3888f338c7a3cca79cc12709893cde0b381a49e6b15443868f3387621bf2798c5391a293cbe05081c69e5b1c6476943a387460e041a3871907913c761a38f1c83b315341cf869b03b13cae1be833b07913ca63188f27873e15343774f258aa2159a340c125038912be34084ae8de30df41e441d982a21bc467881d89e470cf41e44f218dba298278fc5351da53c761c083c89a73028469c4f1b845a094a78cc5510e1a159a78bc70b0c7a361278ac33f034d3c4e1098db29e230e4c3764e2d8bfe38b2787c05503493c3624685370ac93c2e31886ee9e1314642364f0788d23c162d083e69def1c5477b4f03825a131a780c53919ce0f040158093022e005277fc78f0ebd3bf629c83c09df715442b24ef98952041a77bc4970ad53bd61a383c89de712942724ef18bc611b2777c12d05c93bb624d856a9dd701546a94d278b92349a774c5531815204636e869b054e2042773c3a106620f22768c3af1da13b961cf86ed1dc733c40eb4ee18b9e0fda76fc10d03793b762a88ece9db704cc1e0481190221bc276cc69b0dd93b5e38c8ece9dab0a9c3cb4ed38a9e159a768c0cb100d3b3e29a85669d9b027c0e54ecb82861a5c1884d378a7234da764c5390395318602a83f898330e8419783c8979f021c05d81d718322ece3a38760976331845d9804b00922ec25d9cc61179e011c5d94c61807600f401f8c609d8f00f420985c100ce1ecc1f84ec59d220b043c94d3580523a4469a84b299fb013467e4ec38b82082207fc0ff05693b062c5801d0e721cdc6b3864b0e4207c46df8377045a0d4201bc067006e01a21a8c5b5007a36fc10582a7072a09cc3c283509d7f154437d4ebd80a2383226fc4df096538c600d8e250f5e38c275dc01f0fe13ae62da85de9d6f16d43c84eb5899e0fda759c7970eee094a2bfc57d0afd378e00d841f1bc53ac615f81ec9d4316a475047698ed207c2757c55719f519fe33f82b49d5b00ac260801507d2025409f4eab8fae0c8a754c02f07c539fe00c8e7e9d4f16a401a83e89cff019418a8e7e8483181c1204ea5803e019a751c64d0bc1040608084ae9c53006401c8e2885af03f416b813c9d4300d41f3473f803216bc07286530e7e019274fc4570a4909d613a8e049bc30c546f04e9d84da36fa74dc19900d136d66da80a89c9b10ac7264187830e019a6d4c5af0ca636a274cc59b08623932684c0331a1139360178e4c9d13166c7444e9780ae35d2748c2c11d213a5602a8d3e9d2716541e74e8b8b8a3a2a748c59303e1377e2ca8dde9d1f11043054e8d85560c423c9c793064516ee2dd82089a1716ec01e80e304da019468582089d1710bc6e94e89885a0f92013c027057e07c26d2c04b0b6a16242038da49d0f39ec3f04e8585560ea41884e838a1a139a740c15d020d39fe3f285e09cfb145c2b24d5d8d2613223dbce2309aa35743db4d6f9896162c6b74e7b9ace07c2722c2ef1c8939e609283850a7e0f0273bc27901a939d63938e738f1a0bea238c03d1c4911ae235851108e1383e2e0804b0c96383c1044e7181fa391c6d74dad802a05ac0684d919b5a1d0a6a6c5b31b210fb66a683ec9c4701247114e6f85560b82736c4d70d3d39ae349869107d139a626083e89a571b042b545d99a561762733c44b18d139961d6836c9417253c0a48a0a9a9b35343db4d279a4e1ae2731c3570395384e0238e129cc3172c1ff4e5f866a05f272ec5e10fbe31ac6c14e5b876639662ac8cfa9caf16242ef4e5585da390a689cd3d0fc21e423f3c5870bbd1d0e0118d128e4b1d0c3f340bf8e4a02fa729c59b07c939461c083c09c6b0e940ef4741855a041a392c7410e4937e6262851f08d1178e28c85648bc3178c2b785e09bef154c0f04d09898234226f8c55903cd2d06221807c967f2cfc5a08524862f0ea418b4ddf889a0f3a6d6cd2b1b59))) (q (ReplayFast.packedGroup 6 0x6f2865c38d0779401e1cb9006a19312946e64eff8ea606f268ec1510a960bec77f81d485930ee468e82c8a18f1a3c2c050c58a3211a2127c373049d190631f8640a187002409c50c1801e002405650bf8a9a0e7c0ea4fe1873e3f827cfc39f1f3d42f6145871ca17708ec04a8b40a173129485bc3d31a8d42d62cf862283ff04bc0ff82e6a167341437746598e621962771cf27073e153477150b18b46188a857cce10ddd1a3615586910d1a085263fc6e518fd42b625290ab8a760f4c26150a98af6188a0b8c17102d60052853c53b19f10bd61cc854d1f460bd40ea50a5805600b41734d798a7635e2851c3b3208d428600480d4848301dc1204f4d8a7e0e147a6509f86e60efa83ac3ab20e91df6349853d0ef93b2e2a6839f19e6201476547a185c2169c172477d826633e2073cbb301cd14261298eb30efa14243d08454a13b0e4c1df509ba092094a84cc04d02f1425e1d3870f1e5542562f986d8a127112c7494273873a18c41395091874a33ea670cce1101d423e68f83bca11714c4845508d8a620dd4845c10f03793c4e0b28f128c8b0e941e445cd8b9a1912830c697028641820ddc0850375422628c809300f90abe25586a30d1a0aba843c0b30d864042842c39f0a9a417c793508383c6013467d5081870604bc05181c48ec71d8c4078fa2a0ff152c1cf8ed902a2417a678c39b19e10b46168836c8f171e2c3a8507d85561aac187507b8bee08aa821c55920853ff620085de99e318c47fe8cf11e4d41e63558fcea0ef152478550758d6205d4188507382920bea837c54d15311e76155905b0f3a1b8c8374d598ab20ecc6ac50718d6e1bfa837c2ab0f3a0ea43728214a0db1a4c09682e69be302cc31c8df0a0d740fc7e443c3810a0f0a834c3751f91419e026819ea0cb17dc36c506382ce0fd427450619f46417e67881d49d973e8c76581d4a0bb143c28f846e9e13143478442398dca08e41b6505b870607f434882e29ffb15347fe50298be61b52724c15f1c91029e0539028a0b31c2c615505783fa1a4417350558e163612690cd210ec1414e0ac8ef8a0a333d40ea504f894a372a826c39b03ad06ce0d982ad1a2d40d606790349e9b04bc7a6504b81760e6c80750498ef61d5a823ccfb00e2407230ec3830c3a07f413150458ab2302a821c36d19f601dc80e5041823a04bc00a503f9a3e0efa81eccf5077d11ae1e9846aa07733d40eb50399eca078a72cc443203935666ac804f1cb1385e2ba8e169c7b3f3c3558e3c87ab0f5421d503786ca0d5c1715035819a0052819c119002940c621c845f086d1a161559030855f0abc3425031841a0c3a817c5f70da91ca6157868d0e5140b60fa82e69c771aa471d502b855a0052801c53b07a6400c26150298a7e0732813c12d1ffd40961e081cb005602b2811c1cb078200ac6ce50219a3e0d2a7fec0bb03ad07460a881d085d33ff4174501f9f322a6280ec1e319f6013406a501b99ea0ee280cc02f07d138f62ac83b31f9e078c67d86a9009a38f280bc01302fd40561e98466a0273f3c7d380b2a02315641d986fe8c8319042c042cd859a098a7f5c53d1fd53a3e11c8e8ea01f152c0eb500d8ea63f22805c63f1d1d40260a181a089b30e1426c500782a240162a581d4a007147c2335001825a13227ffc3d3099108562c086af042a0c3a7fec36504c53fee16882628d5f1a9435785809f8b0e141e04bcf87362f3a756c5a51d5936d601a8db48e471b743914fbd880e3f127cdc40d1f791db620f876c9f0716d47cd4079835e01e27c0c03d1f013de62098f829e7300847bc4e31883a38c26d4c40d1b5138ce2038e328c57002c3154f0b873a3c2a772c5871f0d0b162c982c49dbf129479c4eb18a9a3b9274ec3791dbd00de00c803688e310a42384e77804a3ac26f6c0f31ced377e01e8e9c8dbf00846ef41ad805e37b207dc1ad01f519e636f86789fcf0dec7b94fa38a9a3f9a76cc3991db109d602782749db703cc7d14e9380523a4a761c04b1d8537ee20f8dfa9d9b0e1c76644d98a7a3b6a024c04909b13fe61d288069cd30e040e44e398b4a39a26dcc0351b711f161d387c51c721bea7fac39f19e620147fa4ff7874a3d527fac54d1fce075434b814309cd3fce29584790ab93dce2998f729fe314cc7178f729fdf154c2b34fed8a660ef468f8f729fd70f040e580711a953fa609881cc9fcf0e7c3764db3841a36ca76cc5491db13f962a883ad0df53f8e29b848b0ac53f862a68cf3100a075417986ec9f9314cc7e44f01870e3c027efc09f0d013f760508f3e9fb7052466e4fd98d560c427ebc63d1fab1c2c0594fd383ae2ecc0754fd18a96052c0ea45c78b8e1bb27e7c55907661bea781c6931e053f3635486d29f9714fc0e54fc9810a06fa7e3c3b10c7a1be2704c6a71c1137c61d9855901661bec31d8e0888c70ecc6f8445b88b6118c2924fc5803e16243f885b30b1236f400f87e10fbe34f463583d109e23e2a7e1c01d0b161fc26dfc03d1b7d39a60198e689f8300a42ca83d09f7f172c32142c5858a07c27dec04b1b513eee00483fa9f730f4c21d4f8585de390a415c45f0c41036e02680da8fb7012c3ed41ef805216540f7473d88623e12013c02703261cf43b5476d832a1db2013c595004d204e4098817021e20aa409c1130222204a7dbc7371f6b31ac7114fb38b12) (q (ReplayFast.packedGroup 6 0xd8c18685d50cc20bbc5558b0d161610546a68b168cc316b4105864b0fbe1dc43eb8575044e1b945c08b170cc2099413f828b0c462e348df8abf15862b046c0c5851ef92e362d68b8d157e37ac5604b8d8aea16b40c687f3171a0c8a5c0c5ad16ee2dec8de8d810fce2e0435d8b7ca37b10a455b46618b5a082c32587df0ee60c543b887d70aea089c58b86610c9a0a5c8de91bf08222afa8dfc18d082a0c8c1f782b71b7146f62f08abf031a0c8c0338b8d856e005c1004b1795562c3458884151b021f9c58b86bb162519865c684010cc12e364d091bd15862e3420a89fca37b1b845118631143d46ee5a48b0716ba1f245b351b9a3722ad42098b68a373101420f8ab6a36f173c27086b8a36b1b9437185a90b0146ce2d985b516990fbe5bb8b6d08122afa022c04507dd46c62d29198a03b405c80e51af82723cac09f51ad8e0e3c428d5c8770c2621928d4c589080e36f263dc5b518f5469e3188722a34b0e442a38a46a347154c1d281e29a2f0e0c68b82390c8d468637186e50b01467e00e80649ae717046b941f3805207ca528d03f19bd218e29b8ed2901f203c788485d8a2e158a23aca5110ba11d44314a51890211ec52845c78a8a171a8cec53b0985216623f848310b133666368cd90582332a861c01121850f261be916b0791466e29a84c30a2e159a8ccc53519f10ba61c181f505d10b361c18365059942561a3871721293dbe0058009223918067b786210dca180286ec2a721b9435686a834aa32f0ebc2ac8e5b232b078c0ac9034a32717141fb51918a5a20ba8c7c379037941f6196907c837714cc0dd5187869241927bcc01d1ef118ae0d7862aa0a70dd48c341d1872e0742408c333102119161c08644a017046c829423d847a402a162c02505893da61bc8f689ce301347384dad809a36b27f8c37b1fe146361cc8998a3070dd48c149a387260e3c1c689a2a3173424170518986f606fa8c3c37b12f141b61a1906ca30b003c00480b0a307423c0df42ad82320ab28c0c5450a8e150c4ae517f8b4a0fa28bec3911fa131c61c88c70a09b02ec826517b80aa0ff28bcc00f001202a23adc75b0ab945de2e98580a2eb29042768a44a2e7256c8b8c4ed12ad2fbe01783e48c1711945f7423f847e182a8b7c545148d45b61ba8a46a25b38740f0480fa25a203a2e3c5c70ab945ae1ae835305c545a609281a6815b004c00680aca2cf11445fd516580ee0db28b1c52d11fd458626084689fdb0dec7f6515fa0820f028aec5450ab9456e1ba81bea14b42946ce42ad895a0ab28acc5d30c2d455e6b483e10f2a169417351558b32167417151538b360f9a8a8c5291481453e1b98926a29b453446384f5151d453627d88c989da23228a5c4fb1525452619f8d0c919f021446751478a8e1cd40e94e81813a0052156c2ad1d013dfe2ba8f7ea28b0e441df51438a5a14ac48251418a562192068c00b0012034289fd011076638740f1513d8a5a14a448a513b86a61bfa819c02b206540663a98fe697df168480c4ba386ea0dcc4714b9b97462e6c5fd80df17812e6e07080e317351d6e3ad81d4974730845f780e517452346043808311a1399637082ab1cc944e60238f84a26f0c640d25135810a236a899c52b129544c62958a30a25f0e140d7902b06d944b63df855c9f9702847e5512b88f625fa894c547072215743ad81d6a24f3e640eb51258a5614a4536512386e6210280bc00f202d142611685089d9b14f476651218022002409f50c78d16431a88fcfe71a3e427a78dc08b0c263c6a32cc659101944766a481a685971a1c165511b854e43f288cc16504260c4a88bc12703991d7e1cb875e9dbf14f476f4027803e009a88ac53d039544466dc82010b46119a84cd1112131366e1208d9aa217028c09181c4860f0c1c88550a180164282889c00b0012034a888c01300220342887c5a50d29443621b849ea217040c3414d1d854e0e5c68e510986920692880c59f0d293bbe29f8123220120460ad88109a0b341476c47fd8d263bba138c22d04e11bc60a887fc86730ce437850398aae40e2053c387014d3fa629e838701463fa277ac3a51de9441e05d8fd2a20b0dfc77351038aae3792839c68720e5440605281c6a0e71a5c3674c738b9e31ca72cc5191cb111de23b80ec8ebf1d7c3c79072a1ff1d7487ec22d06ee1c9a839c2a7063a41ca6d9c3351b650b2e08482caa1f70c7416550f98c921752830c3a9041a0e7c2a68db320c20c3a87bc381074a43d61a283c8a0430c848108e9ca1d70c6c80d446d8a7611bc875846ca1e714140de427b84f60db2878c01300220352877c6a91bc943b635586fea1d70f4c24f50e9863a0bea76ac3951da91d563aa8e9ca1cf00ac09b50e585660c3a859c3932165438e26284c70d1e0f92835c49f195102ae009800d0155055e2fb8fb882a70dd4835400582ae00140a942c9854e0c6c16450e18642423c74e50df8d621b5a86ec14d0ff9436e1588310a1ab43543d147338e660d2a838c335061d412605982791cb53dce1d690709e373c6c8248f72a1b3083418b50d78e1641e2408c2b11b650ad613c82a484f712a425382b4848309ec1204271872a18c42a488108407080c13847fd87321a6c3fe8ed8a1ab33cc7cf446b890e11aa869d0b70a3e2bfa868c68f0d161902867c68f0db143361bc85310226) (ReplayFast.packedGroup 6 0x3d845ab4035882a00fc01a8aef0036389419182f3862a3a8c26f40358332105401f83eb236a175c01a84390f76105400d82f315ea34642de8af915fa16142e48f9b15f500d60cc8415236a00d4186801b05e603d412d84610b7a367457e8adb0b921f6c57d43cb882a00fc1f591b50b5a16a401a85d70dc60fa475086950872121c15b81f505be118422f848905e60c8c0cc80670fe61cec13287d7064f0c9c152432396a606642c287f0861b105470842f38032006c56542ef83ee2c7c55891b5082216f456385c91586164472e425f806a3e920fbd1b50b52175c58f86e50a460dac28d83630a260d9c0fb8ab1156e31cc2e5830f158e2b0c178859104be3d2450691b50b5a0a5c3368db91ec22b0415b8aa91b02065c75587e284bf146c2d485130dca148c1b58c730dad07de8da8b1f03ee097c1778b4d16f200f412e84df1efe19bc2328b7515a2109c0728e7e85df097c58f85d703ee16a4372852306d6146c2898c7305de1cbc26f42ef96a61754659425f963e07dc00182ef236a172c28d85a90a261b94291836b18e601542c285ad05e6097c58e42f38b0a46d42d68b59172e00f421481991bd631ec3f2826d062a2ba4238803700d22bf41798ad885df161458f81f7236a16b40018b4d04be2dfc2e48b7b05de1f7c3f2864b062a377c570804d08520664238803700d22bcc56882f381ba096c0388db485df46d42d6858504be2dfc2e48d8116f5097e12f8e0283ef46d432684df03ee2d345bc803d0b0a193c5bd85c905de2dfa0fbd1b50b521b94291836b0a36144c63985cb03ee2e5c3278cb283ef46d42e581f717262d542c2803d05df10a43ee41f78b520f2c327865305e62e1c7018e4d0ee62b5418a8019030f10a47c04049803203940324003844e000c5598b4916be2c1c01e85b500922d9c0c381f716b6395c3f28315031e0fc20fbcab3044e2d7c0c3803d0dca148c1b5851b0a2616a46398b5d1a9a146c28986e50a460dac2d48c7316ba2acc1138b5f030e16d43e98b6503ee09746f58b6083ef146c28986e50a460dac2d48c7316ba3d845788189803617fa0c3c421082a2d6c5ae85cf236901260018ab3169200f4583822716be37543b9864b062a1f7c02484291dca2d947b08af10036061a024c22700062d7c5a48b071baa192c3ef85b515660a5c12e8b61009210545ae85a31b022d8a024c58516922c1c6ea864b0fbe1a5c2da91bb0bba168c3278b62802f00642c28f7a800b11441e74003844e1b9437182ef0d2e0c340018b51161a00f417885bf1c0606343b887730e9e0c5400b8b6d003e019c20083ef0ede0adc024818903ee00142c041899e8e08045c785751d6a1f42024c00900622bdc7208188802f089c5a88e030ee60c543b8874f031a0bc434b91b5000a36e415b876e800b089c5a8803d0dc20a5c12d827f052a2b4c00c803700c2100406f8ae321f2035c02881cf07f2133c002400385de0c3400b804909be0c8c5a985850c9e10a40014323809216c41868e030c961f7c6c084df165901262d8830d0c9a0a5c02485e10bb6109c21084150ae2161417982f11c061dc43cc869d0dd20c8c5b5867316e50c8e6dc82b703321dba179cb4f16962d347d78b5280931f7c3f187e50c961f5c18a8e03160a00ec179818d06460fc415b8db91695005e17785b1061a1a5c1138049002e0a5c3308b0516aa00ec0c686690cce19945a78b53084e16142ee86d10fca3d8418a8aef0036019a330c0490bab00f421487f6802f012426f85d50b0a2c3c00b8b528bab16c42ed87df0c96000c701879116a9000e2d885db000600f43ee40038fca0c543ef874d160a0bcc0c684d7000501262d8864d09be17545a98b0516aa16143c885df0fbe31ac02486608f231054330c5a31699175632684df0b6200f46c3864b0fbe005c5888b0f1bd610542d18b0a89bf1b9426f4017807a361c32587df0ee60c542d8818d0ede0adc21487dd00ce00dc6f58583002e080412e825b15a9168e37286e11f7d0c361138abf15622aac18685a30b222b0c2e58ab708221f222d1cdd50c961f7c3b8879905e216d42ed85711cd91646372864d0c9e2b0426fc25d21610c366ea864b0fbe16d437286e30dc246d455a85890bb619342c085a31582193c3218ac285df089c177830d157e2ac45558ac70b6a384c2e7864b236a1f7c3c88ab4861b1b94291836b0a36144c1868b51160a2d6401d818d0b9e31cc8da85a716962d5c2c883f0861b00f418685ad0b9e2e4458a8e13031a1dcc32583150fbe10a433043f188423a92186c03d0dca1b8c8da85810b06169c18684df0b6a00f47c285df16122c4c1f887e089bf0c345868b6d171e063400f84de8b231ce41f8cd3d1bf50c36214841f16d90bbe113836706c60c342ea91b523722ec41f882ef157e2ac47228ab485df0fc41778b1687e31b8c3708b0d162a2c2c58491b30d72133c1f8859123510bbe177818d17021f1c7098b7697031b8c37087710ee61d3c18a800300ce133c00f86b916e12c5e5a88b05169a2d2c0c685891d7517565d882270b5a17545a88ab1160a2d3420a8fb7031a105401b8067159e006c12d8aef1ec22d5c3f38fb50fbd17562d68bb1044e17542e48b91158e2c545bf84151c2606343b9864b062a1f7c330c03700ce1f9c56c801b1732096c7b08afc8bab16b45d8822706ce)))) (q (q (ReplayFast.packedGroup 6 0x740f8872100ce0a9c87e878d031e0bea102cabf043e01a458e8b5304662afc10f8b1d0b6a359c10287d8846701a402386e10d322982102cb3b043e12cc0348abf00862c743708a610b6a000c36d85df0fbe1f9432583151b7e18cc1198b8916862a8400e81f10e42168c1bb8350808f010c55f80691676087c2598003008e2d0c5aa858b007a390a023c043157e01a459d8003040e00f410280470d862d1a103c21f163908162d78003007a082c32587df1dca011c3648b44808f162c7214043957e01a459d821f09660c6400186db15762ac45618aaf153e0f1c2da86530b1616347cd87e10fbe2adc69e8d670c9635b40218aa704da01fc03880ef1692000402381f10e422aac1bb82431c3a2b1c102820704ce0bdc13282a50cda2b048498dad005e2ad217bc6db0dc227fc4f886eb0c660eec3ec87a30cee1e5a102c377040a0bdc15385fd079618da2fec5fd0bf63aca5a4c003155e16d42c687e11ace09b4028858b1c5631ea136c003155e1b942918513154a00846d187211582090c3368b490c45010e136804318f52afe5ac8b2880d32d640348b85084a2afa333d0fd0f4912ce28d85130dc20f1c33384b296bf000c2c58587168901a621480688833106452c4b1980062c625adc071005633f25acc6cd167526e654189b90c6229fa4d6c30b13592d5e2698de696a71f8475c4b5187220dd42968b4fa07e06fa568c32115a12d3625284c29697120c5234b498c4e16842344b1781223a0258ac0991a212c4e0068dd896230dc4588474d99e6201466e874d23592c4619083bc961f0cb47654b0d8d622b3a585c55708992c262a886f68b7b0dd42de4b078a26146c2b44b058e06469a57cc70315f12bee2a28f0a95f30e748d34af798fa32dc1368c288dd315143744af5873e3f42578c7170be61b5a37cc3a70df12bbe80d917c8b93331c65f84071985113606585c8889711342258bfc95d30e4484f4ae38f121272570c38f077d2b76645916719452b6e1bd8f1a95b334840eb4ad7992a13546294ad587220dd41df4ad38196396a568d17d19ea3dda567c3351e792b2e2968375234921661d38aca88eb11d423c885895971c3c78e4a57a0321f323fbc3b31e811f8e1cd91068fbb0eac0b08e8c8fb71a4c80047d19bfa43323e4c53f014207323e3c5f7086d1eee1d98f548f6f14fc797479985560eb47ec440988122f0a3c8cd1f03791dce1d28f228ee30d04816475b8cd202ca3a6c1430d2e13a225acc93096a3122397c3ad20f91ba623d855c8d7315148d6469d8d2a1b62332c3a51d5d19862a986298a72159a2edc6bb016517661d78f548bab14341e045cd8a8e0e5c3ad45c9875e33ea228c451165516f61c983bc886717dc219444f889e323a2d4c74308321762030c0df00c1168e01c80e3084e01920c6c03b0319167601f801d190116362c585dc831b00740c68066800b163400245918b22314426b8c9c8b2313542698c5c8ae30cdc0d044df89be32842088c9489bf108c2058c9687a300a41e844c1865a35f2259c5650e390fbe01e8c7a87d709946df40239a2612ca002c02300090f3e0c887b6864719a41914193807e006c0c9806687971a643ec43238dca1b8413b85cc861b2dc4659845115b10c2e52d863114ad0bce37286e10b9619a432142d7807606341f841f98dca1b8c8bb40038432000a0fbc6e30dc2174418586b8806300c416b406988462aea001c225000500d62c484211c01005e7b086d48007005c0018b28802f16742f491a080072c7c001836306ce00d400b8ab1156a16d42c48da5156e01a40008043154e0c941878ac705e207dc75c85db0802164475e8ac283ef2b1c2c485b50dc61f843ef8d3d0c961fd4103826503ee133c34f8675083a38dc56283d11552169c18641f780aa16241ad851307fe172c561859103ee2aec0798c611c0a072c06a84011e92002c009901707a2069c2588f8883ef36446348aa5089200b6016825b030f03bc6ce40699b4a2adc2da86e30dc23adc3ef864b1b0e082c56382ed236d005e01a8017007e38cc5904017806a2c7c0018017169600f40348e030c961f7c21485b50fee37ac32684df16dd01a65b486e30dc22dc40fb84e10b9e38742c186b90802395200bcb1f00061624210801703f201a469e87e10bbe3ae48d9832516b101a658f8017084216240c383150fca3ae403442ef83320fc20c3c01f163e005c0c3806883f310842c485b10bbe1f843ef8d3d0c96380c034cdfb16ad005e2108589003e1b9437185a705de16c42ef87e10fbe1f9469e864b062a38041e78e030962112434a81f903ea0b7c3148aef16a6064c00b806700d22b3c01c80dd1b3a2b72177c5a70842162437285230dc60dac28d851305e6160463985ad0bbe1f843f28d3d062a3804177830d89620b7c34a42f38842162400f8b4d1d721f9418a818685df2d6457e803d03260fc20fbc6e50a460dac28d851316e231cc5b44035963e07dc17783cb006a1054186832300320fac2c28587172a0bcc7c043eb803206643f843cb806a13041e54323864646d42c2858715ae2e5412d84651efd0c8e58f81f705de00d418684151b4d0c3620a803f236a06641868019159e096c6dc8f6116ae161c3e987df0fca31ac18a8e0700d22d6406e85c916aa382c6d48add169e1184852430d83320c8c3f8825d0b0e) (q (ReplayFast.packedGroup 6 0x3ce439b8cb31c1e002c39e42499792092420780dd01de01a42dc8bff0e7232dc6b382790b86368c659432797920074026805118ba17fc64e4249979210940728caf179208a46438199003a00f403387390e6e359c6358e91197609246238d09085a0b166c18c9c849303946578229190e2f2400e803d0332019c39d87d70e72359c15f8e7703e2090c2b7858f0fe632cc132866b064d06b65e4801d007a0664033873718d6133c6b98d75193903965e480e517fe03bc03881ad196619542c580b516622cd400e84271f060fbc3f087df04ca359c325872103e2092412283511f3632740288d9e81cb02d45988b35179200f421380e50e7e0b125becd1919651a965ad8c46862306540c78c4716b63172159c6a505660c425bdc5f1219d17460f081df0a1a174201dc03b031e37747c3417f801a00240bf4b798e16415419b86ab0c7218ec86386d296ef0dd43d187a519e61d4c66e818b03790b261b882c88d1b0cb43464b3b8a762cea259c53f09652b461b88ad08ee70df43b9431d863a43725bac547179d2d0e29a8b42969b1c0c57d4abf866e2afa35ac5570d691e6629a8b4c83370cb43cc4031833600c2022c40d008907ce2ca81f28b3f1c342cf4b738c323a3a10ac3a9042909c61bb827085930e34164468d87521a325b8c38522bd1e76196879c96db156489f47fd86861ff25b5c70b1be11bee2aa86b30df5029e09380a696d30e9c3878f4096cf411c79f46f1854e1bc25b2c39121d6401a5b1c3750722151c56583bf01c240ea5b0c37514a12d761c98b5c96bf0de47e44b5d8e0e45ba5acc5510df90f0e1e19068960b120c58246598cb23c9a342c3290d092d5e2468af296ab042477f4b538aa23cea5a4c7151fc52d1e3a98f68968b0dd4847908c9687153c2b14b3f8a8a1bba59ec54720992cee2439014963b0d148324b0388b2149257ec0d317352bce29b8ef095db0d240d34ad38e1a1fda563c335205d2b1624285629587050c85f4abf82d21332393c7271f2d2aee1bc90e0956f15548774ab5890a15aa559c4851c9d1e4e15f8c4b032e1e4a558c191175d2abe15390e895570c6c68e4aa9a06a396a553c85b1547120423f886c954346ac4204a9f9182120c4104a5d9f3207523edc7db1ad241b24e5c00f0012272a510c38f223d27fe1c8903d209927c61d78806933f0e4c1c78a2115a6267a4eec52b08f646924edc3af0196077a4ecc70d0cd9272e2a98e49018e07823fac3810a723b243fa83c0905733ec8418fea8d6b12b40b684e68d671ad435985808feb468c5ad8ff88fb3020c84d8f5a8f731c1c58847af86ea1e442de478d898e3e3c26146f782861bae6798cdc8dbf155437b46db8aa6201c67e81e28cdb14e47924637803a00f4683820a8bfb3a4433a87670fea1a7a2fdc5510c9117a6358816909d1177667d85d186a6072a2d0c57b065a0aac2be85750429167e3558fe48ad300942ee8d610fc2044473d450180a20fe2071cca71852038c5e444b387ae029423443ed8a9e392a1e8c537091a15a21e5c15b02ca2c5a1ddc41b21250bee2da803d0b16007417d820b0776019c18e8e871d710eee2c58de085f716d42c58c78830f09840c342f787f615ec22342e19ac6002474442c5807a3b0403442678aaa1aa437b421181c631da103c32d1aed08161028bbf080a2ef2102c41f08263222021c287217900a61628d5700520bdc16282070bae010c00186e50a461b8c28d85130a42081459f85b30422099c15b82e10ba216042c18dbd0fbe31ac7c58aae85c3148429180030a36144c59f8211167a1b8c36a85a51a121a5457684b1032e0fb42804267858a081429085230006146c2898b3f0422010c103802905ee175c1ad836704ce1a5c27189d923161b52133c2c5040a148429180030a36144c59f8211040e0bdc37286e3168e17442c085831bcd084600184cf09a613545a381f7160508160218207058a00a417b80030dca1b8c1ad851b0dc20d9c290858b04ce1694684858105c216b42e885df09c61f846b3820513ba27640f88211004a272c34d8afc840b081c2c58043058a0bdc37186e50052099c2d285811a1217441028b5716ba0afc5794205840a2d9a133c043040e162c17b82fb04ce36f43f28315163e0b047bc8ac485f7000c1b3835b00860b8c17b89da80530bdc103804316760bec58c8b2100522d747de8ab28053162c69a83cb1f7a2df41dd80290b161b8c69e8d6707a23a4c0f781f109620adc34a859f16f2399c3098b750ce6297a1e5c51b0a422adc56286bb09c62b1c2698a5c87771f847c386bb16fd0bee6ab82c485ef081c16284290822355c55b42c5840e175c0218003045509b618d90ca84cf2df41608b5c846727844b4861313d9081e59486e30dca17a43dc420580062d1c15f8afc80931b7c3d780488087010c55f4069807a467a023c5b11c6d010e59d80431632011c1e386730d921b0c1038069085216d459d86730dca2b1456386750822107455b8ab505e62b0c1028d670fc2360456085a1105508162da82c5155200cc7d88ac10bf633bc6c040698b6a177c3f087df0fca359c3258315155a00f400e8dbf233e1c8413280dd1aa9010e59d8abf0086011e3648b5e8087010c59d821f00d22afc0238b1d007a0c6400186db040a3ae43f087df0fca359c32583151b7e0e543618b471546) (ReplayFast.packedGroup 6 0x32445e4801f0fc234f47d9844901ea126c5e48063193a0094657801b192200145ff87e5062a018402283f106221f7c32586691aae013a002c025195e006c6488bc9003e1f8469e8fb308921f9418a8063193a00143a18e291966329c6148dd30ba631f401e806501ba35c2031c01b19222f240128fbd195d01865e48025195e006c648806100c63ef464e406180c2329c00d8c911792007c0128caf0e720c5469e87e51f661d0c73385e108922ffc659864d04c2189a031c061194e321c00d8c911792007c0128caf0b12168c16b8c2918ba3af465b85af0ca6177c2d487e117fe34f46f186a480c3321c00d8c911792007c0128caf00921f843f28d3d1f66112418a806117fe018c614803905dd018e078849b09321c5436b4061979201243f28315033200da024c01b1922009465785891b7a177c64e8025195e16d40c44045807a06b2018c025195e006c7198c90804b2f240228025044e31ba013c04d00c64262012c22118fa00f400d8c91003e16540128027188e00c439c87371a7a359c63581ef03e23a4412182b9057a012465380611d160b12030ccbb0b32090c00d8c911d2611247e08c6b0c96088463e859516622cd4614804f00d632cc00282450c1e2ffc07a90c11ac632742e08ec31ae6340c13584a10f3e19e2027cc7d196e2bdc2dd4049803632447498449044231f401e801f00920eec5ff8cb3005618940c38cb71a1630a2018c22118fa006c6488025003e3e02012c01b083e324200dcbc9003631bc0188227195d006e0188caf004a32742168e9718fa3a5462e818f00360c9c69f401b803600c46578025193a3a5c2168d09197600740278ca700c208a41608c86809f006c0188caf004a327474b8c7d007a10b46848cbb003a109403387391ace3a44022c229190d00960128c7d006208846574025803600c46578413008a00742cd803316662cdc2ff85c118ba00946538e9908621cf422b8bff07ce32cc25f858f1b46092c79c87670c6e16740c2864b05da037406f8ec3185209940ee9098804b00740188025195d011600e801b006232bc2cd80331d120f9464e8431194e011463e80258b8200941248c28808b006c0188caf00663a2464e8e39197601141118c86808b164c00e8f7905821da2018c01b032610040188c7d031a32742d980451c7232ec0278c6f1f861f4c0cc818f0fbe321c62e8c6b00a60c047c98b1a809f01140c9803118fa063464e85b30802082410d8ea700a6321c25883cf18b901160188c7d031a32740c9840100d2329c0728c6f0412086c0278053190e30a40718c5d008a1ecc7d040e5806231f40c68c9d0b6600740128c29009e0822034c1930802006c230845f17fe32cc0348c6f1e7206140c7825f18b901a622e846103260f4c0188c7d003600cc104821b0022014c0d287ed027100c60c98401003616d410880690e721cdc6b38c6b043a0f4c072842b08c2117c64e8bff1966388c6d18c5d006231ba072c21103b6329c10e80690e6e192c6df8265062a1f9439c8d67042216d40c98401003a1c842c680e50486193432b8655197a32cc1e3846501ee0a9210ec069062a1f940c98401003638e465d85871d7101a601e81930802006c10e8c6f003a01a4033818504ba10ac64e818f18ba097c71c8cbb1a9a1f4a12fc0fd00660f4c230845d0fda307212ecca701ca038a10ec2250423064c200801b190e0bec637821d04222ffc12d8db91ec232ec2c3913918ba2d6c12e846101ea3a9c26c80ae84bb10040718e9a843b16d40c9840100361cdc18a864b0fca384c3f38c5d197603f471c8f610f12097a108c01908023e020c6c057031908260c68c9d042206647e1821918dd06360c98401003610ac6538209196e16bc329821918de00742c687e5062a168c614821f190e06640c6803718ba2d6c5ff42098422064c2158ca70802006c0cc821904ee31bc6a0858b003a0bb47628cbb1f5632cc32a8f390bc22ffc3f087e51ace0c540f8818d056e317407e8eac8327064c18c85d70036342436a4193990e076c64381ad0326006c6848cbb0b0e2cc459a85b51792007401e8eb91c861f843ef87e51ace192c18a872103e2082403382bb05860e54116818f1ce9064e2148bc88037064c64381db003632bc0c98c8703da2f242148c470b16087470f8c7c843b064c108c21f190d07b62da81ad843e31f20c9c193193a006c6578bc90852311c0d68c6f05f635bc3c98c7d0b5e0bb465b82771a8106b600d8caf1792064c64e8429188e086463e85b508e20c543f28deb0bc232cc326825d1f5e329c3298dab196d064e6238bc9003632bc214803f035a321c6f48192835b006c6578c47179206b40edc22518dd06b60ca8fc28313355c63e406381aa076c8b24025881e084200dcbc9004a30a462380390036065411482270442321c0d38c6f057e018465380e3084a018c0c48739193a359c21681f1103a163c5be80f680c331f461480391d322ffc03087390e6e359c32581ed03e2368c121856f196608247c68af6831300e4031873718d6360c0d64025988e00940268051009e31745e48c9d031231f2012cd75193a00946378bc9043a31f462381950036104c7084025988e00940d6c22118f900965e48025193a10b46bd8e8b194e08a46438425035900965e480250492329c0798e9917fe0654209803d00ce))) (q (q (ReplayFast.packedGroup 6 0x283a3f3c4fb116d1f961af90831b1105b62ab83af19f6078c0b690348fbf076c51684fb114d1f5e23d8a2a8f871e2430d863b1282252c23d852b12ca2d741b889328f6f129429d8f028e6b005483186c30e691ece31e8e3a8f3f057400a47938e0625823bfc3f50869186e840861a8e9f36241b647359e6e005230dc125055a1a04049801502ce186a396c8790e0621da395cb4d118101d61c3853d032601d41e04725812601f428881928d13024c5b8463b82c64422317c5470e6a2cf2308c0d71841177e008800902790636704863b031915ce59e80bb01cd09162358b3b01c645e412241eb86ea2d3a08ac37107260efc3d188051f4633cc85f87a50f0e045434481eb05910b1e0518014822b201479385b70d32053c1638573022a1cb217ac61103d60942163c377100a3c9c2db8cf30d323f8417a814f058e05560f481eb0e55001e0aa874f000d0306060862f0e4a177a283c6a10c81094e1b984830a56021c30987931fe6141c22a87c30f561dfc129479386e61f343ea87790f56094e129834f213d094e043861304a51e2e1968e84846b0ebc11a83870e7e00b422f90351c92422467d402d82b2045c01647698e2e3c723afc52b14e11d2e1bc81be84f714dc2af8485061101de03b827b0a491d0e09581a08e8305843558ace8e7f0e1c885472b8e561d2a39ec547129d1cee6fe8f5a8e730e4c1c8895c8df30e4437c42cd859a345a0b8c38702e101860308adc88ef017c23b4737831e317a393cea90f2a1ffa389d03521751c462fa8d7c8dfb0e4c67146fb863e407a37cc38d126d1ace5b18b508d4b0e9c3878f228cdb1c4c33646a3875e46544f841718a723b241e0802b075605c403888068cd71d7c54c46658686415a32bc39319da3c2a32ac38f148d192e06b8c2a8c8f0e7c36e81ab19e6201417a879686530aac19490608c6f295c7f946258e323b9a307c3d71eb9174629d8b1707be37e22e7c5cf0ba117fe0a18ab68bc316941f045d58d2642b22e8c3ff064a014423145c386861a4c2ddc5f50db1167635686a30b0108a60b18ab683870e3c0a94131874a155c2ce866480eb070c098807516b63fac02882288b731a4c81341ef87a607ba2d9c6b30df61b7c1d885cb0c8d029604a80a5002916b60e483531ea90aee29e81731eca352c15d43bb8776138a2d4c02f1b2915a60e48f3f06aa0d4c04c808d0ad1109e3db80a10a7e3bbc08b84268b4704941568681162a059c0cf40758aae129429e81af03c233ec2ee8f6506c601d22cecb5b03c516660b181250c351636256816d023a1d022c3c63b04cd15be0ce815b02ca2c522b4d00b08e239240ef44a188e21742213c1cb06a611c40ef85dd02be109c7244471818e391a232c12703923bbc79f8355012a402c724801506a6419c0ef445f875e40d40ef444f818e3d4a225c3511cb5109e28c806286a3031c1a843f187020e9441543ef8e2e1dca1f5c70707790f3e2468d8e807710a401d43bb9cb63af45b643518186352c3db43278a9e379218acd49002a0f7c26240f19dde03c2188c4d71f450c260148524860b0fdc1fc857500120f92180c3e50f310bee388866c85df173c6e942d78936393a162cdcd09ca1ab46e942c38e1a02ca15ec31f16890aee1ed8f6284eb0aac83a4273821201fc869426b8926200212fc5390ac9097629b8ac4849714dc6a842498212068a122c4431a9108a62ab8ef2844726ec05d8950843b0be431b41e7a06a079a10dc3930dba08b41b987268433115c6db8d648423076c105cd3b16bd082674e878b155d07be2f984870875018e58a8e6300f90186030806282e3154c0b881e283db05847ac819d0186031c6a441db8a561ba20d6c37316b904de00a8137027a024c88a4193870e072a0c6c70f0df106263868b08830f120c7a84111830e044443f811311650446086811111f9061e475889b021e275a078c5370aca14647ee80a11e0e2d5a072c12d01c72cec28f90b6817f0dc45ae40798d524042037c5391b9d01ae1c28fca80d308b4139406786e22d92032c3610a3a1bf2031c44b17f1018656e844b089d013e2a78b4880930e74582404587622d6201fd0c7006100f66a48d52806f29d47e4891c806314f46a58cf8804b0c24182836c8037010403780be800b0094657801b19221074012801b000a10ec5e48037193a00fc0184037803632445e4801f004a32bc01b85ad0b6a16bc0f68c7d196e321c13b80571f5606646a083ff043232cc7af8c6f1db630a401c83f10e720c5469e8d670fca3ecc0f786130bc100de00d8c91004a32bc2c48c79004a32bc00d8c911792007c0118cbb007a30a407980510092013c5ff8037030a06640c78195190e3174623804505b2087c07e8c7d1b7e082c13282ed01aa035c58d800b03ba137409e80791b89013e5e48025195e09d470283eb18f9012600d8c91004a3e44657403d804a32bc00d8c911792007c0118cbb0b1200f401a84b11bc22f240128caf0036324401c8e31188e38a41f88bff030a06640c7802b190e37cc62e403d804a32bc00d8c910b1234b2016c5d503c500160248063193a018400d8c911792007c0128caf0fc21f9469e83151f6611240028bff007a329c73385a3196630a475e8cb70b5e194c00d8c91004a32bc2c48045005a061c1f88c6f005615a4623403d800a2ffc0128caf0036) (ReplayFast.packedGroup 6 0x431a194c0470652126648684158d66254a194c9e700ae07cc29683290a8a08442ae87cd0ea6337c866810914f642e453343298a5a0ca454682292042230a194ca8d0a5a0dc453d811314a240841c6838f1186283c3a089bc83e7011c486405790de12ac0f9855b008e015c01e8a3b082a098454685450aba1f2c6798499167a0ca224cc5450aba1f543d587cd0ea6251446b84ff19be16f4446810912660c6418d8fa91271116e29688f8882b14b44864261894a15543548ab70e161b7c68d84e2807b1294014849f19522c9438e85550d522adc2718e9500aa328470683fb1c763dcc65286ff0aea15ec06b835f1842088c3278ca30c42098429d8b4108b600f46fc41f3808e015c0f98499082907ce0f98a288ce702ec4d2466989ce138c0b38e0c8bdf110c7b285a98b52440a02bc29700ad16a635687de8b2b19cc3ad44b58a8a203a255c48114b1126627c8a7a87771c2c3fb42c582c6155c1624057823e156c24f855700ae0eec65441f389f2290202bc11f0ab6127c02380570e3a32a208fcaa3023d015e3dd81f30276015a23ac6950d9d118e23d862e83872474359894d038624ba219c37516b910564a286b311fd10260b18dcd13761b54255910f08cd0eee252871d05f31aa41dd42cf859e0be4203840885f3325c2108bbe859f322464684151779095e354871c82231aa423140978f86025c00a40579882015c0884237902620c4411810d109507ce240811f8906297a02bc4f909fe231a023c38700ae047c023853d1fd2049c0e68093058e2ada081c86d01b311e44304047823e015c35487bb0aaa011c831810302ba1cfc06c4047808e293a08fc057023e07ca10ec5810bd61a4436741f3808e28b209bc04d1aa5011e02b8387008e14f47f48ab7023e049c16380930399047e55b86a90aaa129427180550a7a1df47f483870326047c09b4193870e0f020b9c49d11fa32a2023c0570d520e1c023819302ce05ca0c9c0570d52011c2748103001207cc6ab89bb0ab6090c11b8789000a064c3cf83e304b6314c63a8bc1191631b42df8595043908de3c4849883e7015c354838720c6040c0b9c15d00ea07140ae87bb0aaa048c06cc2c71b121c9406b827901b1040e35485551376139c25689d6808f015c35483870ab605cc3c480470f3e126408181f3038a31047548c8b0eda2f020f9c7890aaa1e5464581f300aa38347b98d5283e72f04002824309c6325428787231c0e064c15b87b51ace07cc55741038d5200143c485551376139c2748c5303261c8c6ab8ea9033631d464582f91782063c20f88a2808f1e2402b86a90aaa1b841c381af059e11d411b81c50782028c28784e300aa01d46c58103008e16a43058e890d9e1c2c12b827f11fa1bcc6108ca3194232943278222808f1aa400284330bee011a219c47b11fa298c38584b4808f322c6208047194108de2aa86a9059e1e2407e84331aca00cc11b83e91aa617bc1fa84388867155435482cf01fa10cc02a817900ea08dc09e800b15f908de196823688eb1aa43c4855b093a1c2c33486de859f139c344872282e7015c354855520220b3c231847502e638344ae446388c613a2167c057070e37d423a81c500ae1aa480885550766156c6fa8ac50b962afc3fb870b0d6a1b840d7878919d238e46b280331d121b541678d16958b11d44aec95d09c52afe3fb870b15c5118e8088ebd08c52abe12d8c6c94af08ac75384368d6f2cf44d24237875a1adc1c381af21023994746823702ee05bc00a4a2f890611ec51745e98bd2355c55f43eb8f560faa527c87309f2217a13ac32d04e9015e02b886e945b209c4efc4fb10e51a2627489bb07ea1a240c949d780ea064a4ddc50f1d052576287819286cb0d947fd461d83fa40dc30e47c38f8600523dcc3930f7124de2218d4a91fb120c23d8a6485cb1aec36182e491d71b3c16c86d685a3000c16848b387260e748c64475812611d2453cbe7031e319a44dc5e70bde16020f3c3af03cd21fe17b8524905715d434a481d8a5229ea3f6cf6b16e51f7e25290c70b3a0f748ce47c39b122d023cfc48108f6293a3a6c54503b615742418a6488eb028c7b243bd8a2201f218bc1db128d09b61b8826c858f059c3cf407581260b1a02bca8d077a01d43c4838700ae0c5c29e84d91b263fa41e0813708ea1ba62958a6688eb0e7c2a3855b0fda230c374874d07ea0ca424c871d08ea32a2374c7a30f961ee40ed89de86530a144de431780ea0ef402b83170f1244944618a6708f61ba489487cb017633cc83784fb13820ca450a43178f120c5a391c3870a1e12b40c983c1014604f218bc8c30c3644941cf85470aba1f543d587b913cd015e1de80750f120e1c3ef853d09b2364c7f483c1026e44c440e87c30fae42fc0a18f9f016a0e7c2a387230aba18b43e588051f4622a44d28697029213a44fa8057062d20762a387c320991f7e1de80750f121f7c3e58cf3167a09fc4d443bd877a2a323f9c47b14d10ef603a83bd1475186e23d8a66877b1e2430d8a670f120e1c0e49125073e1ba43e587d519e61eac66e814313ce0dc489b83bc8fdb151c05d89ff22520dc423d89e08f8733cc3e581db146101d63e18953151a01d451d47e789f627a203ac78900ea3d7c3f387ed0f521efc0ed8a628fcf1e243f3878900ea449437487d50f563d7c3f6c8c319b6)) (q (ReplayFast.packedGroup 6 0x26f43748a3b0406023c174854515f215743e587d5100a1eac37f84cd0c5e1c44012858c8e231a2432ec295132513364b0802512490ba651d8203011e0ba44aa85470aba1f543d586ff1312009614d802485d325942a3855d0faa1eac37f86f3052a0092101ca3b0cba151c1c8820305d215743e587d519e61eac0ea8143112e3f6c58889a10336265a101ca671476197446185470a5615741c887cb19e63f6c0ea81430aaa283c7b9862d0aba1f2c3c08655066a0d3410184cc8cbb023c4a943eb8286066a04dc547226215743e58cf3115a2a644fc408f9476023c3838a8d0136023e5338a3b011e0fac295858d951a06b44c343eb937a023c51d89870dfe1e9c1dd80790e622a24316858c811f28ec04780251d9a0442166c4fb14f5023e04789bd118624341c7852b06ea2aec54689e70a8a09d42ae8a0f0faa0c7c1f5408f811e26f44c38a211219023e4de8025011e230c486838f0a560dd455d8ae10f4a1e9c3a98731211a279c1dd8a8900f218b435483bb07661b842ab81b10cb6197453d860d0bae12946be84e30b960b3237fc38f213d1bce4c28af9131103868468a7881371c043fb408f8136023c070458d8c26196a1dec5570b1a0ef404c808d08e212867b281e0877b155c2c6812f09423d9423883bc825f0e1409781c48dbf21b4422863110e11b463188a38877b33ec1af83bd0bb9111615786910b0108fe222823e855b2e8c1568dc889d31b0c27446b78d86139a35ac82b0da11a76341874e8d1321dc41d8f2910f119ee2868dee8ce715547b946419c4e1392308c0bb137917be2b684e68b67069c71c84368adb3a54271418183022ea40cb8bba8957320c0cc8bc0893319fc34186d4882b14ac45d4409912a02ec444438b8cf61a721b2c6c1086d0be614980248427143c4dd8eeb09c505de109817709990ba629589b4804b009443742ad86f223e212bc2a7021a43ea012c02514750876214841d17b1015e1c882ac804b009402b81f38e0e2a3202bc02500ae1c040f94027a18e009a0f9c2670c723d041c586a90fee161c54d85551e6607cc157821c83e7254c4f38a0f04ae26f202bc02500ae215c384887680af009402b81c385d21c243838a9c80af0be401287010aaa1aa47a0836100ae129429d87ed09c60d942d940578d52156c01287010fee0be43c48f4307b6070c0f9849f0812015c0fe4409948225044e988f90fa21ada1edc70915110d9634785f10d9d0be601282f911fa156c24e82e903e7009438087f71e8607ca17cc0250e0e1c2454580250e12156c24e88fd0e021fdc7a182230c210ba6526870314910ab680d8b3c84af2cf41b890ea83fb28cc27d88a883e7035c0878c2080af1eec156906301ae015a0e1c4831471043e339893c804b009451d40718aaa3cca02bc343012e04a40d3404786821c42012c02510dd00f625284e300aa3792012c2970049009e354870b0d9e17cc13040258ab6011c013807100ae00940879143007a1c7459c879d03860dd435981f30cca054a0e1d14309322474255915c807b156c02b8025055e1a4c2528555156e1aa471d84e311fa12743208055007a2c940fe83d90f3a41b46a984c8804b015c34984a50706156c3db90ad1c361f041b280290242095c38e8555156e138c02a8d89002a354c0da80250e5d043e0138047021e070c47e914308660ba2087c047004e01c455b8143082a450c47e88d7228e02ec474402780e2015c023802705f20a1408742f98aae06c434984a5215a386c29d919d0f8200a425f87ed0bdd043e48683750ada2b844de402780ae01c42ad8027021e1c741b28172821f0ebc2ab84a50dc2396c0d9903505f20f6c6ae4027808e015c13a80710ab6009c38e8365021e0ba21b2c0570d26156c856811f20d50ba68a18499123a1514204855c804f09d42ab81b10d2612941c186e104522adc3548e5b0766404427185cb004e411c6ff836505d119961c9838d12750b4e1c6893483e72524169894c80e307cc359807112a5193e167843714b116f61c789be80e30a5c038456d8f4a1d4c8348a6685a7120c5ae407180e2015c53d84fb0b7a230a09cc4831511043e1ba852d021e15141c9874d16961f348068a64821f29a4508838d02a503867b28df480e3015c13a8071134607cc1ba83bf00ae01c4087855b0e3a0abc0f987a50f4e1d4c3a38cdf021219245b980e10686058c332859d0b021b5c2e284e881c314b48ad83750272230c070908b16ba29f2038c0571cb601c4088c62114f501c6354901107661b840d8838302c6044427490630b96035468b8dff00e20d9417482d30ad9188627d88c28bcb0c7c506413986ea04e42418a9f211629e209cccdf11860654075410f83e60dd402b8275021e268c3f5805704ea043c4d181f30a5a054c3a68a68821f07cc2ad80471cb623f424e90a121e236343dd8bfb027202146208a63021e22da2dec3af055a0d0c0b18c1b206a04a40d144098f962014204891a89571f2c67988d3167a09fc4734499890611ec4814409923a2bec474432988f6240202bc05710dd05d608490b880af28ec02b80470652126448689e708f6120c239817514ce12ac544417594f643345338a890ea21d4c2f983bb0c3e20143d28a8d0d7209b42de8697141e0c6419081751186095420444ab8c3e155c0d884a520060f4c29d87ed0bca) (ReplayFast.packedGroup 6 0x14340f181e106ba031c2389033020d001e1bd822d0dfe1e8c323853106f61e8c3d28cf30ea63e7c85f915b037a01040448081000d0ac6158811b1df112862ab84a0925f11cc07b492b9eba015421a4921866e05a248fc4a50f19042e19286d4800f042c003424f845a1bfc7ca824e858b0b147ab48fd9a92067a0f6c33303d9233e1c98d0482d305a40d241eb8a6607aa2b7cf3f024e15ba1d6c3ad21d923363ae81d0918f0464094801491473614355833721a21b4a44bc7011da507ee0fd8014912b154c6fa83b30b3e2b4c80e40b1816203da425c5531dad21161d4820d066a1abc872483d8a6a131a41cced9150120d61c9903e90630d5c11d9024904b1a6c5554667871e0c6c15386671049086e18d82a7043520b6668841f17c5113e3248cb9112a18c446242e58e1a3d0a120c6a90311027e1c286e10766156404f8df52106396c80b817f205644bc820824101660b94808416b8e163f3a097cdf5089e396c0b58b15025e11c2414c0ad218205ea331c97f0cc62192412c373071e0ee2411c38121e9204e54487031519203e05d886e8fef431c36747ed8d261b623efc14d12711e6e23c91a4813f0e1c04f879a8f9f13fc52a47c18e163f5c71e47a181ae41623cdcdf51cb605fc73881c48f1708ec407472d84da2842346c4cd1621196e41e8fe71059168638b8c0088ef13d4540445589ea2a5221fced913350b4627a81ff804a2a020bbc4f5146905be35883a9035e0e1419685a105560abc3c5817718fe16040b7868d0f4207fc00a82e304a708ec168414187221bea04dc70714e901665a38808804b299c2ad805904a600943f680718e021fdc0a04025804a094c3808071151a094c23b809a84a7094c46143bb8c2610fa129c25308aa1d32129c65b00b22da41dd845514761cb472d80b51ebe21bc04382530bca1cca1ddc65b0776016232dc4550e9a2a3432d852b035a1e6a32dc4550cb6040c32d845505f200942ad86270f360a1c38e8a490c261e7e24e8cd68f371154396c2f9130d19ce1478a3a8cb728ec23bc28f0049115602c8557089a009221fc373223e0d3c3c940c186e6277202cc8c300b21c040128f430fda1bac02c409b8e0e28ea02cc0590f820be4012855b0182026c23d87b3093a189c651875b12c1030602c87c105f214ac2a3809b08f615743e58cf31532030421f8455130e14ac2a3847b0aba1f543d587cf0e622ba4309865b0c5a19cc4fa44558a56151c23d855d0faa1eac4c28ae9147110fe3d9802481832da402c409b80b21f04012809b0f66040a04dc0590f820be4012855b0f6612743cf405981361f04396805908f211ec41c40598e5a026c4b280250f8220ec29585450aba1f3c39887470f9a1e6c3bc826512c21f7c043861304a203b423b845501d2196c32f858b00b210fc06047df8f820be4492472d81361f0408185470f820be429580250aba1f2c3ea8cf30f561f7c3f688230a8e2a644ba872d12f51fb614380248fbf151c295855d0f9633cc54c87d50f5620143e082f9004a42fc7d181430d2e0a1c3ef8ae9159e27d23efcacf12d91e7e3138aa119451a16106822a81371f04295809b0f3e026c3e082f9004a1f543d5828f12ca1a144a0876d8726427a342c7d50f5624843ef86b10d09026e3e0852b0a8e1fb42a387c105f200943e587d519e61eac54c828f102611ec3b6809b0cca427c4b9476d8eda2654411cae914991db6358876c902721e41cf885722460efa407c3a91ab51e7e3cf847b10751fce414808b10691fb63a6855c8fbf1f543d58939063e453c865468592ca1ee4342891e8f830a24012472d8e5a33723b6d0bf02862b3a396c14316191bae0f98a3a85b70dd439682db1eee1d440c886ea8e5b337c1ba82db032e3dda1f8cae911b100964de802516d20fc2322c61312350fc63228a690eda0be432283f10e0200943e0872d0fbe25944ca87ed21ee24723f6cadb15391f7e5ba89948f273f9c045909a8c8b0fc438186450f8229923acc1a90eb2198a322c3f1004a1f043b682f9073a1c0c37386dd0e02232c396899316ea08b43c984ff14be0d146988b1d0c8a1ac448d8a1f03523f9c1bd84fb0ea21e5c54882a70d2627b23ecc0bb12a51f4634b8af08f870e7436e911a8de71ac437943f194ce1db41f8874d88f621ba379c33115e10fc64de87c10eda14ac01286f30e9a18bc5b487c3119a2a744b28adb0aae24741f8914a8f872da417c89948e9b1bcc5b488788de70be429586e70a8a2be443b862f12c2155c379852b0aba1f3c3a380870e991f0614f80248f773f9c41947b5810e233a3cfc55d0a8a25523c0c8c509fe296a3b6c29d0049182630484468eb7184c493474f8c2625ca320c64109c51d3607480b521211c96042808711bd1826304836c8caf11e423d88248b870dcc4bf44b58e0e12d213dc70104f515ee382865685b714b45bb411f823e2a9a12bc37904ad040e47e810285a30b6c168418d8af606320e1c70b0b8505060e181408ccb0e44332472385f22a022c3c70b0b0d1a961be86a48d0b0ea434245a187521682388c39114b916361bd87d88047107401144cd871e0e4c1c8892e85d30e3c1c8892a84070e344cf402594ce009423d886f004a0a8423c8a88811f0dd448240278fe621c2012c02514761c1c54687090e02230c1338a890b0e18e401382cc804b))))) (q (q (q (ReplayFast.packedGroup 6 0x20bc510883e888b350432042af9fbe1c8a04aca810492025451d87070e020abc54641cd865a437a092c89305b6238a04ac095147609242c389bd024a1edc3ee8007830a160453d890d130e001c5464125812a28ec4de85870736044452a810916c2243204acf4d0a7e1df41c28111068604940e68095058e068a157c2af0889161e02389528b030abc38584458d52161c1338639088a16042f586ce8bdb1c2c2f647dd85421c8a124c2490c432a243848a3a84932a041248a888447088c4364249937a011c51d824912a618843ee8acb12191f7623c8a668c4300942d1877d12a6040c40e862f10dd0c2e23c89468493254c1c7830b0f6e2074381834310de168c48683750491113e1a1886f0b462e8c124c3bf0f4633cc66e8143121a09245b0430b8ab61f7438e86490c4229ec2ea844f197213fc18547dd898204423e8d1550da91f3e38188568ef718c432c44c18aaa1aa455b85d5094a295401e84e31aa634fc2604703890618ba34ec37313fd15fe241857e8c2b1aac7a245ed8686161c7e682670c7211122e6c8c7034d15fe0a885cc808f011c4de435186a203da0e2c70f1de903fe0d8873f070e00b4605908321461f9434e81c506da404407f857916d615fa238c63113c90fbe4f6870313dd011e02389e687ab173c7309010849b17b41ea40478c2a1a9402383bd008e093423886150ef621c4149877b074a3cac7fb8a810a861c041f784831ea226523bdc77b10dd1e0e27688688ef714b402483ef9fee2a041f783431a1a1d662768a788b7316e451346778d263ffa238ca3b08e23fdc19d8d0d0fb911c619d9168849b011c1268471053a22a4168806b11ed11c6126804708e118560238a3a88e328ec23888c28ba311bc28b904688e30df41688471026211da238ca8d08ee20bc168829f09f613fc23885d511f511c689e8049122511ae01281318a7e394409881ca88931754522424d849a011c1dec29d14750af659d846b0a32411a126c047049a204c1f78a3a849b011c12682d1118a0ef40128a81104e0e742a284f3057a22b47ad8f510ea211ec40288af0dda0cf43e843bd8a5a232c0248af90cae207a126c3bd151a112422a8723130e21bc116837b073a151436e864d0a5a3d6c04187590ea21d5c2c688050ef61bb459f824d0b6e19dc319858f1a061fa430a445589ea230a1dec52d151a0ef427d84f509fe2a0422a8869009229e222ac52d151201242ea885a877b2a7c57c88c0857b13d4456812f8532224a040c4811ea101c606380c3201635242e88470808f279c4de8047010201c472d80c307661564841809f918e3c52038c295054201c4012809f025e0b4413ac709119504be16887831101027e097809e80e30edc2ad82750e1201c422a88ca84eb01ac13a82bd110613d448c42bd84ea0ef4486427584ea0e3c5b08109229a1a4c7ff88c309ea1f3a13ac1b10dc215643548079119209d41c78a0f14f60af446148c99af2175401e8e0d1c291f7648484ed120d1bf665c86818c622a22090c4a90242386a040c081052a011a04cc2d1118502060f980470dfa1f7468a86810132023404047dd930e1bf454686ff071e24343d188050d721a5c5b0810911722a0476c83430fba283a45cc163033d1bf602386fd077a0e1426c8fcb05a2232445e46fd921a1bf416887839122288445b46fd9466230a30ec48312151666241847b117106762cc898681cb14b438386fc808f011c52789e70c3a1c8c1a1819d10de03942a1878311d226844b7c38d0ee11e0e2a1838f121a1dc6384852d06ea2d2a30ec64d076e0a9211cc34322d1072648e89951eb621e2023c047137903961c1834303620eac15587dd20b608e4357404793ce039443b8297008d0396527804701ca2a240e481f281cb293c0238343033a1c8c0728a89039315641a18b6b0d22428c30e40e581ca0d0c1c78a9d123607240a9869314e613cc8138a5e833b049434080a3012639240ce40e5871e03943b8891d02a629d23b8d1430686072434987db20521a5c30d84b481cb187c3b884f309da29840728a928ee30d0c0e48693204e13cc52c41c989da24541ba8ae10f46201435c8ed90d2e1f7450a404790de279c52783b7008e0a941a1838f16d63f54348862d1cb602d40e489871b761e0c3a985999eb624320e4ce79214a1a02023ca4f076e0a9454683430b322a040238771070a072468a91250a1a302c4b789730d3644ac25a496f8e0e1bfc0d687a308f613b44028ed914051dc63838545071e2e8c8a18ae1148e1e8c23d88051db21ae434b87dd140d011e38383431cf22e8c57087a3100a3b6435c84ed0d2e1f743b8804712dd1dc657087a50ea63d6c73c890c8b331c1c2ab81630b322e8c57087a3100a1ae434b8de50e0e44f44868ce5130d04ce34981330ee1295634990a694a313d454084fb0efa29ea527c8c305a2279c519c4f5150228b627f84fb14f6175452c49d787222bba4dfc2a7072a43f473949b5834e3d8436c43158a760c524cfcdff0aea34a24cbc15b21b5041e1aa8106801b00340048182905b03cc72d421d932e08744164997882e108c2128bda93272f140ca8c4492f730d40c78ba892eb00cc1f2417b80aa05ea4b6c57f1c2e1a524aec00b1f39253614a82a10c4d252607e8d2e927730e40c78baa82ff05fc6e2453182b6343a040ce490a1e) (q (ReplayFast.packedGroup 6 0x243211cc04716160b720f6c987020e15a40f6839504ca011c1538a8d1db2202436e90fd035224320f6c289137901c608381ed084e041c226804708de08e414e848f00e228ec4d1851d152e246450d898f0352086a038cf551eae0d74038451d8a3a161e2248a0e8a3b24744ca8a23035214b418d91830cce2d84279807f1e4204248694239820e11bc2268047084e161c2cc851d0a8a04b44048239035217343e18a1b1fee27e22e6c98f1fee25e211cc23911f1147628e8a828b33010c61f89a3151a1514676812c8b0f041c226846f008e109c5468a0f1db2202448681a90f86261a237c9bd089b11344ed80c50a2e057c0ac8314820f29ec31d846e805b3bbc01681590e263922016c3af08be078c08b802d0a2e041a2bfc29d148914fe38790488a3b3fdc51e44cb8636283a260c3930faa1eac84f446f89da2a02227c1630a5a1ebc084819e88933b64675826c882b0c6c46742dd8086278a11ccff71231055e0b08d0e825b3c2c5444043825a0adc0218007008e01948a49170825b019411c82b7008601940038157227a450c09686930829055e15b8043137a0e6c03280070a860b74224846f09da055c48a8f710286075467987a30dfe23e20abc2b70086001c4de839b00ca0d0c2a184cf089e070c7b8814303aa33cc3d187cb0dfe055c2ae444f8736113c8ba446f80ca425c224c2dd0892243415b8043000e26f41cd80650686150c51d844f8dfe2d843d1810919e640240ea444985ba0adc0328043000e26f41be844905561ff4276829d122a0df403282ab0ffa0abc4394449856e010c00384ed00ca45242c342dd856e010c003806522920b72157c73b2095055e2398a49055e18dc0ab8a30882b13cc7ff9162808701948a48042875b1c2c799404380ca010c1a1916900c909d6294898c808709d402142eb8212069a13ac27505d6019453d84ed14760e442278a8085d709d4146886e84eb09d44c342dd89da260a13ac90d008609d4147854705ab04e47a842758d6628ea129c665077d010e0218952803742fc00d8f9e847b1ed4468892282a30544388412985563c4c4638119836a1e2a021c2890086396c0328343019a033c2e6404380ca0ebc1a181b10ab6069c0d281190252392481a823b19f6146c11e80430db2461c2fa8638847b0b7416a417799f608ec6cc416f942a3b64549416d8bee06940859030826b196c4284125909e14fc7a8897280cb019415b833b0506048609080a900ca0adc19d8281050a09d2090c065056e0cec2ad829302421e7428e8b39050a1c743978277075904860328121056e0a1419d412180ca1c8c2a180a9024204942cc84150aba1f2c679888d200e2292092c06505261c8c2a180a902421e243018125026a228440d857f115504d641386b3110504964458887102a22144b7887a815313d415b833b00ca0a0c39140658132230c0bb82b70676049438084f509f613fc14780a909b201940f7816c81530a3c38080a90c7a099c54040a985d62902032c6930a760ec431e8f331f8e019439485170a321a9c30b823d1c1217ac1ee84cb08de16ac148813504a602a2092c2b7067613d427d8449024a1364260854707222634547837302de1bec50a44c189fe13ec27a812112ae25142ea895a8893130427a84fb09fe28a42248a40898305dc15b828f067507fe168827503fe150c20a88cb111a224c45688bb06e60e4423c8a4682ef05dc04c41fd890621ba0bbc8c314a205da0cdc48308fe217a0bbc2b7067605dc143862082ef230c092c19b024a188c0bb88f912321c1c47141778c460b6c0bb419b824a048427a895a824b1cf42a3877d03fa04945d182db07221bec574891d11e61e8c37b819a83fb188c09081fd098229323bec73d0a8e188c15b833b073e1df447c88e317461bec57488f30f460ea41558b0e8efb1cf431182db14751cf609089528e0f45f432bccf515d1031611d80c50886024403e464189122bfa19cc5430e7905b6514870714c104860908701056e0cec0b690490dd50bae3838a9282db048438082b706760ebc19c412182420adc145833a82430adc19d8289013205b434982b70676156c311834105d60482311c2b7050e0cea090c6230e3a048455446238c7217dc3f6416d82da02621ebc2cf14b105b615b833b05160d0431182b706760a2431c914d0bee0ebc2ab816d07ae078a31cc55b093e047c65443d787ae10dc27086d68c47188c15b833b1cb609e403c914c8c470adc19d855b050e1c721bdc37b0a5a06f22ccc6570b32207a1eac05507a918761bd87928813102441046038a5a220a2e1c6030c45161e549907f142914fe50f8483109d12561a08c4c8677115400342af945211fc524427584ea22b2003c007150102563a887ba800f025400382af053e1c0479583a710250abe157829f000d0abe00380950b0e26f45b48a8906762a34318908502860692124c82f0c3a18ba0f9c8c30292283a04dcf2914f102560128a2d1185023e0478954809314b4024408f8c622542003ca81012a09244de80470b0228ec0f98a3b011e254c04d8495004a14fc1578006892b14ac23180250b4621ba04dc2a105f1023e2c08a2b013628ac4a382a1011d0abe1a186930fb604b42f98495034640a42708438811f151c157808f0c710abe2a380250b460abc2e1863993fe218229fc52b08c6) (ReplayFast.packedGroup 6 0x33cc66e8143100a033c093900702a215c451142b589da29ea159c12b109d0996132886e8563191c118811484eb118426242659476033c7e5836f01423f74072854707220ac413a8265016a40f40eb42b19f960dbc0508fdd0722151c40e8265016a195c0eb426581ee11cc523408f811e24a2130c39f073626aa067c0cf1475091607e813e847714ac231410782122bb2067c0e5019e151c08380b50722075c67987a318e21d743a98cdf06320baa0adc15b0561033e0678547020e02d41c881d719e61e8c02183f106e20efa083c107147508e6013883a820f041c11c80e50d6621ba11cc0cf11be20bc57487a50ea6067207cc4f315010226130894509e6256a00dc7cb19e642fc3e687530a5a0dec8c4808901f233cc00d4229866e05940d141e78d5601c20b5ccf3100a054618890be820f041c51d412b86360542083c98701ca24341ba852d15d21e94565875308e606fc03f80f682070e3c49440e5804e254a067c02711ad01c619b91190752265c00a4027804e041c0678071068e0772038c027019e01c4072855b093a040c3878ca8819f009c1d9855900e2041c0678b6700e2009c0218389019e041c114812b21e2079c0b5422980e20a94067c0271fae033c095420b8416434480840cf819e041c0668d49004e01c40d382b5210d04ae72d802681cb009c095810700e2156c0d886e10ab20ecc8418df502b20394253851f068e08e4387853f16f61f14823846c8257041c03880270ab20ecc11d8229025508ee79f802d208d08e65b5870b06922dea105d0d10bb507b682e8d4683cf0ecc37081b116f2366c7ea41dd96d61c2c5bd412b83ba009c0958043071201c46fa83b30dc206c4183904283bb009c09585cf0ab20eb40ee41df8a76131c26484a907be079a0eec043071201c401383b30ab21b84083855b1bea14ec0d8815f02b20c1c0728c7f06da147c11d8d491c920f7c26486bd216a4434233412b80e2009c7e7812b0e160a92095c0272022041c86880cb232d039629d852508860c52013c02703be041c0138a810aae058c6f285ad03ba2a3409581ed08f61f5c19480e512f907b68a186970d6212d42e3839913e9077e7fb8a8083bb041c0138a810a7606c42ab8163094a13946f285a90dca110426d41358c2e0912013c027020e02fe0938aec80e7049c29e8dcb098a1a3c5f7402783da02fc013912b03bd009e05f807103da02bc0398135004e0774041847b01ca168451541dd817e01c40f6874d00e22182013c0bf00e207b4013413583da02fc1948238817f01cc14f80bf026a07b42a18071041614b4038804312d20de44208b5d03b9082e2968043108626044b5820b0ab902fe09a81ed00e62374472852b053e010c46c80bf11b504d6039829f0a8609947a8852d03da01c42ae87cd0ea604d47f381ad10cd0996039829f03da450c47c81ad123908e6038882e83db261c0f6829f00e507b609581ed121a039451d41ed80e604ac0f68481121e29342968071020e338c1a7858d0c1a091453041ed80e604ac02181ed0472041c2a18f5100e223e41c98449213e23cc3d1816107560cdc40282b30d721a5c27984d309ae0c4c47f8487048a456463242398a863d4448e41ed8a863d4447741df80e220fa0b9c8570892213a095c07110dd01ce03881070ab601cc0958e690e3a05cc09581071cd2156c38e807300e221b40388aa10c4e156c43084790f3d077602189770422259a095c07300e2040c2ad849d015e150c486812b1ea22fec042897e825701c403981030ab6127431380af1542301c092cec7121901ce083846500e501de241852d086501ce03b8073065e05840d24073921a01cc2a18071024901de48680730a8601c4092816100e2041c19b8f6f02360a92039c2ed020e010c09583471ede077c03b8f4700e60f4c0bbc5f70456350421b407380ee01c409583a503be3964023855b020e0d1c7b7890d0a5a0bb429d8043093e047c0f680731c6a06841ac916080e70d1c7b78f47093e31b4014868f074a06c40ac8e490cfe01cc29d81b102ee11a40ee84b680e70de403f807303820db415f83c5199501de48681df008e01c409583a5020e0d1c296807703c6068428b8109233a0f4c08f81ed231d05b6192836480ef041c038812b068e3dbc72483a503be3964023890d0a7601dc1e9816d0ba2130a03bc379074a14b4176853b0362010c2ad8029093e047c8888cd9078a07b411c81dd00ed08e667d85171c36467408483dd038201fc0bb41ed8a5a150c7a741df850e04ae03882a5020e0ebc09581df019e033447e412b8086041c0f6838905da04ac1a48f6e83db01c42ad871d230e18e20bbc46d0b862d0208dc45f02360682095c3af0362056472490350cfe05da065c12b07be1322038c0711cb6030c1d985592106041c1a4911c818f3d5c06380c31a9222e2038c0cb02ae01c414e89f880e3032c1328071047207b2132c15712e507b608380cb03d908e60ab823913422884500423982ae0a4450383bb143d07b62b4815711e5032e0f68a8d0196173413282390636113c4c74265820e15a446f40cb80e207b4546854504720e6408382650352032c16e835d0f8620243768697219215fa1aec9c31fee26a216ecb0b051a28d2065c52d03520e642a2831b089e086c8c18fed098201fc4d9855d019624ba132c1070ad2))) (q (ReplayFast.packedGroup 6 0x8442a893f134e28bc317431780421e2400d4315857e28ea189c64108860c4a012c021004a0be400d42d387220b4a189d0b907a61dfc6a541038722040a188c95315a22a02053d13122a2029c22d42dd804222b441386b311190ac6010801b05610b563358a0c857f0afc5b48476858323cc5af8a06857f0a4c12642b9804221bc486852d0e06254a0e2c0210389093601081d38036230a06ac02101a9071669c80988243008400d888881ab1024325402180420f6c06a8a3a8043035437582d5004204842f68a8103860ad2010c02113cd035614f88130d4a035414f802107de24cc29f804681ab0a4c14f802107de2da454081c501aa13d444f40d5853e035401083ef16d22a04380885911de0abc7ad89bd0ea233cc80384ed13d2228c4e641c5804225a206ac02105aa2132010c0d50042204a08fc3770a1103ee89a897681ab008414f86ea80db0cdc35786d680af203c423404b8a7a445a010c02100ae1882010c2dd0e02074c7e7869720f202cc2ac8b69074e015c15b82d50ab60d1c0e2853f15020dfc6fa8e5b210635644cf814307aa381485080d5202601b42fc8577040241ec24f811f18ea328c6368c83192a2fec2c78da3057e008402585c10ece1c7c68182b90582128c07d867883a70e9c3808823049903a60748bb303a50936149824c85bb2da422a8a80849b0a1c12682dd12a6243430884830a5a1d144c342dd80ae2a22126c2d510dd015e14f805682271b5c36c85a71c11015e08982d50f8228ec16a886f0226093478b8056849b044c380824d1e863f1c19c86971186254c3358a0e849b044c02bc3711186254c4de832100ad044e145811283bb0fdc770857d0d69044e51d8701069217d4188811321ae356416a886f069217d418882dd03ba29642408b6b21ae17d436c85a50b2a132c2e441dd96d617d41a4824d03ba295a188c6a90dad044e51d870102262a044a98067141d0936243824c86171d345334113866e1852086c10d02250bae05489d285ab0a7416a4245801a091216ec5cf1f9d0b561508620851b0a3451d407380e63cfa168c0a913cd0b260508350856713d414842b180862272089c11311790a4610c88c2851f0dc42bd4273843222b2133c4790129098607888ba8133086404c4255947e13b452142398da228f210cc2950035084e1858094839322cc4d5839513f5063636889a482eb1aa4334826682530cac09441698be63d9a009c00f002505461c0846a829f15e4422413587220982098c381026102a60c280a881f30adc19d4007856e001a078c18505a1039622e8218812b1c2432a40638a1a084a009c01300c5020624680f080e31c245a5402782ea463a00dc98702a2006c0388027212a1a2c347829d01ca08e42a38e690102063409a886f0c363d42040c071068e006c0138af10d2e08e407280811eb61d446798805167a3e8c14789c8810301c41a3801b004e2bc434b829d01ca08e429681511cd221e41cf8fa30b8e202440284730ea602541bd918904e6198a013c23901ca151c16a81688037296400d829f00e1006e07285470472020403880f901ca08e42968547029e21dc0cd855d0f9a1d4c3e5880500e20544734802703921a2400d423980e208e40a840f996d203e211cce691219075e67f801482ef11ec7a74151930e29ec0a881d700e2425438b8043068e17cc1c585a70b4a13b454086f3051e01c41a3817683af075c072814f151221bc0388859068e151c29484830e0615743e58cf3050e069456189c883af03940b4854705aa24320b4c14f10dd054627c8a58829f0a7403840cf868e0692060c0fd030501c60388a3a811b050c8844071930e01c407280c110de033c02180e513ce151c1b98349221205a40a18cdd0e2233cc18d82890f461bfc4d0402f824e3b7c70c802f011a0b1c0cf40cf9502039403880c10a8e033c0a7815106e6010c11c81d704372de410d423986e6151c05c89e70256283a10dc2b31099075e060852b06e61e6c43b407180e2299a0a8c2b51501053e0a7802700e205441b989dd14cd05464b28393213e1ea43df8316829f053c540823906e601c48a0887903ae1e6c43b81510516211a0ebc07110c9053e0eb80cf00e2010c05c814f03560ac43af8255150627ac50d821b0522270a12ac37304a90ac60a78027019e02e48c0807100860ac41b982c920fe054414889a0859327bc0958a2285630dcc021855b0e3a189c65a823305620b24295879a859328344128a9c856306b453a414f819e009c021814e83af0a840eb415182a21bfa132c4ed14d9075e072837300e244940eb825594e21e6c54a41d7a24a0dcc0eb879b0eb1075e2768a6f035b2ba40a8c16b0f45053e05c837312ca256c4998415127102e619b856e816f0ccc34240719476261c0728373019e099457487a319e601c466e8143016e2adc5409007024e15c450740b78a8e27fc1c882b5150220744de8b4b0f662a22038c15115020994072854707222ba43d18cf303ae02e405b8cdd100a0dcc067804300e2049c85c904f151a279c2f486870d722cfc50782c90b6e191c0a7869904620552038c1511502039413280cf0086151c1c88ae90f4633cc0eb80b9016e02d466e8143100a0dcc4ff8a8d13ce207453d89bd0d7206b427c90bb0d2e11cc52c8255096601c41588a0e82a3039457487a3056a) (q (ReplayFast.packedGroup 6 0x1faa012c04300b20094461802700e22a0403280210a8a39a403c87cb100a0e943b4812c804b0094021c3171185009602c88c301ba009454080650042009c023804300f21f543d580a7147501e601081db04c901c67fb815080b30084148886e807f123c164402792a626f4010803f00e20194013811105b60a8c51d40278042151c10c80f900f2009c096805913cd009e04d80210a5a086407c8099117e2304395889d15f211fc40488b10ea6009a04dc021056501e6010821901f201e43f380211ed21d4427d8805013501e6395889d117a33848664071921a0e6c2a381ab004200fc10c80f90132001c0e280a100ca1b7406a8071091e0acc51d81111502279c25283710d1a0c843d187112166449c0a381450c6a18cc05e82690f2e0aa414d898702aa093c3068f091fe901c606a802100ca151c01f821901f2026403c80cb01fe041c038811906e215ec544411989fe2752083ca7f051e278a07fc021043203e4568814b08e2421203cc021038a026403c80ff020e01c427f8a24820f071451a40ff80f200840e2814b0da2421206ac03f059a0442065c0210a8e0864044c8c1051e227203cc021038a09ca038c0a109120c4a01fc03f12a5010e0108088807f26f4437803f167a1d743a980430e460672021c079007e010c43780cb09ea0abc0978070819700fc4864043937a010c010801b0e4600fc0658079047613cc010801b01aa03660f78a5881ab008448282990d6628c2021c03f00f2010c8c88021003620cc14c885706ea20d408381bc807f26f40658079004200fc3918a81003600940f788c3009713fc52c403f819601e401f886f009607bc27a802109e6006c45a404b804208ec00d8260807f01e414c80cb00421e24078803f104208ec45d403f804203c41c3839b0a8e012c03f80d9167a08ec05d803f0ec23ac483f878501aa27fc86a8573069a0dc43b7826e81ab0e1c025812701aa27ca06cc043004241fc1c3804b024e213c06ac15b045201d2065ca7b004213b427d872303a501e603c89528153001c4b240a786e22b8203cc9bd10de00840328cf1151101960038a8c8087001c438403f804208ec53a8007800e00fc053802100f2010c00382850152001c03c80210086019410c82f9038645ca054c0a9004201e40328219000e26f405d87a08153008403c8065043221ba053cfd7008d001e0038079012f008413f8042812b0e0c195811902520aac7378f1303f5001e0108007043203e403cc03f13cd001e01f804700f202a449882bf007e01e405489bd000e00842a380951b9227fc4264079807e011c4a9803f137a001c023802100f21c8c04a80970d6608ec27680a70f120ae448d40a780421acc482813314d9025e43b803f137a001c03c8095014e1e248c88723071e025c8c8838f004209240cd8b6109da042433b8872814f025439189bd000e21dc8a0838f01b2025e2a380210aba1f2c679900703aa0fac4274095800e00fc4de802110921acc11d88ef0f12278203cc5470042010c00d888f0d3a205a003c03f057e0084003821901f2273a003c03f057e0bac15f803f008e0ac403c8007127901e605388ac800f01e400384cf007e26f415f8021046a1c0c45589d109e616e412a4079807e011c4de82bf004244c43e78328800f00fc15f8021000e1c8c00d8898807f008401f8315019614b4810403f9186008400d829700f20c54544809501961d0429680210432006c39185430ab200fc0fe855d0f9a1f543a987ab219a463c1368109109e285404b82c0812b2a24065852d0042006c10c83710e46150c0fe8095108e1dc41c690451341032e01f890c812f082c0ef80cb02be056481a809680f3008414880790e160c5401f812b01aa1ecc1428f17150203fc090412b8e16008400d828501ae30ac09581e790761f64496412b80421c2c00d828501ae30ac02bc61100ad01e603c811180420a4207fc54306e20084095887d0d66206203cc2bf007e0c540108071003601e42a1872280f3008400d8953004201e4359890c80f3464419d887680e30b74441403f804200fc04c831500e201e42258339062101e6166807180420a4401fc0710ab206bc37080ff01e20b3427a8a810d5235e403c803d0882110c70a85cb007d03fe03880ff118502266a7801a80e301c408883150042079c00d81ff111a03c40f7808883ff008400d81fe83cf01c4088831506e200843c482850e46040c2a181e7226620ec4a5847b148d079e2a1802101e20dc415b81e713fe26f20f3c21b104d01c615f811100e2079c010801b035e1b84109888d09ea13fc54089450aaa1aa46bc90b9007a24da109c315004207fe2a388c306e20c8456887110bfe2a020f3c021003607fa038c111070e0be454085430f1203c47f4831506e2099c4b09133111a20ec1098071009624b4169809303cd099e54486e90675044613382f90042006c0884267862a0084133801b00420c444614267862a099c54087890a864494142837100420c2c0818a46867707f41c8837100e2025413f884684cf0084133801b2299099e5408789004203c40e9831506e209fc89285430042040c133896110ee27fc4e3426780e22194133884686731aa42aa81af0dc212946bc84e30882110c01e803f1a96172c89d87c8846b0afc42940ff8766156415b86e10042006c11a80fe8653) (ReplayFast.packedGroup 6 0x297a032c39319da3c42030c20514c1016611389b480970094024833700323bb40328337041a41ec2fb89b4809302fc0128019099e01247778789066e14e40d7881119fe008400a8ec908860d5402c4049804a0124393803f0e020cdc00c83a91dd2276429c84cf041a33fc78083f90c4e20c402580612046034c13c8355047e0c3c0a782150d761b042d540618a9209f43168a3b06e20e4c67686ee80970cdc67f820d09360ea411381a7034a0b3c0918f6104021b54692830704fa41846c58061128501260128337003201940248ec906aa012a024c0250a72006419b806510623ba426790c11b160122032cf0119ce1cfc049801103ad01661d4820d061e1b04257822b04f64442025c3370752083483d8db3061e36e40b6402190220082024c337075208342fb827d1cc2295a023c3490b75010e043861304a100660128f310032279a013c9991db226aa00cc019004a3ba43fa85391fde27643808a3b0b0e2a32010ccff01490066013801900421c546e186290ad626bc28b848b00e613bc4e04021800e271400cc027004a006438a8dc30c5215ac4a28517091601cc277895680330084013802500860e3c1b882b7099e06142a580bb13fe011c380831901ae370c314856b0a2e11cc24586710cde01cc56c87e31846077461280190b0a1fc460f4047871e406c8254043804a009c38a8dc30c5215ac42f8517091601cc2778872804f26f4010810306e20094013803f0a92010c4b086310e0a1bbc224880d12721e1419b8cff1e02249c0f38068808702ec4ff87010c5217ec06b8681184d00fe01289d91519009e0108025107621dc4ec88790c621c147938449101a213c3c2833719fe3c04420805700d100864de80211476009c01f895307021c6c60c839d0dba06ac02b8299141e0a9c0e890ff130d00fe003838110ea257c05d81ab0532264438b8c19143a1f0c4664027937a008451d80270f120e04373803f1832035c32486810086258449381e712722b9c13840438d02015c0214027937a009c0108a3b004a34dc03f8e6907021b741ce8047129625844ab852f08fa1c6460c8939054e0a4c493875b023d011e013802114760e0405d803f18321a04021c1d9141d00fe51d80378e320092013c021147600941c0883b10ee211c0d587191832213c1388293108100960038a868043008442c8a8c804328f44ec8007146d006e2d3822a800f009404b89e7008e001c0888f690ea61e9403287b9051a0092003c00700ca006c0238545004a21bc0138723004209347b487530f4a1ee433940218a5a008401b8f690ea61f3409c855c806f008444981871195009e43784cf09ea13cc8a688b5004e07bc46540278a8a0094010818700ee224c14088ac80370194003801b004203c445d8211104d006e0788058800f008400d8049008e001c437802100360be4012802700420a1400d4027804e13b40108025006e1124359807712c22a440218a1e806f14b40138543004a00848ba8a49090615743e5880502d63b644a0804313f1001e01b80470a5a009c27984ed0a860094010801b000e2a4c530887907a607bc54e84830aba1f343ea87530f561d2c8c7807f02123ffc0f6868f0d16186444d8281000e156c38e806d009500de02383790a5a009c2a1803f000e008453a887902ee00da021c3370085016601f88808097001c010872d149901261408024808f00fc486404382c21d0c08d403f80860b4401f404380b2012c023804912a6009401f80f100e2008402185450f721e8c4028f110d2e13fc88182bb14b101c606690ba8093011c02c803f0096010c05484a506e20c84010834b0f4a1e1c7b6800701e206143c08a23054e0122023c04715010166166803e80970084021803f06420dc47bb87a3100a151c0258f110d2e42cc3168391224e02d438881430282009486c8a0e8097008401f804306420dc42a387110286050456880071502284458680248087010c51d4049a1720b2c856404789ea00fa021c287004900fe4618021003609fc01240278042006c10c8722804b26f4013804700ca1b7401280f1007e03740248043009613d427d84ff0e462a0406c890714a6260c0d48f6906f21bcc11687511daa2822021c065007e010c025c02700920094078813108ed012602c8049004a03c40f7804a80b30b34012403f80b200fc151886e807f00940328027008e00fc51d87b90f4a1d4c7b4890c807f016401280f1004e01c401f886e80e3016401280f1030a009c01089df05663f2c315835309f613fc53b8a5302d240e202cc02500ca15140138047004201644868f690ea220140964059804e012401280f1026234e427a886a8093001c32480650042156c38e86fc80872a24024890c804b230c010801b05260094032839d0a8a009c02382b70042010c02c88a911020224296821119c645b45b088b711221204084810d0c3e038c45840599476008406e801b0e46009c02380a70f521efc279806503b615141ce87a3100a1bb437787a50ea6001c02c8a67121a14b48b68b610e961344239810900fe142c869843d135a187c6bf405981ba0ad43914043804a01644618027008e019402180210432006c391854506e215ec43b861f00e213cc0b9885f07560af2038c7830e45010e010821923221514021830b0ab9016645480210432214a021c371073a)))) (q (q (ReplayFast.packedGroup 6 0x29620f7c41d14b107b620d8a5883d3109452c41e789ee29620f2c41314b1077e2088a5883bb103c52c41db881a29620ecc40b14b1075e2038a5883a7101452c41d1880629620e7c42914b107262118a5881bf123406f41c58d022a320e1c7050ed901661db805883670d2483d402d81ba00b20d6c9a3039102fe05f802482eb0024307414f947228f432c893c8293464c0b5412f8b3625d208dcb131b8901264ac8063122e28640248a4280af015c0f34063804a0b94120870d00c61aa478f8ed31002046c4dd80551c1a358c3678dc312d9038620b8a58819b1a443e8406d9bca12942b64063804a1554354870d0b3e2b4c06688eb0bee01b42b1814f02ea018a036c6a90e1a033447585810bee01b4431849a819b0d040bb406d84821c343548ed3023609ac68d89ba809301242a8806d019a0382036c0490e1a0c7c0a4839705da06140e78f4300e201b40be86970be212544f2812f0a0a19aa070c31f039e03820d4c4fd14b1068e249810700de372c09183e91255042e24981a5034e05a421d8e39021501460528051014106863048524833703f40bc86b11b5d05fe2fb817f0336067621b8169090a38e20cdc71901fa0c9402a86d7068e0cc419e819b02f2212c09d417f8e321b641a38331067a05fc0cdc099031a031c0be417f827605fc29a891e8237153c08d405f80be29620c6c5391e59051e313814717fa028605089608317371c0d188c2830f0fe463081a5218505de0d38181118505b60b6818b032a2ed20b9c08f029626e20b6cc3b031e2eb20b5c21d0876296200fc01f0b1210847ba412f825e41cc10441698872058e26f8a5882c33b44012415f879a296204ac1b30129056e2f786d6815702ac87341599fe20d3c30e41558a0a15ea0a8c2270791053e287885c828f08f43f98836828b03fc4614141831e30f209ec5190acd04e61f291b107c504ce4008024826337d40268e5a80f701ec1b6412f8eaa095a096c121118504ae0a587de82533b3c09d41218276060208fc11f060103ee39280fb010623d208fc79900664662000c5bf0001046e71f856682330dd43c88ae0822f17dc1e9843681c30ba41ba83b90f4a1d4c07040f181e2299208acbc7031e3162088cc8503322f1a086cc5903223212083c50f1cf9040e7828b5680d301a40c88199175d03fe4bd819503162eba06ac54d01a903e669f8e95002200240d2819f068604fa078ca690c6226c2076c18d047226aa071c5110bc5037e29b90c51e1903663868edc81ab0dd41c8871103aa0c643ae8b55034d034e79888c2818f0e0431240c3894a12b409e4043804a296414e83bd0076272c06380d307f2030c40381e506be036407a8ec900860d0c8ab81a7059e231c03e851101aa3fba06dc6311421036606980c3100e00ec063856b1c9e010c1a19157043a035611386c722d5030e4e580c301e6393c04f804281a73d5c16280f30a1e363a063c569018e1f6c02140cd8e1a3b3a065c48d0ff102fe76889bc817b1c643b940b7850e26f2059cbf3032e300a054cbc517fa037c61240a78aea42a2052c995153a184c53a40a18eb6252a04dc8e10c8a240a04cc7f50049000617886750bfa1a7c00087fb0eea361a04bc4d5192d001e003850281131cdc5e5402d8a72345401640798a9e092a03bc0f70512036a039c3751c5e4232036c70d00da01c61d88ebe80db141c79a4069977631340d28065831e230a030c5391f8901660038043150d01260038a84808701043868f190a6a14542cf86e11dee010c76883b31bea3f3c059901302b21a0c303836d052a0e22020ca8d0092010454080590e0a279c224895302ae283a02cc705035901260248a8080a31d8c85f4049951a0104024890c809741dc21f4049930e152414183750af626f2021caed048a4422020cef7151100ee29b83ce805b28ec00c8a81004a153c29c8567004200b47ab81631eaa176487883531d92408c052805109d23cda016c0191502009429c8dcf005a010401d895280831294025403b8042261c01289d900322a042a7802d049617a401085390ace30fc3808ae90f4633cc4f38a7b141e2a3432390bf1f3e08bc1188041022900b60108019150200942a785390ace1c543808dcf08e627644a989870722427c3d18cf30f4e1cc43a387a50ef220145338a8d1512279c04390bf1f46184c02182f501da197c0f4803a8043006454087890e7e00942a785391b9e3c042b3800f00221c5439a849a8033001c00c8f31150d00664f3802500320e8c010828b0031008601289d90a7200840168fef147601640248586809714e409382751e7d01263828065141900b60128049003200b4380802113b2012c2c38a3a8097016451e4049869200943808021099e012403482d700da1c9c030804b0c4e112450689fd12e6281c50a8613079a323a036c1271e7e43040364061804a01a401089d900c101b63ff81a1015a060a030c7270032133c0d381a50246045c036818300aa0182034c0250032008426780bf00d101b62a986a280d32bb42fb8123022e06940348183206a27c2034c05300aa295a032c82512c10166511806712c9012e51484ef1481012613f8018804302fc024802500962ad477787890c52150419b801907522764267820d19fe00841fc8ec906aa0dbc187869700b202dc2f883e7147601840328705040a) (q (ReplayFast.packedGroup 6 0xa740d3810900760a543a88777004e012c7a580ed029d012e1068984804f009c5d181b911cd009e0138a34808700942468013229214dc6e7803b052a010a020c013004a14dc2468dcf00760a54020804395e603dc021895d01be17dc21c80a71c41010e012848d01ee0314064809e8083004c012807f0122010429b848d1b9e032c78685410ad61c0414a8ba300760a2478a833f011e133408488c7034a05940258043129d012e46a8963215e06e2021cba3008606e446940438ea220140258954808300ec14e893c805f3c5419f8f0f118d004e012848d1b61003601280010a6e123414a80e3001a373c0ba91110bee05a46a181b2801b009424685371b9e0a74040805914750006000800d004a034c46183330422009468781431e2a04241998d0d12420a241508c61129a02fc021856b0e02004a006c0250002167c4618001077a0ccc0128d010a62343c4908177008202e458a8123001a3b241f1801518c20d541a9835707ae08841878d2b01e601f43608102801b08440124001842a0094461803b052a00040178493034e069403780fd001a10d40b481830b3638e4007804d034602c2017c001118600bc037c03b034a05dc02a80c0805f000446182890542009401d8295034a05dc07e8183001e01bc2b580770e0246140698127004a097c2fd8551052a189c021802f077a0294119831b089226e40ee406f918600940bb8001007606940a1828905420a7414a8627017e034c09389d9008600bc1de80a1014a01bc11981ab0dba0824382831b0d3626144df89c6817f0a543138109053a02fc25e80d50086452402c80ed19aa07945f540d5852a004c1de820b014902fe14a86270212009401d8f1901b2149c02183bd0142026c5d18391037a1d446799005150101be25e829d035a03d401d8295014a0ef405082330dba30fc0d5802f0636112413682a71372263c3d18797048e3012000c0011185010e3ca80be802f4144129401380760a541de80a101362e8c1c883bf0f461e94679875321e60752000c02502ee04240d28143054200ec14a8063002e0ef405080a50002026c5d190bf0eba33cc3a987a3037a094c293889680030a5401d80250542005c0508063014a15341de800101e60a7414481ad034a059c0a181770a9e14e431485a30246225c11982c70026147c222804304563d8436a86970dda202c3c787ad005f28343a78a00802f0004079802509260a541508627034a059c0bb854f0512005c29c8629005e048c39382c70026147c222804304563d8436a84e100de2f840ef8be8802f0a5415080250c4e2cac000849300760a2414e8063076a06940ae81670a9e005c29a9149223a3c7c2528389088a010c1158499000601ee03d8524802f05dc3ca8017017f01bc5f081d317b9005e07c8d41064a005c115406f83f607946674001852a0a84012862700c606940a181770a9e133c1448dd11b9e01bc2b581070a4e1c0422282110f2a02fc11386c10d8e0354659800117ca07ec669400181b607a45e88bcd00022fb206dcbd303da330206ac2a100760a541de80a10136035405240bf82ee1e540b540439ac61b04271403b854200ec05f8043004a0a7414a8a650a6603c406d88c115da0d2469990530212261404581c10ea22014085856b10021c0454a8a9d1db2287a085c0bf008600ec5328533052a0a7401280db1182414c5768109069234cc4c2808b03821d5c3de8751100a272c07881b70aa611cc24980f501e620b41de8cfb00b208f41af88c700fa10f408184530e022a540af816e81b703c4021803b14ca02fc06d83bd040617947f840f1804a0eac40380f301e21c042b540f1804a154c1d5880701e6370407780bf008600ec5328295130a022c77481e3036e30044618335025a06044a4816b0d821b1c0ed403b8076009206dc0430cb902fe15080bf0086242a05fc0250426393a021c0250086036c40040438086230c06d80250aa637041de8a8d0e0a03c40b0864d0c9202fc1c782950076393c3138ba3077e32c43d2809b0ea6423453d4043808600942a9824b021503c605f864d0389036e05f83bd071e1934012855302c20a54249848d01e6084c416804319f6230c1d5824901b603c4318831f13123fc44874249804a03cc2498df702c219344168649178e079464d8e95039e32b2122cbc703ca326a085c5f7021507765ea8cc903ba3312120c57707ba111a04dc09b11be184c482422983be2efa103c2291785076e19682ab044e08848b5907083af1ac410341d183ae076c64681d1192d076e20c81db1911056e286850f02b508f63ed805883af325464581d7194108ee22b84be84730a5c0574235a30e0d2436b81a5064a16ca118c491004908be11784d709a63042117cc3309aa305a116cc3109aa304a114c1ef177908765df81d31779086e0fd81e5039e30b469f8c2e8433006454042158692230a109c0250a72154c07a80f30bb9042e01280430692042a108c5f7021508364c4877b1249082e3828a8884132a5c52287051529063e5dd818f1899081629c80191da62a020acc61302b102561d48094840326ec7694147815e051a0ffc4d718a907f62a784e509d2143c2b341898a6a438a09eca4b1486279449f86f113ed01c638686bf031201c44b641038a2204f206fc10301bd025e04b8c54800f100400341fb883e) (ReplayFast.packedGroup 6 0x92003c09d004d000e012851b0a26159c291836b0a4209ec00682310926006400b83c1039600ac0039023218202b400187190549000e0128363100e148c1b585210a36144c2b3800d00060da410f81b304fa1b0c1a0833505e6030c00f401984fe009428980170782072c01580930096148c1b585210a36159c00684930042001c11880250a36144c2b386c3118600ac1a08335003236846a9803d02f90066012851b0a26159c37086490a421adc08a81731601001e01280170a360dac29185210a26159c0068493046209ec370800705260a1c04786270c921b7c5508b92800f009437186e50a36144c2b3852306d614840068493002e226c1e081cb0006001c01088c3045601a407e805300e9001e012851b0a26159c1b585230a42003411883630dc61b9413d8493002e226c0e580032046189c15290c1015a201c11586850646083c8d08583003a0614016801915422e2c5c980070b5e357c7fe401f82f2036200ec8c302f201a200bc01d0692009400e851b06d6148c29085130ace003413d80170dc61b9444d80030a2614840d981a5003e130c36a83d90b3a07da00fc5b30ba6431a00bc025003a146c1b585230a42144c2b3800d092608c413d870100061b9437183670e32226c0d281a7028603f4019842b00aa0c9436a8017019a07e40d940178dc61b9444d800306d20d8c09f91010d2a00ac1318575055a0ffc4908f552226005c4308aa1061a2b045c58b6f15ca16c401c801e802f1b8405480a1014a15341cf801701f62b32019c1a7034a03f432785b300660b8c09f401d8102230c01280dd15d60adc28d836b0a4614842898567001a2ab405c82d9165e2c642c9801d03e21dac6b387b10fc237ec590843108562ca43e98b2281030094291836b0a42146c289856704f6230c00684930462000c1b480db01ba2bac055813b0c02098c0408acc81bb065455640db804a148c1b585210a36144c2b3827b11860034249823101b606043648aeb098e08da06dc00306d20dac28d85130a4202ac09d860104c62a8459640d98b222a0206ac02500521c0458340d380ea031a061c0250a9e354c06184e6819700941c38efc8193079c54040139282004c4b040c799ce0092062c5b103fd030606083fd07ad03061ff8436817f002472940998e4235ac7fe408f804a031c0628a81004a03044618d3700fe19b414f80bf013205f414380b701760d14324808f021902ee05d80e7209503160c680248183009406e80c0817f009406e80bf1186030638c8204817f06346cb805f017e031c14380dd030a0f1c1188473013205f469b807f0cda12f431481150a82023c0b9805701d102fe0638185013205f405840b983322c7a058c199031d029e02f8fd2813f44841fd409d83d207640708bd6812302445c181cf157102460f481c91579022e198871906fa1a4c15586d9044e0b8a041c5f704690206392897d00fb020c480407b80f62d4c012407b804a0bec14f80631502152c012807b091611cc51d839100fa24044d880bb15b2020c14b897c80fb009414f807b00c62a0451d807d11ce41a43a88cf3200e167c4cd407d88e602ec1e1890c80f721bc24b802480e712ec080406b80f60682025c53906c60d6c36d83c08093115c01984bf22a5010e5fb8191180500ee10e81fb03ca3222013c02717b20794666402783f6074c5ef400d8e0215841844001804a3bdc000800d009500061de80251dee00ec000802700860a740358295004a01f42a8870d0b3e0f4402480811232010c01d80270df2000414a8073063e25c4502828915b62672040c98b1222284c535831f02b101f6013804314ee010c01d80270e720a540358001053a2e8c10483bf0f4a1d4c845891880d7009429c8f191dee012e02180270002061401d82890c9226e408a8e5f0221010e0128ef7008601ac14e8a3b004a000401d829512a614e45d185350a6e149c8a287a50ea62434845804a80d72a24012854f052a3c34035807794ce184c4c3406b804a153c2b28493052a3c34313806a80df25d425f800f8aea090400783fa80d72f140e781fb03ca32ac64782e11931012e0df898d011629b2021ca8900c60a74020ca3b005f1c1454640278542000427880250096124c0218041005e009c01d829500de0ef4052806b22fa261c26c8cf315221e8c0e1406f8c4e052c267806f177206641a08c6280df06145898fad09d601540bd8daf020a01bc0b58e6b05ce20f4753406f885a3d72035c0430082009c0008295077a029404d917d130e1d7467987530f463f9c0e18a6480b301546d781808097079c0004043852a00bc020806b0002009c1de917d174633cc3d1914504162a32020c0250aa21c341e883bd052a00bc3138043099e00ec0008185004a167c0be800d004e052c0208c568087009429c880301ea3bea020d17d0eba1d4c5d1809b13ae423418f8a14805f0004013829d052a009451d8c3f22fa275c679831f06421e8c4e689e512d2167c0e189ee804f00ec4a940138e0a2592006c0d9004900064618025000200340698025091a3c34009867b0086024404e9149005e05a42fb91528027009424680cb0ad6004c8a480430c1605ac2cb82950d8e089c2eb860d01de01fc02087011e1a150429b8dcf053a0d0c0d2916b206e34a41108143079609f40d6905f053a06b40d281431bae))) (q (q (ReplayFast.packedGroup 6 0x2405585df00b70ffc2be882a802701d400488c301562a0402580810026177c6d783ff1cc235141fc85e70daa1b3c18c87010032001408a807903fe194c56380668027230c07f80090156012c0be8325158e3182004c05b01562a0404b801901ce0024009808b1185025e02d80ab150200842c886c102d1004e02d80ab1502004c000851700ea164456b80210d761b0409790ab02c5004e02d88c300d202ac540805b0b221a5c00c80e70012230c02580810a821b1404b834100260cd469381150ca20b544f2408b89e202040a8405b8116029c055804b02fa2c4c07184eb003200cc02d917f0d9e0c0c36c40e381161f1c05340df800202ac0258828814f02ac0258b130076454c048408b8156029c02580ab02fa230c04583350301022e00080ad022e04bc055804b02fa230c19a84ab003217dc0bb906480b710c402d404f815a013c085800f00b6178436c4067941a019c4f2403d80020d24461803d02ce003c056812f1502229c03cc6c3000a135c629403d8002003c056803d00f204ba032c141176d00f601e8107004100f60b380ab0202317c0328be68063000406b400f801e0524048402981ba1a52007c349014e00a40a4800f01c600a600083490682002424d80df0d861b2438080290062003419a80ab007a015426e83fb0aea022c22b83e70a4a06c46ed408b829202fa01ec0010692037c1a0800909361b0c3648701005200c401e813b0692051201ec0df06920524000800909361c0401480ab01c202fa018c00d01561294093803d011600c43c6415195262a443828a4082930d2405386cd0042037e06f803881cb01bc46140e1835e118407080b9070a08ec07240df801a037a09fc00d0341038e00680e2827b0e840e6822103ad04a60a68bae80cf0adc17684cf063a04f403389628133162c04c4107834a02ac080c1070d6d03be1ba8ad5213a258a073cc9f09aa317a068c06f019f011c0da8a88813f04bc006801c80df0d1c01b80cf00de052404f40cf868e04a2037c0cf00de00dc1a386d3034e06940bc8d09007501be0a48001043201bc07383a102ae0cbc0d381a501fa059401b86bd02f203bc8d7828701a2015c10d815a80ef01dc54440e780de05240008219006e0d1c35e80ef034e069407e8151050e448409f80e7030501be07480470b3610c401b80b7050e01bc0408101038a0912067c0cf085e03a2067c5c5029245ec0674151806e05420a4c347034606940d38001008e03a40bc849a8253069c0bc81a4812302440bf41258256282a03ac07501e9042e056800902920492027c0ad00020024023810b009e230c0db8139024a003c00480471a7e3a540b64125815a00242fa81d081eb0024010407b806638e40c540398012000424d4009846200e4004807b008e230c1a08189016101ee03d804b01ea08c402388c30012017c000807501ba04a411b81cf0bea310a004c00901eb01ec03a80f48013000401c800910de02165338085121900260008231007201ec0d886710472002203ec125031a1c9403e418d824a1c944bf400386b6000a066ce951d160332004cba1154a077c0f78b9f00122e7203dc28b00f5029e06488c280f7254c03d8a8d02d6153403d829f026a011c461823108e61844053416b800221ba007c16b001e05a20b3c701004105060ca8140808f02b42fa804682b72e940e98ba6808f011c03a8349013f1b5c36c8ee1035a193a003c00702d6069402a8d7a808f02ac03a80dd00ea013c056809f0bc2011a04fc075015a037c0ad809f0349056e2fa864f00ea02b40b3815a831301d42fa86d7064a193c6b4822b0516389a0adc3fb1c3a15f42ba815b068611d204fc3430156056406e818d0312067c356809e827311cc0ce812f9512299c23e886e823f0824461814b0025039e85080e680df03740d5801e809301240974009860a02ac0378139001600241fd82f70aea0f8425b811e80df01bc3ca416da18605b20bfcbc303ca325a05fc207039e07ec6464091839e08a2007c00f017e34fa007c1b7060a042c3808029094a02ac04e80910a4a003c1f28975001205fa0dbc05b07c20f8c2ba8fbb02d106d63828a3a835b34240d341ab801a0f820d1c00d0156068601b801e833b01d40104199806e1b5a0bfc09d02fe0244005887e83232e8c84e408b801a06d46914025811600920c6c1fd00490626100802482ff0624012417182e200920bcc17f004905de0ce802480f301e4012404f809e0092038c071004905d612e8024827304e4012411f823e0092094c129004905ce4258024817b02f4012416f85860092083c107004901860308024805b00b401241619e6a00920afc9d90049057644a802482b318a4012414f96120092093c3270049048e125802482233afc0124045808a0092086cb490049042e5a18024820b167c012410387da0092080c5fb004903ee55a802481f327c401240f79566009207ac661004903ce3cc802481e3370401240efa3360092074cd970049039e7fc802481c7373c01240e19d92009206fced300490376767802481b73c6401240cd9bee009205cc7ff004902b66e180248157153c012409d8a6a0092040c551004901d638a80248097154c012403989160092019c4850049009e3868024804315ac012401f8ace009200ec565004900662af8024802f14e4012400d8a6e) (ReplayFast.packedGroup 6 0x36c00580030c4e00540238993026e354c86080a8802b01d4000816b0c4e050c46185f7066a193c0c08e39158e1a5c0cd8051218201340544003801205ac005802d001e005c00e8039004e06bc1c380c7019603f40698053000617dc12d822a8007002407e801f00c2000c36686c30c9e005408183411ac90056004817d1f5a0bfc17e85df097201aa005c0550016032c07e80d2801705ac0048055002e007400780390856009c00f802d00c2000c00586c9002a00d46d7804f017100d60b58009000200b40d7801701e61374581804a802b05ac01683351bb5002e004816b000201d4007862700aa0c9400b801d007210bc01688c3004e036c0d78061000600940c086d501fa3bac6d783f309ba14943b2805b002a002c015902501520d5415280a520c2028200ac16b0012000400b801d005a005422c823f218e012a007c16b0012005c00e802d00c2000c09180e11186003c05f8e950075003e0b5805f001e2ac4037402782d600b446180251476009c01f802500c2299c000807502d600d40218987054a070c043874901f100d606380a302e201fc049816b141e336c18f87a30e66201405a8ed909422a02013c16b0012005c00e802d00c2000c07b80e100ad001e012803500ee001c0138a3c800f01dc01a8007121e009e06d8133004e018c082816f1bea04c472d800d1bda00e400c9016800f01dc01a8049001200040c280070246018401b815d00e629d201bc03702d5012601a8077000e01844618009024601241a48019034e009c084807300ce26da024c00902d6048c01bc0f9016a09e41e1816114e9001e0078037118600246998059036201840018007034e024401d800d0092007201bc16b0012003c0d8806100be01f401c800d00f2036c5dd81e703520c7c5588a811ebe00dc0368a1680fb05ac02f8bc080ef243401a802500ee28ea03cc009001a007c09186c100f20bbc89640798012048c04840078012230c01c8d3301e206dc003407782d6002403a8375213a1e9c3a387a3100a0e4c0a986e700c2299c091800f00f2230c02f80eb016a33ec07c83ab137a192450781c500ed01e60ab8d331072283a03bc31f1909018603a8001001211cc04f4035921a018401a8953011a009485f8cf30f462b5451d4061806a2a3406d8133004e003403040359186002403b8123006a24344a98025019228ec0048ad506ea1e8c3d28ff50ea612948458a7a80ef00d4486816b004a254c51d808514ce0e7c0f5403591862a340138063020a2a040be803480b3002402c40378012003400e8037012202fc26e8e9e80e716f40b58153123901be0b5805f1775019e53a890500ea29940128a3106ea055408c4061803200e202dc0750c0a190a02cc50118c2078202bc0bf019a00ea027c0011051012e00b87ee808f01d403b404380ea2a2201ec67d00e5000e0018b26806f000c06a402d80de00b2012c345004900d60958c5e804b002401b80dd050e0092019c00100ad00960048035033200947138037006605d41928a56804b03946e38009006e00d40cc86d9004a0564037813b21860b7c1438217045500d62fb80338066002401b8159021a013a019c0010066126c0744033801204fa012c06f1186002401b80250d620664698806d001201bc01b8159004a04f409040258012039401b802502ea0322012c037006603d401240338012000401b8159220a02ba012c037220a00240008033004a0394082803702b200f40848a810c4e00d4021886f014a026c0508af50eba1d4c0dd8a66807b0024019802501ca00dc0ac8a810c4e00d405980a102962fc40cb8bf4806b000403e4033801200dc0ac806f02e602f4096402581ca0604004806f162600dc0ac811b004a3072009c0dd001302ac5408075000221bc00480e503ce0004009800901ca012c0198035011e00f40588a67052602dc0a38725017500f600480e502f2060201ac3450011004e07480098012012c4a94009800200f40408035026a02ac0048219008e2a0402580130446403c67987a300b2242c77180ef01d9016600480d10079004e0008059007a00240238081006a192402580d700b61c14087801280b7000402c803d006a02ac00482190096150467889a511ce0dd402b8cf680b3000401e8081006a0024023885310da1b7c382808d210900f60408a8c806b0204546839f0012150401a8a3b007a016456a403d800228ec01a80ab150241fc1cf800904321504478803d00b31e8c679808d03a900f600080ab0432146c8a2819106e202544764035819e002200cc0fb0105004e0768c26801302ac02580591cbe0024009805b00b2003c461850d0a2e00f421584c3003202240048059001e004c02d803d085602b425880ab1502012c04086bf000a031408f81ff175e313c6898034807b003c7dc803c80b3002446180ab00960164034405b8026002446180ab0a1a145c2e29193085a0ffc26180550d9601a2009c01300b6018400488c30156019c0c0818721860ffc6a285e70da9019e1a0801280c3002446180ab0096018408e817b068201a202dc0130012230c055804b00b6018408e82d902f601a202dc013118602ac025805b16263eb460e818080b703fc16c80688027230c033813b01fe004c00480ab00aa016a033c013118614340338193038e060407f800f0d9203ec06f40678026)) (q (ReplayFast.packedGroup 4 0x303400785bf1c6e00f460440058012000c380800d0bee1b5c00a86070dea1a9c018802500660004002801f14ce04143708027099e08ac003825b04b207d4010807b0182004424c836d1592114456f4001801a17dc0028001004e133c6a1822f045a193c35f807a801300342fb80050002009c26780030e02053c0b786bf006200cc0048d43045a01ec3274009804a000c380814f0d7e1a8400685f7003608ac00381f50011006e35f801a805704ac013400d800a00e40b38002800b000c380800d000900a6001802f0085009e021802500062a0403180408047018c082817c801300240144001800204e200fc0751c59007603a8070802f00040ae401580ea3e9a007c0091ed5002e02e816a800f01d400082a4800b002400f400382d6001c01688c3000600540348009000201d40b5802d001e230c0018017003a00e407f842b085e002c013801f0d921b0c002802307ea1adc25680d30c4e0d0406191130056011c054402382d62a0409281ff175e316c62780c500ba008a00ac009000e000c00b801f002a1b0c27480d8802b05ac003800b000600b44618027004a005449e8935063e063a00ac16b000e00b4461800301622ebc0b5800b005a07ca005c16b005a230c001833500d1000e004807502d60004016800f1186005c00e8039004e) (ReplayFast.packedGroup 3 0x401280291475000600187010002001c00685f7008a18fc08983490009001e0018001001a1c040228277036600160018701004e230c278801314f5000600680030e0200048c38005001a17dc001870100021b640128027230e0d044618007043e08941218009029a04a40ca800b0022057c007401180ca24ec61b85b50131003e0018701002604ea004c105141d00060018701001a00640008005802e008a000cdf5001200342fb8105004e133c0018701006200cc000800502ce1afc1a48341003a044411788c3013a0d8421585cb00561fdc60b8c15181e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24638 : (runProg 6 (evenMask 217) (s24638,get4 s24638 0) p24638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h62 h68 h80 h84 h88 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4641 u39 39) u62 62) u103 103) u126 126)
  have u81 := (R (R (R (R Z4642 u39 39) u62 62) u103 103) u126 126)
  have u33 := (R (R (R (R Z4643 u39 39) u62 62) u103 103) u126 126)
  have u97 := (R (R (R (R Z4644 u39 39) u62 62) u103 103) u126 126)
  have good : Claims4 f s24638 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z934 u81 81),(R (R Z5672 u39 39) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1818,(R (R Z6945 u16 16) u80 80),Z1818,Z1818⟩,(R u113 Z2713 113)⟩,⟨⟨Z255,(R (R Z4913 u39 39) u103 103),Z255,Z255⟩,⟨(R u88 Z1229 88),(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2048,(R (R Z7435 u16 16) u80 80),Z2048,Z2048⟩,(R u113 Z2933 113)⟩,⟨⟨(R u65 Z441 65),(R (R Z5157 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R (R Z6236 u16 16) u80 80),Z1394,Z1394⟩,(R (R u44 Z2266 44) u60 60),Z3264⟩,⟨⟨Z563,Z5480,Z563,Z563⟩,⟨(R u93 Z1529 93),Z6600,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3536⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4743 u39 39) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z5704,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1834,(R (R Z7074 u16 16) u80 80),Z1834,Z1834⟩,(R Z2781 u126 126)⟩,⟨⟨Z288,Z4991,Z288,Z288⟩,⟨(R u88 (R u84 Z1246 84) 88),Z5938,(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨(R u45 Z2084 45),(R (R Z7462 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3026 124)⟩,⟨⟨Z495,Z5211,Z495,Z495⟩,⟨Z1425,(R (R Z6312 u16 16) u80 80),Z1425,Z1425⟩,(R u109 Z2323 109),Z3318⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5530 u62 62) u126 126),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1580 93),(R Z6725 u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2554 113),Z3613⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4811 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1091 u81 81),(R (R Z5736 u62 62) u126 126),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 Z1905 109),(R (R Z7194 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2831⟩,⟨⟨(R Z326 u39 39),(R (R Z5032 u39 39) u103 103),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1322,(R Z6012 u68 68),Z1322,Z1322⟩,⟨Z2182,Z7692,Z2182,Z2182⟩,(R u124 Z3083 124)⟩,⟨⟨Z511,(R (R Z5266 u62 62) u126 126),Z511,Z511⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6368,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,Z2382,Z3385⟩,⟨⟨Z696,(R (R Z5570 u62 62) u126 126),Z696,Z696⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R (R Z6785 u16 16) u68 68) u80 80),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u49 Z2591 49),Z3677⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4868 u39 39) u103 103),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1137 88),(R (R Z5788 u62 62) u126 126),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1963,Z7323,Z1963,Z1963⟩,Z2867⟩,⟨⟨Z357,Z5098,Z357,Z357⟩,⟨Z1354,Z6136,Z1354,Z1354⟩,Z2235,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z544,(R (R Z5308 u62 62) u126 126),Z544,Z544⟩,⟨(R u93 Z1491 93),Z6516,(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2475,Z3464⟩,⟨⟨(R Z772 u80 80),(R (R Z5623 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1759 u97 97),(R Z6851 u68 68),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R (R Z2653 u20 20) u60 60),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5680 u39 39) u103 103),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1822,Z7037,Z1822,Z1822⟩,(R u113 Z2726 113)⟩,⟨⟨Z264,(R (R Z4929 u39 39) u103 103),Z264,Z264⟩,⟨(R u88 (R u84 Z1233 84) 88),(R (R (R (R Z5833 u39 39) u62 62) u103 103) u126 126),(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z2069,(R (R Z7444 u16 16) u80 80),Z2069,Z2069⟩,Z2966⟩,⟨⟨Z459,(R (R Z5166 u39 39) u103 103),Z459,Z459⟩,⟨Z1403,Z6256,Z1403,Z1403⟩,(R u45 Z2310 45),Z3284⟩,⟨⟨Z568,(R (R Z5487 u39 39) u103 103),Z568,Z568⟩,⟨(R Z1552 u126 126),Z6616,(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u49 Z2525 49),Z3566⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4751,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R Z5715 u62 62) u126 126),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u44 Z1838 44),(R (R Z7080 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R Z2785 u126 126)⟩,⟨⟨Z294,(R (R Z5004 u39 39) u103 103),Z294,Z294⟩,⟨(R u29 Z1261 29),(R Z5964 u68 68),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2116 109),(R (R Z7467 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3031 124)⟩,⟨⟨Z499,(R (R Z5227 u39 39) u103 103),Z499,Z499⟩,⟨(R u84 Z1441 84),(R (R Z6328 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u45 Z2330 45),Z3324⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5540 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1590 93),(R (R (R Z6749 u16 16) u68 68) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2558 113),Z3618⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4830 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1113,(R (R Z5748 u62 62) u126 126),Z1113,Z1113⟩,⟨Z1924,(R (R Z7201 u16 16) u80 80),Z1924,Z1924⟩,(R Z2837 u103 103)⟩,⟨⟨Z332,(R (R Z5045 u62 62) u126 126),Z332,Z332⟩,⟨Z1329,Z6030,Z1329,Z1329⟩,⟨(R Z2186 u108 108),Z7708,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z3091 124)⟩,⟨⟨Z518,Z5281,Z518,Z518⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6408,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u45 Z2394 45),Z3397⟩,⟨⟨(R Z720 u80 80),(R (R Z5586 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1655 u80 80),(R (R (R Z6791 u16 16) u68 68) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2612 113),Z3756⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4876 u39 39) u103 103),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1164,(R (R Z5795 u39 39) u103 103),Z1164,Z1164⟩,⟨Z1972,(R (R Z7398 u16 16) u80 80),Z1972,Z1972⟩,(R u88 Z2876 88)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5113 u62 62) u126 126),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1358,Z6164,Z1358,Z1358⟩,(R Z2239 u108 108),Z3216⟩,⟨⟨Z548,(R (R Z5441 u62 62) u126 126),Z548,Z548⟩,⟨(R u93 Z1497 93),Z6536,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R Z2485 u80 80),Z3489⟩,⟨⟨Z900,(R (R Z5636 u62 62) u126 126),Z900,Z900⟩,⟨(R Z1763 u97 97),(R Z6869 u68 68),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u124 (R u84 Z2663 84) 124),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z971 84),(R (R Z5686 u39 39) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u44 Z1826 44),Z7059,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2747⟩,⟨⟨Z277,(R (R Z4958 u39 39) u103 103),Z277,Z277⟩,⟨(R u88 Z1237 88),(R (R Z5848 u62 62) u126 126),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2073,(R (R Z7451 u16 16) u80 80),Z2073,Z2073⟩,(R u124 Z2987 124)⟩,⟨⟨Z475,Z5172,Z475,Z475⟩,⟨Z1409,Z6280,Z1409,Z1409⟩,(R u109 Z2315 109),Z3298⟩,⟨⟨(R u44 Z575 44),(R (R Z5501 u62 62) u126 126),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1556 29),Z6668,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2530 49),Z3581⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4761,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1051 29),(R (R Z5723 u62 62) u126 126),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1856,Z7137,Z1856,Z1856⟩,Z2796⟩,⟨⟨Z298,(R (R Z5013 u39 39) u103 103),Z298,Z298⟩,⟨(R u93 Z1292 93),(R Z5980 u68 68),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,(R (R Z7479 u16 16) u80 80),Z2136,Z2136⟩,(R u124 Z3035 124)⟩,⟨⟨Z503,(R (R Z5239 u39 39) u103 103),Z503,Z503⟩,⟨(R u124 Z1446 124),(R (R Z6341 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u45 Z2336 45),Z3335⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5551 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1594 93),(R Z6766 u68 68),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2577 49),Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4850,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1118 u24 24),Z5757,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1943,(R (R Z7298 u16 16) u80 80),Z1943,Z1943⟩,Z2845⟩,⟨⟨Z347,Z5064,Z347,Z347⟩,⟨Z1341,Z6068,Z1341,Z1341⟩,⟨(R u44 Z2192 44),Z7742,(R u44 Z2192 44),(R u44 Z2192 44)⟩,(R u124 Z3100 124)⟩,⟨⟨Z531,(R (R Z5288 u39 39) u103 103),Z531,Z531⟩,⟨(R u29 Z1483 29),Z6428,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2411 109),Z3451⟩,⟨⟨(R Z745 u16 16),Z5604,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1736 u33 33),(R Z6813 u68 68),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2616 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4882 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1170 u24 24),(R (R Z5805 u62 62) u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1976,(R (R Z7413 u16 16) u80 80),Z1976,Z1976⟩,(R u88 Z2885 88)⟩,⟨⟨Z383,(R (R Z5130 u39 39) u103 103),Z383,Z383⟩,⟨Z1369,Z6192,Z1369,Z1369⟩,(R u44 Z2246 44),Z3237⟩,⟨⟨Z555,Z5448,Z555,Z555⟩,⟨(R u29 Z1501 29),Z6564,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2492 49),Z3503⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5653,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1789 u33 33),Z6901,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u124 (R u84 Z2669 84) 124),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z5694,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1830,(R (R Z7068 u16 16) u80 80),Z1830,Z1830⟩,Z2770⟩,⟨⟨Z284,Z4980,Z284,Z284⟩,⟨(R u88 Z1242 88),(R (R Z5864 u62 62) u126 126),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R Z2078 u103 103),(R (R Z7456 u16 16) u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z3012⟩,⟨⟨Z488,(R (R Z5181 u62 62) u126 126),Z488,Z488⟩,⟨Z1413,(R (R Z6296 u16 16) u80 80),Z1413,Z1413⟩,(R u109 Z2319 109),(R u124 Z3309 124)⟩,⟨⟨(R u44 Z585 44),Z5521,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1566 29),Z6704,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2550 113),Z3591⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4780,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),(R (R Z5728 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1869 u68 68) u108 108),Z7175,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,Z2815⟩,⟨⟨Z305,Z5025,Z305,Z305⟩,⟨Z1309,(R Z5998 u68 68),Z1309,Z1309⟩,⟨Z2171,(R (R Z7485 u16 16) u80 80),Z2171,Z2171⟩,Z3051⟩,⟨⟨Z507,(R (R Z5256 u62 62) u126 126),Z507,Z507⟩,⟨(R u84 Z1450 84),(R (R Z6346 u16 16) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u109 Z2359 109),Z3352⟩,⟨⟨(R Z692 u16 16),(R (R Z5560 u39 39) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6774 u68 68),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2587 49),Z3649⟩⟩,⟨⟨⟨Z146,Z4859,Z146,Z146⟩,⟨(R u88 Z1132 88),(R (R (R (R Z5766 u39 39) u62 62) u103 103) u126 126),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1954,(R (R Z7303 u16 16) u80 80),Z1954,Z1954⟩,(R Z2862 u24 24)⟩,⟨⟨(R Z351 u103 103),Z5089,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1349,Z6096,Z1349,Z1349⟩,⟨Z2209,Z7816,Z2209,Z2209⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z539,Z5299,Z539,Z539⟩,⟨(R u93 Z1487 93),Z6444,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2424 109),Z3456⟩,⟨⟨Z750,Z5611,Z750,Z750⟩,⟨Z1752,(R Z6840 u68 68),Z1752,Z1752⟩,(R Z2649 u60 60),Z3767⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4903 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1184 88),(R (R Z5819 u39 39) u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2044,(R (R Z7418 u16 16) u80 80),Z2044,Z2044⟩,Z2916⟩,⟨⟨(R u1 Z408 1),(R (R Z5146 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,Z6216,Z1380,Z1380⟩,(R u44 Z2253 44),Z3259⟩,⟨⟨Z559,(R (R Z5462 u62 62) u126 126),Z559,Z559⟩,⟨(R u29 Z1506 29),Z6584,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2508 113),Z3528⟩,⟨⟨(R u84 Z923 84),(R (R Z5661 u62 62) u126 126),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6936 u16 16) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2681,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,Z5673,Z936,Z936⟩,⟨Z1819,Z6987,Z1819,Z1819⟩,(R u113 Z2714 113)⟩,⟨⟨Z261,(R (R Z4919 u62 62) u126 126),Z261,Z261⟩,⟨(R u88 Z1230 88),(R (R Z5827 u39 39) u103 103),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2050,(R (R Z7436 u16 16) u80 80),Z2050,Z2050⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z446 65),Z5161,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,Z6240,Z1396,Z1396⟩,(R (R u44 Z2267 44) u60 60),Z3272⟩,⟨⟨Z564,(R (R Z5481 u39 39) u103 103),Z564,Z564⟩,⟨(R u93 Z1531 93),Z6606,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2522,Z3538⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4744,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1024 84),(R (R Z5707 u62 62) u126 126),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u44 Z1835 44),(R (R Z7076 u16 16) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R Z2782 u126 126)⟩,⟨⟨Z290,Z4992,Z290,Z290⟩,⟨(R u88 Z1247 88),Z5946,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u45 Z2096 45),(R (R Z7463 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u124 Z3028 124)⟩,⟨⟨Z496,Z5213,Z496,Z496⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z6316 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2325 109),Z3320⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z5531,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u93 Z1581 93),(R (R (R Z6733 u16 16) u68 68) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2555 113),Z3614⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4812,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z5739,Z1095,Z1095⟩,⟨(R u109 Z1906 109),(R (R Z7196 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2834 u103 103)⟩,⟨⟨Z328,(R (R (R (R Z5034 u39 39) u62 62) u103 103) u126 126),Z328,Z328⟩,⟨Z1325,(R Z6016 u68 68),Z1325,Z1325⟩,⟨(R Z2183 u108 108),Z7697,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z3085 124)⟩,⟨⟨Z512,Z5268,Z512,Z512⟩,⟨(R u124 Z1455 124),Z6388,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u45 Z2383 45),Z3390⟩,⟨⟨Z714,(R (R Z5575 u62 62) u126 126),Z714,Z714⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R (R Z6787 u16 16) u68 68) u80 80),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,(R u113 Z2602 113),Z3679⟩⟩,⟨⟨⟨Z163,Z4872,Z163,Z163⟩,⟨Z1146,(R (R Z5789 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1967,Z7348,Z1967,Z1967⟩,Z2869⟩,⟨⟨Z360,(R (R Z5100 u62 62) u126 126),Z360,Z360⟩,⟨Z1355,Z6148,Z1355,Z1355⟩,(R Z2236 u108 108),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z545,Z5309,Z545,Z545⟩,⟨(R u93 Z1492 93),Z6520,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R Z2482 u108 108),Z3465⟩,⟨⟨(R Z773 u80 80),(R (R Z5626 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1760 u97 97),(R Z6857 u68 68),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R (R Z2654 u20 20) u60 60),Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5681 u39 39) u103 103),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u44 Z1823 44),(R (R Z7053 u16 16) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2731⟩,⟨⟨Z267,Z4933,Z267,Z267⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (R Z5834 u39 39) u103 103),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z2070,(R (R Z7445 u16 16) u80 80),Z2070,Z2070⟩,(R u124 Z2975 124)⟩,⟨⟨Z466,(R (R Z5168 u39 39) u103 103),Z466,Z466⟩,⟨Z1406,Z6260,Z1406,Z1406⟩,(R u45 Z2312 45),(R u124 Z3295 124)⟩,⟨⟨(R u44 Z569 44),Z5488,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1553,Z6656,Z1553,Z1553⟩,(R u49 Z2526 49),Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4755,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 (R Z1039 u68 68) 84),(R (R Z5717 u39 39) u103 103),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1845,(R (R Z7081 u16 16) u80 80),Z1845,Z1845⟩,(R Z2786 u126 126)⟩,⟨⟨Z295,Z5008,Z295,Z295⟩,⟨(R u93 Z1281 93),(R Z5968 u68 68),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3032 124)⟩,⟨⟨Z500,Z5231,Z500,Z500⟩,⟨Z1442,(R (R Z6330 u16 16) u80 80),Z1442,Z1442⟩,(R u45 Z2331 45),Z3325⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5541,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),(R Z6751 u68 68),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2574,Z3619⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4831,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1114,Z5749,Z1114,Z1114⟩,⟨Z1936,(R (R Z7294 u16 16) u80 80),Z1936,Z1936⟩,(R Z2838 u103 103)⟩,⟨⟨Z334,(R (R Z5052 u62 62) u126 126),Z334,Z334⟩,⟨Z1330,Z6036,Z1330,Z1330⟩,⟨Z2187,Z7711,Z2187,Z2187⟩,(R u124 Z3093 124)⟩,⟨⟨Z519,(R (R Z5283 u62 62) u126 126),Z519,Z519⟩,⟨(R u29 Z1468 29),Z6412,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2395 45),Z3410⟩,⟨⟨(R Z721 u80 80),Z5588,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1712,(R (R (R Z6792 u16 16) u68 68) u80 80),Z1712,Z1712⟩,(R u113 Z2613 113),Z3758⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4877 u39 39) u103 103),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1165,Z5796,Z1165,Z1165⟩,⟨Z1973,(R (R Z7402 u16 16) u80 80),Z1973,Z1973⟩,(R u88 Z2879 88)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5117,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1359,(R (R Z6176 u16 16) u80 80),Z1359,Z1359⟩,(R Z2240 u108 108),Z3229⟩,⟨⟨Z550,Z5442,Z550,Z550⟩,⟨(R u93 Z1498 93),Z6540,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R (R Z2486 u80 80) u108 108),Z3495⟩,⟨⟨Z901,(R (R Z5641 u62 62) u126 126),Z901,Z901⟩,⟨Z1765,(R Z6874 u68 68),Z1765,Z1765⟩,(R u124 Z2665 124),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,Z5687,Z979,Z979⟩,⟨(R u44 Z1827 44),Z7060,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2750⟩,⟨⟨Z281,(R (R Z4964 u62 62) u126 126),Z281,Z281⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R Z5852 u62 62) u126 126),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2074,(R (R Z7452 u16 16) u80 80),Z2074,Z2074⟩,(R u124 Z2988 124)⟩,⟨⟨Z478,Z5174,Z478,Z478⟩,⟨Z1410,Z6284,Z1410,Z1410⟩,(R u109 Z2316 109),Z3300⟩,⟨⟨Z579,(R (R Z5504 u62 62) u126 126),Z579,Z579⟩,⟨(R u29 Z1557 29),Z6676,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2531 49),Z3582⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4766 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1057 29),(R (R Z5725 u39 39) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1865 u108 108),Z7143,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2802⟩,⟨⟨Z299,Z5014,Z299,Z299⟩,⟨(R u93 Z1293 93),(R Z5988 u68 68),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2150 44),(R (R Z7481 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3037⟩,⟨⟨Z504,(R (R Z5245 u62 62) u126 126),Z504,Z504⟩,⟨(R u84 Z1447 84),(R (R Z6342 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u45 Z2338 45),Z3337⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5553,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1595 93),(R Z6770 u68 68),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2578 49),Z3642⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4851 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1119 u24 24),(R (R Z5761 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1946,(R (R Z7299 u16 16) u80 80),Z1946,Z1946⟩,Z2846⟩,⟨⟨(R Z348 u103 103),(R (R Z5065 u39 39) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1342,Z6080,Z1342,Z1342⟩,⟨(R u44 Z2197 44),Z7743,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z535,(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126),Z535,Z535⟩,⟨(R u93 Z1484 93),Z6432,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2412 109),Z3452⟩,⟨⟨(R Z746 u16 16),(R (R Z5606 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1749,(R Z6834 u68 68),Z1749,Z1749⟩,(R u113 Z2617 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4887 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1172 u24 24),(R (R Z5812 u62 62) u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2030,(R (R Z7414 u16 16) u80 80),Z2030,Z2030⟩,(R u88 Z2886 88)⟩,⟨⟨(R u88 Z389 88),(R (R Z5136 u62 62) u126 126),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1370,Z6200,Z1370,Z1370⟩,(R u44 Z2247 44),Z3246⟩,⟨⟨Z556,(R (R Z5452 u62 62) u126 126),Z556,Z556⟩,⟨(R u29 Z1502 29),Z6568,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3505⟩,⟨⟨(R Z908 u17 17),Z5654,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1799,Z6912,Z1799,Z1799⟩,(R u124 Z2671 124),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4740,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1017 84),(R (R Z5696 u62 62) u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,(R (R Z7069 u16 16) u80 80),Z1831,Z1831⟩,Z2772⟩,⟨⟨Z285,Z4981,Z285,Z285⟩,⟨(R u88 Z1243 88),(R (R Z5868 u62 62) u126 126),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R Z2079 u103 103),(R (R Z7457 u16 16) u80 80),(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z3018⟩,⟨⟨Z489,(R (R Z5188 u62 62) u126 126),Z489,Z489⟩,⟨Z1414,(R (R Z6298 u16 16) u80 80),Z1414,Z1414⟩,(R u109 Z2320 109),Z3310⟩,⟨⟨Z594,(R (R Z5524 u39 39) u103 103),Z594,Z594⟩,⟨(R u29 Z1567 29),(R (R (R Z6716 u16 16) u68 68) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2551 113),Z3594⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4782 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),(R (R (R (R Z5730 u39 39) u62 62) u103 103) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1870 u68 68) u108 108),Z7180,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,Z2818⟩,⟨⟨Z308,(R (R Z5027 u62 62) u126 126),Z308,Z308⟩,⟨Z1316,(R Z6000 u68 68),Z1316,Z1316⟩,⟨Z2172,(R (R Z7486 u16 16) u80 80),Z2172,Z2172⟩,(R u124 Z3079 124)⟩,⟨⟨Z508,Z5257,Z508,Z508⟩,⟨Z1451,(R (R Z6348 u16 16) u80 80),Z1451,Z1451⟩,(R u109 Z2360 109),Z3355⟩,⟨⟨(R Z693 u16 16),(R (R Z5562 u39 39) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1628 u24 24),(R (R (R Z6782 u16 16) u68 68) u80 80),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u49 Z2588 49),Z3651⟩⟩,⟨⟨⟨Z148,(R (R Z4860 u39 39) u103 103),Z148,Z148⟩,⟨(R u88 Z1133 88),(R (R Z5767 u39 39) u103 103),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1956,(R (R Z7304 u16 16) u80 80),Z1956,Z1956⟩,(R Z2864 u24 24)⟩,⟨⟨(R Z352 u103 103),Z5091,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1350,Z6104,Z1350,Z1350⟩,Z2229,Z3105⟩,⟨⟨Z541,(R (R Z5301 u62 62) u126 126),Z541,Z541⟩,⟨(R u93 Z1488 93),Z6496,(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2435,Z3460⟩,⟨⟨Z767,(R (R Z5615 u62 62) u126 126),Z767,Z767⟩,⟨Z1753,(R Z6842 u68 68),Z1753,Z1753⟩,(R (R Z2650 u20 20) u60 60),Z3773⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4904,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1190,(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126),Z1190,Z1190⟩,⟨Z2045,(R (R Z7419 u16 16) u80 80),Z2045,Z2045⟩,(R u113 Z2921 113)⟩,⟨⟨Z429,(R (R Z5149 u39 39) u103 103),Z429,Z429⟩,⟨Z1383,Z6220,Z1383,Z1383⟩,(R u44 Z2255 44),Z3260⟩,⟨⟨Z560,Z5463,Z560,Z560⟩,⟨(R u29 Z1508 29),Z6588,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2511 113),Z3531⟩,⟨⟨Z926,Z5662,Z926,Z926⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6938 u16 16) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u49 Z2682 49),Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z953,Z5674,Z953,Z953⟩,⟨(R u44 Z1820 44),Z6988,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u113 Z2719 113)⟩,⟨⟨Z262,Z4925,Z262,Z262⟩,⟨(R u88 Z1231 88),(R (R Z5828 u39 39) u103 103),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2067,(R (R Z7440 u16 16) u80 80),Z2067,Z2067⟩,Z2942⟩,⟨⟨(R u65 Z447 65),(R (R Z5163 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,Z6244,Z1400,Z1400⟩,(R u45 Z2297 45),Z3273⟩,⟨⟨Z565,(R (R Z5484 u39 39) u103 103),Z565,Z565⟩,⟨(R u93 Z1532 93),Z6608,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2523 49),Z3540⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4747,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R Z5709 u39 39) u103 103),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u44 Z1836 44),(R (R Z7077 u16 16) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2783⟩,⟨⟨Z291,(R (R Z5000 u62 62) u126 126),Z291,Z291⟩,⟨(R u88 Z1251 88),(R Z5956 u68 68),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u109 Z2110 109),(R (R Z7464 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3029 124)⟩,⟨⟨Z497,(R (R Z5214 u39 39) u103 103),Z497,Z497⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z6318 u16 16) u80 80),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R u109 Z2328 109),Z3321⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z5534 u39 39) u103 103),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1582 93),(R Z6738 u68 68),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2556 113),Z3615⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4818 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1102,(R (R Z5741 u62 62) u126 126),Z1102,Z1102⟩,⟨(R u109 Z1917 109),(R (R Z7197 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2835⟩,⟨⟨Z329,(R (R Z5035 u39 39) u103 103),Z329,Z329⟩,⟨Z1327,(R Z6020 u68 68),Z1327,Z1327⟩,⟨(R Z2184 u108 108),Z7701,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z3087 124)⟩,⟨⟨Z513,(R (R Z5275 u62 62) u126 126),Z513,Z513⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6392,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u45 Z2385 45),Z3393⟩,⟨⟨(R Z718 u80 80),(R (R Z5579 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u88 Z1647 88),(R (R (R Z6788 u16 16) u68 68) u80 80),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u113 Z2604 113),Z3729⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4874 u62 62) u126 126),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1148,(R (R Z5792 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1969,Z7362,Z1969,Z1969⟩,(R u88 Z2870 88)⟩,⟨⟨Z366,Z5101,Z366,Z366⟩,⟨Z1356,Z6152,Z1356,Z1356⟩,(R Z2237 u108 108),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z546,(R (R Z5312 u62 62) u126 126),Z546,Z546⟩,⟨(R u93 Z1493 93),Z6524,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2483 u80 80) u108 108),Z3467⟩,⟨⟨(R Z774 u80 80),(R (R Z5628 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1761 u97 97),(R Z6858 u68 68),(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2660,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z967 84),(R (R Z5683 u39 39) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1824,Z7055,Z1824,Z1824⟩,Z2734⟩,⟨⟨Z275,(R (R Z4935 u62 62) u126 126),Z275,Z275⟩,⟨(R u88 Z1235 88),(R (R (R (R Z5837 u39 39) u62 62) u103 103) u126 126),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z2071,(R (R Z7447 u16 16) u80 80),Z2071,Z2071⟩,(R u124 Z2976 124)⟩,⟨⟨Z471,(R (R (R (R Z5170 u39 39) u62 62) u103 103) u126 126),Z471,Z471⟩,⟨Z1407,Z6272,Z1407,Z1407⟩,(R u109 Z2313 109),(R u124 Z3296 124)⟩,⟨⟨Z573,(R (R Z5492 u62 62) u126 126),Z573,Z573⟩,⟨(R u29 Z1554 29),Z6660,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2528 49),Z3574⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4757,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),Z5718,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,Z7128,Z1847,Z1847⟩,Z2787⟩,⟨⟨Z296,(R (R Z5010 u62 62) u126 126),Z296,Z296⟩,⟨(R u93 Z1286 93),(R (R (R Z5972 u16 16) u68 68) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R (R Z7475 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3033 124)⟩,⟨⟨Z501,(R (R Z5233 u62 62) u126 126),Z501,Z501⟩,⟨(R u124 Z1443 124),(R (R Z6332 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u45 Z2333 45),Z3327⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5543 u39 39) u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1592 93),(R Z6756 u68 68),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2575,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4836 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1116 u24 24),(R (R Z5752 u62 62) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1937,(R (R Z7296 u16 16) u80 80),Z1937,Z1937⟩,Z2840⟩,⟨⟨Z340,(R (R Z5056 u62 62) u126 126),Z340,Z340⟩,⟨Z1335,(R (R Z6044 u16 16) u80 80),Z1335,Z1335⟩,⟨(R Z2188 u108 108),Z7733,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 Z3096 124)⟩,⟨⟨Z522,Z5284,Z522,Z522⟩,⟨(R u29 Z1470 29),Z6416,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2398 45),Z3422⟩,⟨⟨Z722,(R (R Z5596 u62 62) u126 126),Z722,Z722⟩,⟨Z1723,(R Z6801 u68 68),Z1723,Z1723⟩,(R u113 Z2614 113),Z3759⟩⟩,⟨⟨⟨Z194,(R (R Z4879 u39 39) u103 103),Z194,Z194⟩,⟨Z1167,(R (R Z5800 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1974,(R (R Z7403 u16 16) u80 80),Z1974,Z1974⟩,(R u88 Z2881 88)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5119 u39 39) u103 103),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1360,Z6180,Z1360,Z1360⟩,(R u44 Z2243 44),Z3234⟩,⟨⟨Z551,(R (R Z5446 u39 39) u103 103),Z551,Z551⟩,⟨(R u93 Z1499 93),Z6548,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R Z2487 u80 80) u108 108),Z3496⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z5648 u62 62) u126 126),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z6875 u68 68),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,Z2666,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4734,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z980,(R (R Z5691 u62 62) u126 126),Z980,Z980⟩,⟨Z1828,Z7062,Z1828,Z1828⟩,(R Z2755 u62 62)⟩,⟨⟨Z282,(R (R Z4971 u39 39) u103 103),Z282,Z282⟩,⟨(R u88 (R u84 Z1239 84) 88),(R (R Z5858 u62 62) u126 126),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z2075,(R (R Z7453 u16 16) u80 80),Z2075,Z2075⟩,(R Z2997 u126 126)⟩,⟨⟨Z479,(R (R Z5176 u62 62) u126 126),Z479,Z479⟩,⟨Z1411,Z6288,Z1411,Z1411⟩,(R u109 Z2317 109),(R u124 Z3307 124)⟩,⟨⟨(R u44 Z580 44),(R (R Z5508 u62 62) u126 126),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1564 29),Z6680,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2532 49),Z3585⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4769,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),(R (R Z5726 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z7173 u16 16) u80 80),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,Z2805⟩,⟨⟨Z300,(R (R Z5019 u62 62) u126 126),Z300,Z300⟩,⟨(R Z1304 u81 81),(R Z5992 u68 68),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u44 Z2151 44),(R (R Z7482 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3042⟩,⟨⟨Z505,(R (R Z5250 u39 39) u103 103),Z505,Z505⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z6343 u16 16) u80 80),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u109 Z2356 109),Z3339⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5557 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1604,(R Z6771 u68 68),Z1604,Z1604⟩,(R u49 Z2579 49),Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4855,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1121 u24 24),(R (R Z5762 u39 39) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1948,(R (R Z7301 u16 16) u80 80),Z1948,Z1948⟩,Z2852⟩,⟨⟨(R Z349 u103 103),Z5069,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1343,Z6084,Z1343,Z1343⟩,⟨(R u44 Z2198 44),Z7787,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z536,(R (R Z5291 u39 39) u103 103),Z536,Z536⟩,⟨(R u93 Z1485 93),Z6436,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2420 109),Z3454⟩,⟨⟨(R Z747 u16 16),(R (R Z5609 u39 39) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1750,(R Z6835 u68 68),Z1750,Z1750⟩,Z2626,Z3764⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4896 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1180 88),(R (R Z5816 u62 62) u126 126),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2041,(R (R Z7415 u16 16) u80 80),Z2041,Z2041⟩,(R u49 Z2895 49)⟩,⟨⟨(R u88 Z395 88),Z5139,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1376,Z6204,Z1376,Z1376⟩,(R u44 Z2249 44),Z3255⟩,⟨⟨Z557,Z5453,Z557,Z557⟩,⟨(R u29 Z1503 29),Z6572,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2506 113),Z3506⟩,⟨⟨(R u84 Z920 84),(R (R Z5655 u39 39) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1800,Z6921,Z1800,Z1800⟩,(R u124 (R u84 Z2672 84) 124),Z3850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4741,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1019 84),(R (R Z5700 u62 62) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u44 Z1832 44),(R (R Z7072 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2773⟩,⟨⟨Z286,(R (R Z4983 u39 39) u103 103),Z286,Z286⟩,⟨(R u88 (R u84 Z1244 84) 88),(R (R Z5871 u62 62) u126 126),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨(R Z2080 u103 103),(R (R Z7459 u16 16) u80 80),(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R Z3021 u60 60)⟩,⟨⟨Z491,(R (R Z5192 u62 62) u126 126),Z491,Z491⟩,⟨Z1416,(R (R Z6300 u16 16) u80 80),Z1416,Z1416⟩,(R u109 Z2321 109),(R Z3314 u126 126)⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z5526,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1568 29),(R Z6721 u68 68),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2552 113),Z3595⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4802,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),(R (R Z5731 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,Z7182,Z1871,Z1871⟩,Z2822⟩,⟨⟨Z314,(R (R Z5029 u39 39) u103 103),Z314,Z314⟩,⟨Z1318,(R Z6006 u68 68),Z1318,Z1318⟩,⟨Z2179,(R (R Z7488 u16 16) u80 80),Z2179,Z2179⟩,(R u124 Z3080 124)⟩,⟨⟨Z509,(R (R Z5260 u39 39) u103 103),Z509,Z509⟩,⟨(R u124 Z1452 124),Z6360,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u109 Z2362 109),Z3357⟩,⟨⟨(R Z694 u16 16),(R (R (R (R Z5564 u39 39) u62 62) u103 103) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1629 u16 16),(R (R (R Z6783 u16 16) u68 68) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u49 Z2589 49),Z3672⟩⟩,⟨⟨⟨Z152,Z4864,Z152,Z152⟩,⟨(R u88 Z1134 88),(R (R Z5777 u62 62) u126 126),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1961,(R (R Z7305 u16 16) u80 80),Z1961,Z1961⟩,(R Z2865 u24 24)⟩,⟨⟨Z353,Z5093,Z353,Z353⟩,⟨Z1352,Z6120,Z1352,Z1352⟩,Z2230,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z542,Z5302,Z542,Z542⟩,⟨(R u93 Z1489 93),Z6500,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2459 u16 16),Z3462⟩,⟨⟨Z768,Z5616,Z768,Z768⟩,⟨Z1755,(R Z6843 u68 68),Z1755,Z1755⟩,(R Z2651 u20 20),Z3774⟩⟩,⟨⟨⟨Z244,Z4909,Z244,Z244⟩,⟨Z1200,(R (R Z5822 u39 39) u103 103),Z1200,Z1200⟩,⟨Z2046,(R (R Z7421 u16 16) u80 80),Z2046,Z2046⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z434 65),Z5150,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,Z6228,Z1389,Z1389⟩,(R u44 Z2257 44),Z3261⟩,⟨⟨Z561,(R (R Z5473 u39 39) u103 103),Z561,Z561⟩,⟨(R u93 Z1527 93),Z6592,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2512 113),Z3533⟩,⟨⟨Z927,(R (R Z5670 u62 62) u126 126),Z927,Z927⟩,⟨(R Z1815 u97 97),(R (R Z6941 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2694 49),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3881,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5678 u62 62) u126 126),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1821,Z7011,Z1821,Z1821⟩,(R u113 Z2720 113)⟩,⟨⟨Z263,Z4926,Z263,Z263⟩,⟨(R u88 (R u84 Z1232 84) 88),(R (R (R (R Z5830 u39 39) u62 62) u103 103) u126 126),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2068,(R (R Z7442 u16 16) u80 80),Z2068,Z2068⟩,Z2946⟩,⟨⟨Z455,(R (R Z5165 u39 39) u103 103),Z455,Z455⟩,⟨Z1402,Z6252,Z1402,Z1402⟩,(R u45 Z2303 45),Z3274⟩,⟨⟨Z567,(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126),Z567,Z567⟩,⟨(R u93 Z1534 93),Z6612,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2524 49),Z3564⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4749 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z5713,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1837,(R (R Z7078 u16 16) u80 80),Z1837,Z1837⟩,(R Z2784 u126 126)⟩,⟨⟨Z293,Z5003,Z293,Z293⟩,⟨(R u29 Z1255 29),(R Z5960 u68 68),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),(R (R Z7466 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3030 124)⟩,⟨⟨Z498,(R (R Z5220 u62 62) u126 126),Z498,Z498⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z6320 u16 16) u80 80),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,Z2329,Z3323⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z5538,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1583 93),(R Z6739 u68 68),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2557 113),Z3617⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4824 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1105,(R (R Z5745 u62 62) u126 126),Z1105,Z1105⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7200 u16 16) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R Z2836 u103 103)⟩,⟨⟨Z331,(R (R Z5040 u62 62) u126 126),Z331,Z331⟩,⟨Z1328,(R Z6024 u68 68),Z1328,Z1328⟩,⟨(R Z2185 u108 108),Z7706,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z3089 124)⟩,⟨⟨Z517,(R (R Z5277 u39 39) u103 103),Z517,Z517⟩,⟨(R u124 Z1458 124),Z6396,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u45 Z2386 45),Z3395⟩,⟨⟨(R Z719 u80 80),(R (R Z5582 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u88 Z1650 88),(R (R (R Z6789 u16 16) u68 68) u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u113 Z2605 113),Z3735⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4875,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1161,(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126),Z1161,Z1161⟩,⟨Z1971,Z7376,Z1971,Z1971⟩,(R u88 Z2875 88)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5107 u39 39) u103 103),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1357,Z6153,Z1357,Z1357⟩,(R Z2238 u108 108),Z3211⟩,⟨⟨Z547,Z5432,Z547,Z547⟩,⟨(R u93 Z1495 93),Z6528,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R Z2484 u80 80) u108 108),Z3488⟩,⟨⟨Z776,(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126),Z776,Z776⟩,⟨(R Z1762 u97 97),(R Z6862 u68 68),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u124 Z2662 124),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z969 84),(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1825,Z7058,Z1825,Z1825⟩,Z2744⟩,⟨⟨Z276,Z4953,Z276,Z276⟩,⟨(R u88 Z1236 88),(R (R Z5841 u62 62) u126 126),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2072,(R (R Z7448 u16 16) u80 80),Z2072,Z2072⟩,(R u124 Z2986 124)⟩,⟨⟨Z472,(R (R Z5171 u39 39) u103 103),Z472,Z472⟩,⟨Z1408,Z6276,Z1408,Z1408⟩,(R u109 Z2314 109),(R u124 Z3297 124)⟩,⟨⟨(R u44 Z574 44),(R (R Z5497 u62 62) u126 126),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1555 29),Z6664,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2529 49),Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4760 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1050 29),Z5721,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1850,Z7131,Z1850,Z1850⟩,Z2792⟩,⟨⟨Z297,Z5012,Z297,Z297⟩,⟨(R u93 Z1287 93),(R Z5976 u68 68),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u97 97),(R (R Z7477 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u124 Z3034 124)⟩,⟨⟨Z502,Z5234,Z502,Z502⟩,⟨Z1445,(R (R Z6340 u16 16) u80 80),Z1445,Z1445⟩,(R u45 Z2334 45),Z3328⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5549 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1593 93),(R (R (R Z6764 u16 16) u68 68) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2576 49),Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4847 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1117 u24 24),(R (R Z5753 u39 39) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1940,(R (R Z7297 u16 16) u80 80),Z1940,Z1940⟩,Z2841⟩,⟨⟨Z343,Z5058,Z343,Z343⟩,⟨Z1336,Z6052,Z1336,Z1336⟩,⟨Z2189,Z7736,Z2189,Z2189⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z524,(R (R Z5286 u39 39) u103 103),Z524,Z524⟩,⟨(R u29 Z1474 29),Z6420,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2409 109),Z3427⟩,⟨⟨Z724,(R (R Z5600 u39 39) u103 103),Z724,Z724⟩,⟨(R Z1735 u33 33),(R Z6809 u68 68),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2615 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R (R Z4881 u39 39) u62 62) u103 103) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1169 u24 24),Z5801,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1975,(R (R Z7409 u16 16) u80 80),Z1975,Z1975⟩,(R u88 Z2882 88)⟩,⟨⟨(R u88 Z382 88),(R (R Z5125 u62 62) u126 126),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1368,Z6184,Z1368,Z1368⟩,(R u44 Z2244 44),Z3235⟩,⟨⟨Z554,Z5447,Z554,Z554⟩,⟨Z1500,Z6552,Z1500,Z1500⟩,(R u49 Z2490 49),Z3498⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5652 u62 62) u126 126),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z6886 u16 16) u80 80),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u124 Z2668 124),Z3829⟩⟩⟩,⟨⟨⟨⟨Z35,Z4738,Z35,Z35⟩,⟨(R Z988 u81 81),Z5692,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u44 Z1829 44),Z7066,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2763⟩,⟨⟨Z283,(R (R Z4977 u62 62) u126 126),Z283,Z283⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z5862 u62 62) u126 126),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2076,(R (R Z7455 u16 16) u80 80),Z2076,Z2076⟩,Z2999⟩,⟨⟨Z486,Z5179,Z486,Z486⟩,⟨Z1412,Z6292,Z1412,Z1412⟩,(R u109 Z2318 109),(R u124 Z3308 124)⟩,⟨⟨(R u44 Z581 44),(R (R Z5519 u62 62) u126 126),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1565 29),Z6696,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2549 113),Z3589⟩⟩,⟨⟨⟨Z88,Z4775,Z88,Z88⟩,⟨(R u93 Z1076 93),(R (R Z5727 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1868 u68 68) u108 108),Z7174,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,Z2809⟩,⟨⟨Z302,(R (R Z5021 u39 39) u103 103),Z302,Z302⟩,⟨Z1307,(R Z5996 u68 68),Z1307,Z1307⟩,⟨Z2170,(R (R Z7484 u16 16) u80 80),Z2170,Z2170⟩,Z3044⟩,⟨⟨Z506,Z5252,Z506,Z506⟩,⟨(R u124 Z1449 124),(R (R Z6344 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u109 Z2357 109),Z3351⟩,⟨⟨Z671,Z5558,Z671,Z671⟩,⟨Z1606,(R Z6773 u68 68),Z1606,Z1606⟩,(R u49 Z2586 49),Z3647⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4857 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1124 88),(R (R Z5764 u39 39) u103 103),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1951,(R (R Z7302 u16 16) u80 80),Z1951,Z1951⟩,Z2857⟩,⟨⟨(R Z350 u103 103),(R (R Z5071 u62 62) u126 126),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1347,Z6092,Z1347,Z1347⟩,⟨(R u44 Z2199 44),Z7811,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z537,(R (R Z5296 u62 62) u126 126),Z537,Z537⟩,⟨(R u93 Z1486 93),Z6440,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2421 109),Z3455⟩,⟨⟨(R Z748 u16 16),Z5610,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1751,(R Z6839 u68 68),Z1751,Z1751⟩,Z2628,Z3765⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4899 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1181 88),(R (R Z5817 u39 39) u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2043,(R (R Z7417 u16 16) u80 80),Z2043,Z2043⟩,(R u49 Z2908 49)⟩,⟨⟨(R (R Z401 u68 68) u80 80),(R (R Z5140 u39 39) u103 103),(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1378,Z6212,Z1378,Z1378⟩,(R u44 Z2251 44),Z3258⟩,⟨⟨Z558,Z5455,Z558,Z558⟩,⟨(R u29 Z1505 29),Z6580,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2507 113),Z3527⟩,⟨⟨(R u84 Z922 84),Z5659,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6927,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u124 (R u84 Z2674 84) 124),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4742,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R (R Z5703 u62 62) u126 126),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u44 Z1833 44),(R (R Z7073 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2776⟩,⟨⟨Z287,(R (R Z4989 u62 62) u126 126),Z287,Z287⟩,⟨(R u88 (R u84 Z1245 84) 88),(R Z5874 u68 68),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R Z2081 u103 103),(R (R Z7460 u16 16) u80 80),(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R Z3023 u60 60)⟩,⟨⟨Z492,Z5209,Z492,Z492⟩,⟨Z1419,(R (R Z6308 u16 16) u80 80),Z1419,Z1419⟩,(R u109 Z2322 109),Z3317⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z5528,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1569 29),(R Z6722 u68 68),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2553 113),Z3596⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4805 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1088 93),Z5734,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 Z1880 45),(R (R Z7191 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2828⟩,⟨⟨(R Z323 u39 39),(R (R Z5030 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1321,(R Z6008 u68 68),Z1321,Z1321⟩,⟨Z2180,Z7689,Z2180,Z2180⟩,(R u124 Z3082 124)⟩,⟨⟨Z510,Z5264,Z510,Z510⟩,⟨(R u84 Z1453 84),Z6366,(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u109 Z2364 109),Z3359⟩,⟨⟨(R Z695 u16 16),(R (R Z5565 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R (R Z6784 u16 16) u68 68) u80 80),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R u49 Z2590 49),Z3675⟩⟩,⟨⟨⟨Z159,(R (R Z4866 u62 62) u126 126),Z159,Z159⟩,⟨(R u88 Z1135 88),(R (R Z5784 u62 62) u126 126),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1962,(R (R Z7306 u16 16) u80 80),Z1962,Z1962⟩,(R Z2866 u24 24)⟩,⟨⟨Z354,(R (R Z5094 u39 39) u103 103),Z354,Z354⟩,⟨Z1353,Z6130,Z1353,Z1353⟩,Z2232,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z543,(R (R Z5305 u62 62) u126 126),Z543,Z543⟩,⟨(R u93 Z1490 93),Z6512,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2469,Z3463⟩,⟨⟨(R Z771 u80 80),(R (R Z5617 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1756,(R Z6848 u68 68),Z1756,Z1756⟩,(R (R Z2652 u20 20) u60 60),Z3793⟩⟩,⟨⟨⟨Z247,Z4911,Z247,Z247⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z5824 u39 39) u103 103),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z2047,(R (R Z7422 u16 16) u80 80),Z2047,Z2047⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z440 65),(R (R Z5155 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,(R (R Z6234 u16 16) u80 80),Z1392,Z1392⟩,(R u44 Z2260 44),Z3263⟩,⟨⟨Z562,(R (R Z5479 u62 62) u126 126),Z562,Z562⟩,⟨(R u93 Z1528 93),Z6596,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2515 113),Z3534⟩,⟨⟨Z929,Z5671,Z929,Z929⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6944 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2708 113),Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24638 ok24638)
