import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s37731 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 8559964864919107715080) (lf 57349)) (node (lf 8412490009117514285188) (lf 12080930868) (lf 15972810832) (lf 8412490009117514285188)) (node (lf 1630403) (lf 756691603112132638) (lf 1630403) (lf 1630403)) (node (lf 8523604047) (lf 14362001472) (lf 8523604047) (lf 8523604047))) (node (node (lf 40134926082057) (lf 3359031) (lf 91268860657676) (lf 40134926082057)) (node (lf 11068532865973856059404) (lf 139646433083459) (lf 1108016358136594512) (lf 11068532865973856059404)) (node (lf 15772246155) (lf 8855220874082240544808) (lf 15772246155) (lf 15772246155)) (node (lf 7986798631) (lf 9298239994716249522262) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171593) (lf 3440993) (lf 747678906567671828) (lf 1171593)) (node (lf 134702859493557) (lf 918828887084204056) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327403610181) (lf 8855446056262632734764) (lf 64327403610181) (lf 64327403610181)) (node (lf 130307497500845) (lf 10403086356) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 48932092846089) (lf 756694358065217564) (lf 747687702660694052) (lf 48932092846089)) (node (lf 1007677) (lf 6641539521041959993372) (lf 1007677) (lf 1007677)) (node (lf 12691792317210438565960) (lf 117659824472116) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104664461493) (lf 16510050422) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1335435) (lf 3227913) (lf 828737102790721544) (lf 1335435)) (node (lf 127005338427527) (lf 131954482479168) (lf 1098979471933341752) (lf 127005338427527)) (node (lf 98530627489893313900199942) (lf 819741997895434270) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101305049) (lf 112163608428616) (lf 15101305049) (lf 15101305049))) (node (node (lf 9597722763) (lf 3547567) (lf 8707691942095406694412) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 14362894422) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 129757137707210) (lf 7896107275837910876200) (lf 129757137707210) (lf 129757137707210)) (node (lf 108807456308923179341512744) (lf 1269883) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46731190542357) (lf 3309941) (lf 8781478922788425629716) (lf 46731190542357)) (node (lf 65424767508519) (lf 98961281417240) (lf 65424767508519) (lf 65424767508519)) (node (lf 990910679573217428) (lf 1008901980485582894) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 69826438094895) (lf 828744803063103510) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10478164998020038606868) (lf 1134992876326379548) (lf 972867685371641892) (lf 10478164998020038606868)) (node (lf 2056371) (lf 7527046286976412385308) (lf 2056371) (lf 2056371)) (node (lf 1007711) (lf 900819986267308086) (lf 1007711) (lf 1007711)) (node (lf 140204310421719) (lf 138004547862596) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 9463472261) (lf 3490073) (lf 8560181037701221892104) (lf 9463472261)) (node (lf 57728185999369) (lf 963880277192015939) (lf 108857020432452) (lf 57728185999369)) (node (lf 57729259987013) (lf 1144001175226941470) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925315) (lf 8265096220299510841420) (lf 1925315) (lf 1925315))) (node (node (lf 10537246853) (lf 3457357) (lf 738668408778031118) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 1144052852273938499) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523156041) (lf 131952670539816) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080992018976014504) (lf 1130538755527983112) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1237015) (lf 3506559) (lf 7305658333195195957270) (lf 1237015)) (node (lf 135801968418983) (lf 131948912050200) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038389123694614) (lf 8855401021365870575662) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129856946281) (lf 1130504672680280102) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546511) (lf 1134993975838007326) (lf 135251071254566) (lf 10671546511)) (node (lf 12685058221) (lf 918820090991345692) (lf 12685058221) (lf 12685058221)) (node (lf 1663131) (lf 8855401025763917086774) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 138004279394384) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4764917767) (lf 3309861) (lf 8707502790911056789516) (lf 4764917767)) (node (lf 1044936279962468488) (lf 1080976073842098252) (lf 1099008059235991620) (lf 1044936279962468488)) (node (lf 57729796874249) (lf 117658348077086) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 15033172046) (lf 6778560549) (lf 6778560549))) (node (node (lf 43433863667727) (lf 3424599) (lf 8781478919489890746382) (lf 43433863667727)) (node (lf 29140480991253) (lf 86865713807384) (lf 29140480991253) (lf 29140480991253)) (node (lf 7718215763) (lf 1080958476085624876) (lf 7718215763) (lf 7718215763)) (node (lf 59930162339885) (lf 1130533258238197772) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 118209782145159) (lf 112163272884248) (lf 9002839852772854530070) (lf 118209782145159)) (node (lf 35737953558553) (lf 131948912164888) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061571270) (lf 1008905279020466228) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175169768) (lf 1269828) (lf 16175169768) (lf 16175169768))) (node (node (lf 1351717) (lf 1135001672419401772) (lf 135252279214136) (lf 1351717)) (node (lf 8523341871) (lf 1080949679992717340) (lf 8523341871) (lf 8523341871)) (node (lf 15101304989) (lf 13690830912) (lf 15101304989) (lf 15101304989)) (node (lf 140204310388927) (lf 5534689829625983565832) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 91268592222216) (lf 155659)) (node (lf 30239724216359) (lf 100066497396790) (lf 129756868477016) (lf 30239724216359)) (node (lf 55531042086981) (lf 92369580261406) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114603743) (lf 15033172032) (lf 17114603743) (lf 17114603743))) (node (node (lf 79791760605869319544422404) (lf 3211577) (lf 9395896332) (lf 79791760605869319544422404)) (node (lf 103915460010125) (lf 1080980466318344259) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921869) (lf 8264952085320225423400) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257863) (lf 9372081014206750490710) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 3539297) (lf 108861583835156) (lf 1543675923)) (node (lf 103915996881045) (lf 1135001672419213336) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632900) (lf 138550008840236) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8855504637150434525356) (lf 137998641954836) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10330573028832560988168) (lf 107212853215260) (lf 108862657576996) (lf 10330573028832560988168)) (node (lf 94905178124558540946620442) (lf 711654508266242076) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509781) (lf 131953475846196) (lf 123709622509781) (lf 123709622509781)) (node (lf 1135041812513980596) (lf 138001057972280) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 7158066364012550996100) (lf 3195149) (lf 8560117987306438590472) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 1597504) (lf 8560181064089500958776) (lf 8486322021408760414342)) (node (lf 127008023060679) (lf 8264961087021922041886) (lf 127008023060679) (lf 127008023060679)) (node (lf 827427) (lf 116561655005256) (lf 827427) (lf 827427))) (node (node (lf 13624270987) (lf 3260741) (lf 8560181039900245147660) (lf 13624270987)) (node (lf 96218744414351) (lf 15033720928) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464460) (lf 7822338313941447966760) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132506789404873) (lf 10402988040) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 99516339626131) (lf 3342711) (lf 1044916484390289428) (lf 99516339626131)) (node (lf 93694038668630720082395158) (lf 1135006070465789976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269854716052) (lf 8265042160611307880494) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 140203907735783) (lf 137998776270870) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12684861589) (lf 783715955963707422) (lf 7969885242734605287460) (lf 12684861589)) (node (lf 9224227824150015983770) (lf 783712101364776988) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810643) (lf 9298059833138968330294) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 108859906195526) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11074117765) (lf 3473693) (lf 972852292208951304) (lf 11074117765)) (node (lf 92919941079177) (lf 13423108168) (lf 1098987168514752580) (lf 92919941079177)) (node (lf 44535120453641) (lf 9298059819944828796958) (lf 44535120453641) (lf 44535120453641)) (node (lf 1597603) (lf 123158993305676) (lf 1597603) (lf 1597603))) (node (node (lf 13758603405) (lf 3457359) (lf 101164599672846) (lf 13758603405)) (node (lf 7717953587) (lf 783712100156669976) (lf 7717953587) (lf 7717953587)) (node (lf 62127843434569) (lf 783720897457799212) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906726091) (lf 738675560435449868) (lf 15906726091) (lf 15906726091))) (node (node (lf 30238650343447) (lf 94562496643096) (lf 10066984982) (lf 30238650343447)) (node (lf 135801968320663) (lf 918844280247222296) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881991) (lf 123156980039726) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856913489) (lf 91269867634726) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302685) (lf 900812295390167080) (lf 1062940778772955174) (lf 1302685)) (node (lf 16980091053) (lf 1080949679992602652) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 123157516910646) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 1130531064315183192) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208302727) (lf 3227943) (lf 666609715228344332) (lf 11208302727)) (node (lf 11745468587) (lf 1135019264605519939) (lf 1071965570347958342) (lf 11745468587)) (node (lf 128106595147913) (lf 9298239963929923944478) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 17046683726) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961593105864873598986) (lf 3277145) (lf 891790796914212878) (lf 9961593105864873598986)) (node (lf 33538661720085) (lf 1144001175226662936) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430150867) (lf 7527172396562072010796) (lf 14430150867) (lf 14430150867)) (node (lf 132507057873069) (lf 10403037198) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 963870385950048390) (lf 116553870237720) (lf 972859988790247446) (lf 963870385950048390)) (node (lf 31339638497305) (lf 14227767320) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798002144061472918) (lf 1144013269854847028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443662515) (lf 1269840) (lf 16443662515) (lf 16443662515))) (node (node (lf 88255274414891845003001860) (lf 918829992434565166) (lf 15570108484) (lf 88255274414891845003001860)) (node (lf 17114325175) (lf 8855392004271011168284) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 117653516173376) (lf 16980353229) (lf 16980353229)) (node (lf 1148555359906676926) (lf 7305577260705321746440) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 9127362568) (lf 1204357)) (node (lf 100617059377319) (lf 12214362166) (lf 130857453863016) (lf 100617059377319)) (node (lf 97926681079912863791333380) (lf 783713201815928862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587295) (lf 1135039055815114816) (lf 17114587295) (lf 17114587295))) (node (node (lf 13490004103) (lf 3506491) (lf 130851279847436) (lf 13490004103)) (node (lf 1062952877763674276) (lf 14228676692) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388872717) (lf 8855256902879259574312) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 138553498501216) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 3178857) (lf 129752305074196) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 95662746484760) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 819750793988456494) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1957999) (lf 137998642053140) (lf 1957999) (lf 1957999))) (node (node (lf 253979) (lf 954852741669879836) (lf 129753378816036) (lf 253979)) (node (lf 1548443) (lf 9371657643955939688476) (lf 1548443) (lf 1548443)) (node (lf 123159866687700) (lf 918834384642506806) (lf 123159866687700) (lf 123159866687700)) (node (lf 2023543) (lf 138001997414468) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483101701) (lf 3244303) (lf 74772159954952) (lf 2483101701)) (node (lf 22542605918217) (lf 139646432993344) (lf 1044936275599687736) (lf 22542605918217)) (node (lf 1035945575462789314) (lf 918821190502973470) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990885) (lf 9371954905720602493000) (lf 1990885) (lf 1990885))) (node (node (lf 42333143932939) (lf 3211591) (lf 1071933684510752780) (lf 42333143932939)) (node (lf 131404458746023) (lf 16107044931) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523106831) (lf 963862685006020648) (lf 44535523106831) (lf 44535523106831)) (node (lf 132506789388457) (lf 1130512367248523272) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 117108525670533) (lf 3375485) (lf 1044916484390387732) (lf 117108525670533)) (node (lf 101717107957927) (lf 100060793061400) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254295) (lf 112161863598126) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203773452463) (lf 1130531059885998102) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302559) (lf 918841536971112478) (lf 11140628518) (lf 1302559)) (node (lf 4362575901) (lf 810733699129049116) (lf 4362575901) (lf 4362575901)) (node (lf 1827027) (lf 8265060179407863906358) (lf 1827027) (lf 1827027)) (node (lf 1144050111280365750) (lf 1044943975603830854) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1006706695) (lf 3408159) (lf 1107960283043332104) (lf 1006706695)) (node (lf 128104447402121) (lf 1144024264971190339) (lf 129749620490308) (lf 128104447402121)) (node (lf 48933703852101) (lf 112160789856286) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852597349) (lf 138552156323916) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046286980775231620) (lf 3244369) (lf 118756785979406) (lf 7527046286980775231620)) (node (lf 16308936883) (lf 900805692213133336) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192781) (lf 98967589650476) (lf 62128917192781) (lf 62128917192781)) (node (lf 15772246187) (lf 828747552983023628) (lf 15772246187) (lf 15772246187))) (node (node (lf 47832447049751) (lf 100060054863896) (lf 130851950936086) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 1008916274136809496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 138550143057966) (lf 135804250415255) (lf 135804250415255)) (node (lf 7584194641) (lf 1130533259983028262) (lf 7584194641) (lf 7584194641))) (node (node (lf 15033680028) (lf 94562496806956) (lf 12348588088) (lf 15033680028)) (node (lf 4362592311) (lf 7527172387765978988572) (lf 4362592311) (lf 4362592311)) (node (lf 8389369941) (lf 139650191573046) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703836) (lf 1108013062084804712) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13355835527) (lf 3391789) (lf 6789077436038792790028) (lf 13355835527)) (node (lf 15772016811) (lf 116561319460942) (lf 1044953867785797712) (lf 15772016811)) (node (lf 127556839325832) (lf 9372080983420424912926) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449944167) (lf 9298167936022699835476) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480967) (lf 3391835) (lf 675621313334919188) (lf 10671480967)) (node (lf 93091568025198314593222676) (lf 918826688060915736) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 112161729380396) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091621) (lf 1130512367651176462) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 31337759301653) (lf 131954482479128) (lf 7969885235038023893014) (lf 31337759301653)) (node (lf 101717040857256) (lf 1080987063388209176) (lf 101717040857256) (lf 101717040857256)) (node (lf 48934106603593) (lf 8265060178308352278580) (lf 48934106603593) (lf 48934106603593)) (node (lf 9224480056519836713138) (lf 15570526312) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 125905692598437) (lf 13087653934) (lf 13288210502) (lf 125905692598437)) (node (lf 1144019320927797406) (lf 117658213859356) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1826911) (lf 139646433083456) (lf 1826911) (lf 1826911)) (node (lf 8523849793) (lf 8707529810309797806088) (lf 8523849793) (lf 8523849793))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 127552476479496) (lf 1204359)) (node (lf 127005875314855) (lf 116553870237760) (lf 101160439021624) (lf 127005875314855)) (node (lf 47834058006599) (lf 9371729702649489375262) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510321745) (lf 1144052852273938496) (lf 6510321745) (lf 6510321745))) (node (node (lf 13490266249) (lf 3440961) (lf 7305739392490930634764) (lf 13490266249)) (node (lf 1062952877763625100) (lf 1080981565829988419) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344237589254090412032012) (lf 1080956277062369320) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266164902) (lf 139654083887216) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944596496403) (lf 3342697) (lf 7305739396888977145876) (lf 15944596496403)) (node (lf 9002857885867424645268) (lf 1135002771930857496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007239381) (lf 100067235512366) (lf 134705007239381) (lf 134705007239381)) (node (lf 69826438324303) (lf 1130534358286712852) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1269899) (lf 1080971123422527516) (lf 828752495953510436) (lf 1269899)) (node (lf 1564827) (lf 7527028272577902870556) (lf 1564827) (lf 1564827)) (node (lf 761939) (lf 1008906378532094006) (lf 761939) (lf 761939)) (node (lf 69826975031351) (lf 118755510911044) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4630618117) (lf 3375385) (lf 1098953083654275080) (lf 4630618117)) (node (lf 57727112241161) (lf 109956397858851) (lf 1107986671322398776) (lf 57727112241161)) (node (lf 1035945575395639430) (lf 1008893184392560670) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990887) (lf 1008918473160114252) (lf 1990887) (lf 1990887))) (node (node (lf 9887797121270128132100) (lf 3342663) (lf 82472901722126) (lf 9887797121270128132100)) (node (lf 1071961176664260774) (lf 16913031292) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929465414) (lf 116559507521576) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080992019110461608) (lf 1130531058946473992) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 954848892909928580) (lf 3539325) (lf 90170020102166) (lf 954848892909928580)) (node (lf 101717107859607) (lf 5235015704) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 8855392014166615818286) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144046262788374702) (lf 16845668388) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10551960965571011592206) (lf 1080971123556745246) (lf 127554489745446) (lf 10551960965571011592206)) (node (lf 8389107765) (lf 9297969746852769595420) (lf 8389107765) (lf 8389107765)) (node (lf 1728715) (lf 12214452278) (lf 1728715) (lf 1728715)) (node (lf 9372058511608756486326) (lf 1107994370387132486) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1543626759) (lf 3522847) (lf 8707908112678497615880) (lf 1543626759)) (node (lf 128105521160329) (lf 954875282128011340) (lf 1044953867785797700) (lf 128105521160329)) (node (lf 48933166948361) (lf 8855392005370522796062) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693637) (lf 1008923970718318670) (lf 7315693637) (lf 7315693637))) (node (node (lf 43433863536651) (lf 3424597) (lf 7305739393590442262542) (lf 43433863536651)) (node (lf 8929043885775664726162) (lf 1134992876326060056) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473473078771784) (lf 100067101294636) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 59930564993069) (lf 1130512367516958732) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 118209782145171) (lf 13086752792) (lf 828744800177422358) (lf 118209782145171)) (node (lf 35737953558581) (lf 954875276826345496) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 100067638165556) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507124990184) (lf 1130538757541249062) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1351843) (lf 963864884029186092) (lf 127555697705016) (lf 1351843)) (node (lf 4228309039) (lf 9371846795140289593372) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 112155421147200) (lf 8389369885) (lf 8389369885)) (node (lf 9335178535360133824700) (lf 78074452492296) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7305658333200028598407) (lf 3506479) (lf 738667309266403340) (lf 7305658333200028598407)) (node (lf 24741897609229) (lf 639043) (lf 1108004263508508752) (lf 24741897609229)) (node (lf 1663051) (lf 94569274638376) (lf 1663051) (lf 1663051)) (node (lf 7986864231) (lf 138552693194836) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938911367) (lf 3539291) (lf 90169885884436) (lf 96217938911367)) (node (lf 134702322573477) (lf 783720896249823256) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610195) (lf 116559775957036) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104396091565) (lf 1071941932995690510) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 48932092846103) (lf 138546787147800) (lf 1062931982679932950) (lf 48932092846103)) (node (lf 12416630952) (lf 16912449560) (lf 12416630952) (lf 12416630952)) (node (lf 53332287332425) (lf 12080234548) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664576213) (lf 15973179502) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 125906229502117) (lf 819754099167117364) (lf 130855172161606) (lf 125906229502117)) (node (lf 565315) (lf 138548935098396) (lf 565315) (lf 565315)) (node (lf 6510338079) (lf 1135023662652096576) (lf 6510338079) (lf 6510338079)) (node (lf 8389533793) (lf 675614715459846152) (lf 8389533793) (lf 8389533793)))))) (node (node (node (node (node (lf 90117) (lf 3195139) (lf 8707538817509052563464) (lf 90117)) (node (lf 8412526037914533249156) (lf 12080144436) (lf 16375513168) (lf 8412526037914533249156)) (node (lf 1663171) (lf 7379454321087469649950) (lf 1663171) (lf 1663171)) (node (lf 6375989279) (lf 1135024762163740736) (lf 6375989279) (lf 6375989279))) (node (node (lf 9740061028098481635332) (lf 3408183) (lf 101164465455116) (lf 9740061028098481635332)) (node (lf 95119232770189) (lf 139651063988302) (lf 9003074076237361938520) (lf 95119232770189)) (node (lf 1053954476615417994) (lf 95668786282536) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 6912794663) (lf 9372026971011221946454) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155209) (lf 3473761) (lf 747678907372978196) (lf 1155209)) (node (lf 101716973625493) (lf 963864884028997656) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 123156845821996) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104127393965) (lf 16845537300) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10330428896601853558792) (lf 810737553593761820) (lf 8560036937906308562980) (lf 10330428896601853558792)) (node (lf 516147) (lf 711654507326717980) (lf 516147) (lf 516147)) (node (lf 12691760790363645214744) (lf 8855446060660679245876) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 139104664330421) (lf 16846340214) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1597579) (lf 3260681) (lf 7305739390291907379208) (lf 1597579)) (node (lf 6715398561535624495238) (lf 524323) (lf 1107986671322300472) (lf 6715398561535624495238)) (node (lf 98531217785703672605851654) (lf 7379517371482252951582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709958095064) (lf 963880277192065096) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 11476770955) (lf 3178821) (lf 9076626823570268815372) (lf 11476770955)) (node (lf 11142328850567594852390) (lf 1135024762163740739) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 120960038027404) (lf 8265042157312772997160) (lf 120960038027404) (lf 120960038027404)) (node (lf 13282128667113555558440) (lf 1130481580922486792) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46732801155093) (lf 3162487) (lf 9002839851673342902292) (lf 46732801155093)) (node (lf 65424767508503) (lf 954862082686615576) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406036) (lf 1080959575597252654) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 110621361578709332567834702) (lf 1130504671606538262) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10478164998020038606860) (lf 1144000075715338268) (lf 1044925280483311652) (lf 10478164998020038606860)) (node (lf 1400987) (lf 8264916049926136627228) (lf 1400987) (lf 1400987)) (node (lf 680011) (lf 7822320307239519846454) (lf 680011) (lf 680011)) (node (lf 140204310421687) (lf 138004682096708) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 10000343173) (lf 3375389) (lf 8707754990291166740488) (lf 10000343173)) (node (lf 89464347826474012186542088) (lf 963880284506996808) (lf 972886377069330500) (lf 89464347826474012186542088)) (node (lf 40136939708425) (lf 7822320294045380313118) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 8855392030659290234956) (lf 1925283) (lf 1925283))) (node (node (lf 11610988677) (lf 3539277) (lf 91268994875406) (lf 11610988677)) (node (lf 1466419) (lf 1144052856904466556) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 9372026945722454507560) (lf 53331750412365) (lf 53331750412365)) (node (lf 1925227) (lf 1130481581190922252) (lf 1925227) (lf 1925227))) (node (node (lf 17044108140563) (lf 89620666875928) (lf 101165136543766) (lf 17044108140563)) (node (lf 135801968418967) (lf 524312) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748167) (lf 117659421818926) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584211053) (lf 137999849914406) (lf 7584211053) (lf 7584211053))) (node (node (lf 12819095703) (lf 1144003926154002462) (lf 1062940778772856870) (lf 12819095703)) (node (lf 12685058205) (lf 85767141982236) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956932425629850) (lf 117659958689846) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 138004547862608) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4765048839) (lf 3326245) (lf 8781289767206029213708) (lf 4765048839)) (node (lf 1044936279962452104) (lf 13691543628) (lf 972886377069412422) (lf 1044936279962452104)) (node (lf 57730333745161) (lf 123155906297886) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906709733) (lf 16107044942) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961448981879698046982) (lf 3539287) (lf 891790796243107854) (lf 9961448981879698046982)) (node (lf 64324987412517) (lf 900806791724777496) (lf 64324987412517) (lf 64324987412517)) (node (lf 5704933395) (lf 11543248940) (lf 5704933395) (lf 5704933395)) (node (lf 68726792233005) (lf 1107970729880502284) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 819742003734659206) (lf 5235040280) (lf 9076626829067826954262) (lf 819742003734659206)) (node (lf 31339772715033) (lf 639000) (lf 31339772715033) (lf 31339772715033)) (node (lf 8191327264458147414166) (lf 1080962874132135988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913395) (lf 2056260) (lf 7986913395) (lf 7986913395))) (node (node (lf 29140078370853) (lf 1144008871808360492) (lf 13288128580) (lf 29140078370853)) (node (lf 8523341855) (lf 10469621788) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 1135019264605519936) (lf 14832804045) (lf 14832804045)) (node (lf 1148555360443678942) (lf 81372987424776) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 6789149491433807593480) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 900819991971561526) (lf 130856380121176) (lf 88859811084653856798556166)) (node (lf 46734412128261) (lf 774706001621647390) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101321375) (lf 1135030259721961536) (lf 15101321375) (lf 15101321375))) (node (node (lf 9740205152083657170950) (lf 3359035) (lf 118756651761676) (lf 9740205152083657170950)) (node (lf 130304812884133) (lf 1080980471888609364) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 98967321215016) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 131956428636256) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 3195235) (lf 9932767252) (lf 10134659219)) (node (lf 134702859460757) (lf 819750793317302296) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762089264516544363790356) (lf 139649520484396) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298240007368015970476) (lf 891797948303196180) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10330573028832560971784) (lf 900805692213452828) (lf 11006509092) (lf 10330573028832560971784)) (node (lf 1564861) (lf 8855148809891132719132) (lf 1564861) (lf 1564861)) (node (lf 119311441764553) (lf 138550545711156) (lf 119311441764553) (lf 119311441764553)) (node (lf 1135041812513849524) (lf 1130531062167699512) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1089541) (lf 3244301) (lf 8707691939896383438856) (lf 1089541)) (node (lf 8486322024707295297670) (lf 138546787147840) (lf 8781541992974418231352) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 8855256897381701435422) (lf 118210990497927) (lf 118210990497927)) (node (lf 106994141370981130044981282) (lf 117661166649416) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 3293509) (lf 8707754992490189996044) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 15033172035) (lf 131403384971431) (lf 131403384971431)) (node (lf 129757137707148) (lf 112161460944936) (lf 129757137707148) (lf 129757137707148)) (node (lf 132506789404841) (lf 16845438984) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 117108525670547) (lf 3449251) (lf 1062930883168206868) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 100059853537304) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 109962840309806) (lf 1761367) (lf 1761367)) (node (lf 132507192058031) (lf 972859988789911574) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14832345237) (lf 783713201077731358) (lf 8560181053094384680996) (lf 14832345237)) (node (lf 1548349) (lf 8855220867485170778140) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 9371846809433940754486) (lf 1810635) (lf 1810635)) (node (lf 140204310192311) (lf 138001997496390) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 1044909887320621064) (lf 11074183301)) (node (lf 128104447402149) (lf 13422362691) (lf 1107994367903711300) (lf 128104447402149)) (node (lf 57730333745223) (lf 7896125284738862252062) (lf 57730333745223) (lf 57730333745223)) (node (lf 8929278100447367282850) (lf 9298167931624653324364) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13758734477) (lf 3539279) (lf 9530015758) (lf 13758734477)) (node (lf 92487031301390908245950482) (lf 810733698323546136) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62128917192783) (lf 95669054717996) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726059) (lf 747682759690207244) (lf 15906726059) (lf 15906726059))) (node (node (lf 47830836387863) (lf 95662008287256) (lf 118757322850326) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 109956397858840) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881943) (lf 9298167915131978907694) (lf 122610110881943) (lf 122610110881943)) (node (lf 7584211025) (lf 137999850012710) (lf 7584211025) (lf 7584211025))) (node (node (lf 15100797085) (lf 107213658636328) (lf 1071947978161913894) (lf 15100797085)) (node (lf 16980091037) (lf 10469507100) (lf 16980091037) (lf 16980091037)) (node (lf 8389402717) (lf 131953610063926) (lf 8389402717) (lf 8389402717)) (node (lf 8389566573) (lf 1130533263338471512) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 666609716033650700) (lf 13355786375)) (node (lf 11611234443) (lf 1144026466477916236) (lf 1098987168514834502) (lf 11611234443)) (node (lf 128107668906121) (lf 9372026940224896368670) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676901) (lf 117661971955796) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961593105864873598982) (lf 3293529) (lf 8560181040999756775438) (lf 9961593105864873598982)) (node (lf 64324987297813) (lf 810740295393411096) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 109962706092076) (lf 16309199059) (lf 16309199059)) (node (lf 139104127639757) (lf 16845488142) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 963870386419851398) (lf 116561319460888) (lf 1044917583901917206) (lf 963870386419851398)) (node (lf 35737953443865) (lf 1135023662652096536) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798001593970114710) (lf 7527172400960118521908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880275) (lf 2056272) (lf 16577880275) (lf 16577880275))) (node (node (lf 88255274414894044026257412) (lf 954858784151855150) (lf 15838576708) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 116558702215196) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 123151745400896) (lf 14832738461) (lf 14832738461)) (node (lf 9408965512754617893054) (lf 666607517010395144) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 108860778528776) (lf 1335429)) (node (lf 96218610196615) (lf 13087719478) (lf 134156257230956) (lf 96218610196615)) (node (lf 97926681115941660810297348) (lf 8264925058224903012382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1144037465621446814) (lf 1144046255204073536) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 11342520453) (lf 3350935) (lf 134149814779916) (lf 11342520453)) (node (lf 1062944631225090188) (lf 1135023662652096579) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162573) (lf 100066832859176) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 139653010145376) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161207443) (lf 3211625) (lf 130851816718356) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 954858784151683096) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400518164) (lf 819750794927980590) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826572574799) (lf 972858891627593748) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1286299) (lf 954848888547205148) (lf 130852890460196) (lf 1286299)) (node (lf 2056381) (lf 6641584557038233780252) (lf 2056381) (lf 2056381)) (node (lf 119311374647496) (lf 100060793143350) (lf 119311374647496) (lf 119311374647496)) (node (lf 69826975260759) (lf 10402529348) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 972852292208853000) (lf 4630585349)) (node (lf 57727112241189) (lf 139651063988288) (lf 1062950674377605176) (lf 57727112241189)) (node (lf 963880284776317062) (lf 86866653610014) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876163) (lf 131954818023496) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932933) (lf 3227975) (lf 1107962482066587660) (lf 42333143932933)) (node (lf 131403384938639) (lf 16107724912) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806735) (lf 1080956277062484008) (lf 61028331806735) (lf 61028331806735)) (node (lf 128108474212521) (lf 85221278613512) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117110136348821) (lf 3391869) (lf 1062930883168305172) (lf 117110136348821)) (node (lf 101717107957911) (lf 954863182198259736) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426781003799) (lf 963865983540903982) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144046262788374758) (lf 1071941933532561430) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 34636696838159) (lf 86866653634590) (lf 108862791794726) (lf 34636696838159)) (node (lf 8389140541) (lf 7527082315773431414812) (lf 8389140541) (lf 8389140541)) (node (lf 1827019) (lf 112162400469046) (lf 1827019) (lf 1827019)) (node (lf 1144050111280234678) (lf 1130531063107223622) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1543577607) (lf 3440927) (lf 8560262102494514708488) (lf 1543577607)) (node (lf 101716168319113) (lf 1144024269602144328) (lf 130849266335812) (lf 101716168319113)) (node (lf 57729796874309) (lf 1080950779504345118) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 139651667968076) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171471) (lf 3293521) (lf 127552879132686) (lf 1171471)) (node (lf 12282388627) (lf 918820090991050776) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632502292552) (lf 9371756731943835041836) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9224444023324234301610) (lf 85221546950668) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84023517546404981246148614) (lf 4295254040) (lf 135249997512726) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 13422362648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 139649654702126) (lf 135804116164807) (lf 135804116164807)) (node (lf 7584161873) (lf 1071947981182058534) (lf 7584161873) (lf 7584161873))) (node (node (lf 303139) (lf 918828892922937388) (lf 108863999754296) (lf 303139)) (node (lf 4362592303) (lf 900805692616146972) (lf 4362592303) (lf 4362592303)) (node (lf 6241820701) (lf 109956397858880) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054703804) (lf 1130534364192292972) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 11208417415) (lf 3457325) (lf 6125057699778824273932) (lf 11208417415)) (node (lf 15771984011) (lf 117653516173379) (lf 1062968266563715152) (lf 15771984011)) (node (lf 1044953874296258696) (lf 7527046293573482151976) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7986815079) (lf 131955623329876) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222791) (lf 3440987) (lf 7969669061156398088212) (lf 11745222791)) (node (lf 101716973740197) (lf 963862685005709336) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309182611) (lf 9298077842039919706156) (lf 16309182611) (lf 16309182611)) (node (lf 132507057823949) (lf 85221681266702) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 48929945346069) (lf 1335320) (lf 8560181045397803286550) (lf 48929945346069)) (node (lf 101717040857256) (lf 15033171992) (lf 101717040857256) (lf 101717040857256)) (node (lf 48934106603545) (lf 112162266251316) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007157) (lf 16846225512) (lf 2007157) (lf 2007157))) (node (node (lf 99517145063557) (lf 1135002771931029550) (lf 118760544075846) (lf 99517145063557)) (node (lf 4362592313) (lf 123155772080156) (lf 4362592313) (lf 4362592313)) (node (lf 6510338135) (lf 1008922871206674496) (lf 6510338135) (lf 6510338135)) (node (lf 8523751521) (lf 6124994647185017716744) (lf 8523751521) (lf 8523751521))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 129751499767816) (lf 1335431)) (node (lf 127004935774343) (lf 116561319460928) (lf 972878680487919672) (lf 127004935774343)) (node (lf 56630687948871) (lf 810734798640676894) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510288977) (lf 918844280381472840) (lf 6510288977) (lf 6510288977))) (node (node (lf 900812293645844612) (lf 3473729) (lf 828739302619283468) (lf 900812293645844612)) (node (lf 1433647) (lf 1080981571400237142) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 11274813480) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 9372081028500401651824) (lf 1908841) (lf 1908841))) (node (node (lf 46732801122323) (lf 3285391) (lf 828743700665794580) (lf 46732801122323)) (node (lf 1499191) (lf 1144009971319816216) (lf 1499191) (lf 1499191)) (node (lf 121510599237781) (lf 9371765740242601426990) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826438324271) (lf 1130494776001740822) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1286173) (lf 10940022812) (lf 7305739405685070168100) (lf 1286173)) (node (lf 2056383) (lf 7822176177757792567324) (lf 2056383) (lf 2056383)) (node (lf 761931) (lf 1080963973643763766) (lf 761931) (lf 761931)) (node (lf 13798732086116386390102) (lf 138003205521476) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 2483200005) (lf 3408153) (lf 1107960283043233800) (lf 2483200005)) (node (lf 31338833158153) (lf 109956397858883) (lf 8707836081472738623544) (lf 31338833158153)) (node (lf 1646665) (lf 1080950779504230430) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 1080976068271784012) (lf 1892547) (lf 1892547))) (node (node (lf 10537246859) (lf 3375437) (lf 6789077437138304417806) (lf 10537246859)) (node (lf 1071952929991475342) (lf 17046986878) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100948774286038799349235726) (lf 9298113868637915480104) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8855486620552901755048) (lf 1130533257969762312) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 954862087519248530) (lf 3359103) (lf 738672806824542230) (lf 954862087519248530)) (node (lf 135802102669479) (lf 116553870213144) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 116559910174766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144046262788341934) (lf 90170355908644) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10551960982613777399830) (lf 10940039198) (lf 129753513033766) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 7379517370382741323804) (lf 4094009373) (lf 4094009373)) (node (lf 2056403) (lf 1135007169977630774) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 1130538759688732742) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617368583) (lf 3178789) (lf 6051171644292049518604) (lf 2617368583)) (node (lf 828755251310133384) (lf 954875284275494988) (lf 1062968266563715140) (lf 828755251310133384)) (node (lf 57729259970569) (lf 116558836432926) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 1080981565829988430) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603750407) (lf 3539285) (lf 828740402130911246) (lf 25840603750407)) (node (lf 1482805) (lf 756691601501437976) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078755400) (lf 954857684640202796) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 68727060930637) (lf 137998105182220) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 100615985488007) (lf 109955994902552) (lf 7969822184643240591382) (lf 100615985488007)) (node (lf 31339772813353) (lf 963882476215304216) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976533143) (lf 98961281515572) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507124990184) (lf 12349300792) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1368227) (lf 11544059948) (lf 129754720993336) (lf 1368227)) (node (lf 4228309023) (lf 7822338307344378200092) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 954875276826345536) (lf 15101305045) (lf 15101305045)) (node (lf 2089087) (lf 639585918440816648) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3195187) (lf 7969732107153134878732) (lf 1122313)) (node (lf 59926403915789) (lf 1597518) (lf 1062977062656868432) (lf 59926403915789)) (node (lf 5302231115) (lf 7379481348182792060968) (lf 5302231115) (lf 5302231115)) (node (lf 7449927751) (lf 139652204838996) (lf 7449927751) (lf 7449927751))) (node (node (lf 783713206178758790) (lf 3318163) (lf 6789140490831622602772) (lf 783713206178758790)) (node (lf 134702322573461) (lf 810742494416699416) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158341) (lf 9298113870836938735660) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507057627309) (lf 1130534357884059662) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 31337759285257) (lf 139646432993304) (lf 1071939182068891670) (lf 31337759285257)) (node (lf 12416614568) (lf 17046683672) (lf 12416614568) (lf 12416614568)) (node (lf 53332287332377) (lf 7896161325630509187124) (lf 53332287332377) (lf 53332287332377)) (node (lf 139104664576181) (lf 16846274670) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 125906229436549) (lf 98966985769012) (lf 14496235600) (lf 125906229436549)) (node (lf 581699) (lf 139648446742556) (lf 581699) (lf 581699)) (node (lf 6376054863) (lf 1144030862041055296) (lf 6376054863) (lf 6376054863)) (node (lf 8389533761) (lf 7305586267904576503816) (lf 8389533761) (lf 8389533761)))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 90169080578056) (lf 90119)) (node (lf 8412526040113556504708) (lf 1135006070465912884) (lf 16509747280) (lf 8412526040113556504708)) (node (lf 1728707) (lf 7527028273677414498334) (lf 1728707) (lf 1728707)) (node (lf 8523603999) (lf 1144031961552699456) (lf 8523603999) (lf 8523603999))) (node (node (lf 9740205143286557491204) (lf 3424567) (lf 9395798028) (lf 9740205143286557491204)) (node (lf 130303739125925) (lf 963886874261880899) (lf 9076870068527682142312) (lf 130303739125925)) (node (lf 1679437) (lf 7527082322370501181480) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 138552827412566) (lf 16040927463) (lf 16040927463))) (node (node (lf 9530605704) (lf 3490145) (lf 101165002326036) (lf 9530605704)) (node (lf 134702591025317) (lf 1008900880973791256) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610133) (lf 9298167914032467279916) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298240007368016167116) (lf 828743703551475732) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10330573011789929414664) (lf 89620667170844) (lf 101166076067876) (lf 10330573011789929414664)) (node (lf 516139) (lf 7379409283991684235292) (lf 516139) (lf 516139)) (node (lf 12691792317210438467608) (lf 123157382692916) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 134705544077493) (lf 138001057873976) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1335443) (lf 3293449) (lf 828737103596027912) (lf 1335443)) (node (lf 8486322024707362447522) (lf 1335360) (lf 891813886658396216) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 7527091324072197799966) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843877) (lf 13422411848) (lf 843877) (lf 843877))) (node (node (lf 13624254603) (lf 3195205) (lf 972854491232108556) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 1144031961552699459) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 129756131049612) (lf 109962437656616) (lf 129756131049612) (lf 129756131049612)) (node (lf 13282160193960348811304) (lf 1130485978969063432) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 46732801187861) (lf 3211639) (lf 891794094777991188) (lf 46732801187861)) (node (lf 30239992635415) (lf 1008905279020367896) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098997070630109332) (lf 11677466670) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140203907735787) (lf 137998776172566) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 85837127663780156267462668) (lf 1144021518205829148) (lf 1062939679261229092) (lf 85837127663780156267462668)) (node (lf 2056363) (lf 94568469331996) (lf 2056363) (lf 2056363)) (node (lf 104576584825608356753915930) (lf 8265042165009354391606) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805995245751) (lf 138005219033156) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11074084997) (lf 3391773) (lf 9002902895471056437256) (lf 11074084997)) (node (lf 10920940896786378440712) (lf 1080973869248479299) (lf 1044943972181000260) (lf 10920940896786378440712)) (node (lf 48933703852103) (lf 8265042151815214858270) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990851) (lf 116561923440716) (lf 1990851) (lf 1990851))) (node (node (lf 13758472325) (lf 3359055) (lf 747675608838094862) (lf 13758472325)) (node (lf 3691421747) (lf 711654505045000216) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434573) (lf 138549740404776) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449976939) (lf 698139315498287116) (lf 7449976939) (lf 7449976939))) (node (node (lf 30238247673875) (lf 85766403489816) (lf 10066886678) (lf 30238247673875)) (node (lf 105015642742935) (lf 138546787123224) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415315) (lf 9371909855430677545006) (lf 135804250415315) (lf 135804250415315)) (node (lf 62129856946257) (lf 891803996086911014) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14966579351) (lf 1144001175226966046) (lf 1107976775717650470) (lf 14966579351)) (node (lf 16980091061) (lf 954848888547180572) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 9371909859828724056118) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 130852286480464) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 6051198665889813790732) (lf 9597689991)) (node (lf 1400875) (lf 13690830915) (lf 1044943972181082182) (lf 1400875)) (node (lf 128107668906183) (lf 9371954882630858309662) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443580645) (lf 1135039055815114830) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961593097067773902854) (lf 3178841) (lf 78070694838286) (lf 9961593097067773902854)) (node (lf 31339638464533) (lf 10603446296) (lf 31339638464533) (lf 31339638464533)) (node (lf 7718232147) (lf 1135001672419377196) (lf 7718232147) (lf 7718232147)) (node (lf 139104396091627) (lf 698139315632504846) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 963857191810515078) (lf 13086867480) (lf 891795194289618966) (lf 963857191810515078)) (node (lf 35737953542185) (lf 138546787237912) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061571222) (lf 12080119860) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896691) (lf 13288824902) (lf 16577896691) (lf 16577896691))) (node (node (lf 29140078338053) (lf 95668450885678) (lf 655428) (lf 29140078338053)) (node (lf 12819292335) (lf 7896161312436369653788) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 1144026463994478656) (lf 16980353237) (lf 16980353237)) (node (lf 1148555360443678910) (lf 6789068426640514777096) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 7305658325498614562824) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 900827140072210486) (lf 134154915053656) (lf 88859811120682653817520134)) (node (lf 97926681115943860034904130) (lf 7527046288075924013086) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 17114587351) (lf 1144037459110920256) (lf 17114587351) (lf 17114587351))) (node (node (lf 9740205152083657170948) (lf 3391803) (lf 127552744914956) (lf 9740205152083657170948)) (node (lf 130303739076749) (lf 14228414548) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132727140421) (lf 7896026211044618059816) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577847527) (lf 9298240000213807661152) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013707411) (lf 3309923) (lf 118757188632596) (lf 12013707411)) (node (lf 134702322458773) (lf 95661806960664) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 8264952088618760306734) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298226494919463764140) (lf 1130512368053829652) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1269787) (lf 918841536836894748) (lf 118758262374436) (lf 1269787)) (node (lf 1548467) (lf 86871887822876) (lf 1548467) (lf 1548467)) (node (lf 123709622509769) (lf 139650057355316) (lf 123709622509769) (lf 123709622509769)) (node (lf 1103514964915290292) (lf 1130538758749208632) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 872488965) (lf 3162383) (lf 8781478916191355863048) (lf 872488965)) (node (lf 1384489) (lf 138551552344128) (lf 9076689898154307928120) (lf 1384489)) (node (lf 127007083520135) (lf 100066161770526) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892581) (lf 123158724870216) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3342661) (lf 8781541968785162420236) (lf 1155085)) (node (lf 131403384971407) (lf 15033983072) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523139655) (lf 9298077839840896450600) (lf 44535523139655) (lf 44535523139655)) (node (lf 128108608430249) (lf 85221278515208) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117110136283283) (lf 3187075) (lf 891794095449096212) (lf 117110136283283)) (node (lf 93696104703966975552176150) (lf 900819985864507416) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254343) (lf 7822338317239982850094) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203907735727) (lf 972859991139221526) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14832345229) (lf 89620801388574) (lf 9076770951952484466724) (lf 14832345229)) (node (lf 4362575925) (lf 95667980976156) (lf 4362575925) (lf 4362575925)) (node (lf 2056413) (lf 7822338321638029361206) (lf 2056413) (lf 2056413)) (node (lf 135805189939383) (lf 972886381565771846) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 738671712145571973) (lf 3522845) (lf 1062924286098538504) (lf 738671712145571973)) (node (lf 101716168335497) (lf 13423370312) (lf 118753162035268) (lf 101716168335497)) (node (lf 48933166964745) (lf 8265060166213724373022) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876069) (lf 131955086458956) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049477) (lf 3178833) (lf 108861181181966) (lf 95118293049477)) (node (lf 12282405043) (lf 819740897712504856) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 810742495222071340) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943819) (lf 10403020812) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447000599) (lf 98966985670680) (lf 127553416003606) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 954873077803057176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 131953073193006) (lf 135804250415303) (lf 135804250415303)) (node (lf 7584194665) (lf 1130522264866586662) (lf 7584194665) (lf 7584194665))) (node (node (lf 1843359) (lf 11275624488) (lf 1107976775717748774) (lf 1843359)) (node (lf 1135011022027194524) (lf 1134992876326354972) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 6510321693) (lf 9298239977124063477814) (lf 6510321693) (lf 6510321693)) (node (lf 114852565098911132447113276) (lf 1071975466825269336) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10134610055) (lf 3326247) (lf 6051207673089068548108) (lf 10134610055)) (node (lf 15772000427) (lf 1144026463994478659) (lf 1107994367903793222) (lf 15772000427)) (node (lf 127557845983430) (lf 138549069316126) (lf 127557845983430) (lf 127557845983430)) (node (lf 16443547813) (lf 9298122900026426048596) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671480971) (lf 3342681) (lf 82473304375316) (lf 10671480971)) (node (lf 93089501971846011145191444) (lf 819747494782369816) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 7822338316140471222316) (lf 14295916691) (lf 14295916691)) (node (lf 139104127639725) (lf 137998239301646) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7896026205551422750854) (lf 117653516083224) (lf 1062931982679834646) (lf 7896026205551422750854)) (node (lf 11511056563710617616424) (lf 14362001432) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1777753) (lf 109963242962996) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 14496784472) (lf 16577880243) (lf 16577880243))) (node (node (lf 99517413531813) (lf 11678277678) (lf 15972810820) (lf 99517413531813)) (node (lf 17114325167) (lf 9298113862040845713436) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 131948912164928) (lf 16980353181) (lf 16980353181)) (node (lf 8523849841) (lf 7969660047360073564168) (lf 8523849841) (lf 8523849841))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 9127460872) (lf 1597573)) (node (lf 127005338443943) (lf 1135007169977540662) (lf 135255768875116) (lf 127005338443943)) (node (lf 97926681115943859833552900) (lf 8855220868584682405918) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 16912449600) (lf 1843297) (lf 1843297))) (node (node (lf 13490004101) (lf 3375425) (lf 135249326424076) (lf 13490004101)) (node (lf 1062952877763674252) (lf 1144030862041055299) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551661581) (lf 963862685005905960) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 9372081019704308629600) (lf 16577781927) (lf 16577781927))) (node (node (lf 7748434236364146507923) (lf 3228009) (lf 134150351650836) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 1080959575597105176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771155) (lf 7896026214343152943150) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826572574767) (lf 1130531059751780372) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302683) (lf 963856087936163868) (lf 134151425392676) (lf 1302683)) (node (lf 1564851) (lf 756690503600504860) (lf 1564851) (lf 1564851)) (node (lf 123159866687688) (lf 954863182198341686) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975162455) (lf 16844980292) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1409392645) (lf 3162391) (lf 1044909887320522760) (lf 1409392645)) (node (lf 31338833174537) (lf 918844280247222307) (lf 1071957873766563896) (lf 31338833174537)) (node (lf 1035937878814244998) (lf 954849988058808350) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876131) (lf 138551887888456) (lf 1876131) (lf 1876131))) (node (node (lf 42334217805837) (lf 3260743) (lf 8707836057283482812428) (lf 42334217805837)) (node (lf 131404458745999) (lf 16912769148) (lf 131404458745999) (lf 131404458745999)) (node (lf 43435743043599) (lf 11274928168) (lf 43435743043599) (lf 43435743043599)) (node (lf 132506789159081) (lf 137997836746760) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117110136283269) (lf 3416479) (lf 8707836061681529323540) (lf 117110136283269)) (node (lf 105015777091751) (lf 12214255640) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 1080959575597367342) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372026984762366017710) (lf 1130538756467507222) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 52228882882575) (lf 954849988058832926) (lf 11140726822) (lf 52228882882575)) (node (lf 4094074925) (lf 7896017197248293535772) (lf 4094074925) (lf 4094074925)) (node (lf 2056415) (lf 9298077847537477845046) (lf 2056415) (lf 2056415)) (node (lf 1112522164304265398) (lf 1071965573368102982) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617319431) (lf 3473695) (lf 8707836055084459556872) (lf 2617319431)) (node (lf 128105521160357) (lf 112161125417036) (lf 134148203872324) (lf 128105521160357)) (node (lf 44535120437257) (lf 10603839518) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 1080980466318344270) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603750411) (lf 3375445) (lf 129751902421006) (lf 25840603750411)) (node (lf 16308953267) (lf 963856087935844376) (lf 16308953267) (lf 16308953267)) (node (lf 12396716465226540220488) (lf 819749694476828716) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1941613) (lf 137998105083916) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488019) (lf 10939269144) (lf 828744799372115990) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 1135017065582231576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 7527091336166825705524) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192107241) (lf 1130534359494672422) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 319523) (lf 918841537910636588) (lf 12348686392) (lf 319523)) (node (lf 4362592287) (lf 109961632350236) (lf 4362592287) (lf 4362592287)) (node (lf 8389369933) (lf 1008916274136809536) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054572732) (lf 1130537662727225452) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13355901063) (lf 3359023) (lf 90169349013516) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 131954482479182) (lf 1071975465952673872) (lf 8633859947400709554314)) (node (lf 1044953874296258696) (lf 8264916056523206393896) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7047274567) (lf 9298239993616737894484) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745353871) (lf 3473755) (lf 8707538824106122330132) (lf 11745353871)) (node (lf 101716973740181) (lf 1008898681950502936) (lf 101716973740181) (lf 101716973740181)) (node (lf 8929188018558074372242) (lf 963864884029276204) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057823917) (lf 137998239399950) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 31337759301641) (lf 548888) (lf 972859988790345750) (lf 31337759301641)) (node (lf 12416630964) (lf 16107044888) (lf 12416630964) (lf 12416630964)) (node (lf 53332287348761) (lf 9298077846437966217268) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727329169461) (lf 15838961772) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 125906229469349) (lf 1144009973803499566) (lf 127556637229126) (lf 125906229469349)) (node (lf 4362575929) (lf 131951865233436) (lf 4362575929) (lf 4362575929)) (node (lf 6510338127) (lf 1080980466318344256) (lf 6510338127) (lf 6510338127)) (node (lf 8523751489) (lf 82472499068936) (lf 8523751489) (lf 8523751489))))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 130851011411976) (lf 1597575)) (node (lf 100617059360903) (lf 117653516083264) (lf 1044936275599589432) (lf 100617059360903)) (node (lf 47834057990151) (lf 8264952079822667284510) (lf 47834057990151) (lf 47834057990151)) (node (lf 12986944728738600517712) (lf 7822338331533634011208) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 3506497) (lf 7969822179145682452492) (lf 1006739467)) (node (lf 25841409253391) (lf 14362632278) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939107644646129676) (lf 7527172394363048755240) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129453998121) (lf 139654889193596) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 15944596496389) (lf 3309935) (lf 7969822183543728963604) (lf 15944596496389)) (node (lf 31339772796967) (lf 98960341893144) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771093) (lf 95662746632238) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826438291535) (lf 10403102742) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10478020865789331144716) (lf 10469531676) (lf 8560118002699601379364) (lf 10478020865789331144716)) (node (lf 1466539) (lf 92369446043676) (lf 1466539) (lf 1466539)) (node (lf 1007709) (lf 12214337590) (lf 1007709) (lf 1007709)) (node (lf 13798732086116386390070) (lf 127553751547972) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 891787498379329544) (lf 4630683653)) (node (lf 57728185999397) (lf 109964249645128) (lf 9076770962947600744504) (lf 57728185999397)) (node (lf 44535120453701) (lf 10603724830) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892515) (lf 13690847308) (lf 1892515) (lf 1892515))) (node (node (lf 11610988683) (lf 3391821) (lf 6125057700878335901710) (lf 11610988683)) (node (lf 1071961176664260750) (lf 17046683715) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100949364644900102929465358) (lf 117659019165736) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1049465172316979368) (lf 1130534357481406472) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 954862087049461892) (lf 3383707) (lf 7305649325995941199894) (lf 954862087049461892)) (node (lf 135802102669463) (lf 117653516058648) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511405016791359471638) (lf 9371900848231422787630) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1144045712696983726) (lf 11141341222) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10551960982613777399822) (lf 10603749406) (lf 130853024677926) (lf 10551960982613777399822)) (node (lf 8389107757) (lf 100066027552796) (lf 8389107757) (lf 8389107757)) (node (lf 1728667) (lf 116560447045686) (lf 1728667) (lf 1728667)) (node (lf 1024123) (lf 118757658394704) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764852231) (lf 3195173) (lf 78074720927756) (lf 4764852231)) (node (lf 1044936279962468516) (lf 963882476215304259) (lf 1098997064119550020) (lf 1044936279962468516)) (node (lf 57730333810761) (lf 9371900839435329765406) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564549) (lf 14362001486) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789794823) (lf 3359063) (lf 7969822180245194080270) (lf 43432789794823)) (node (lf 31339638579237) (lf 774706000279355416) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 963864884029161516) (lf 1728595) (lf 1728595)) (node (lf 62129722466349) (lf 1044920335097200652) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118208171532423) (lf 109955995164696) (lf 8707691947592964833302) (lf 118208171532423)) (node (lf 31339772813337) (lf 1080976068271767576) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804653068439) (lf 954862082686713908) (lf 135804653068439) (lf 135804653068439)) (node (lf 16175186156) (lf 12349038648) (lf 16175186156) (lf 16175186156))) (node (node (lf 1400995) (lf 11543273516) (lf 130854232637496) (lf 1400995)) (node (lf 8523341879) (lf 8265060165114212745244) (lf 8523341879) (lf 8523341879)) (node (lf 15101305037) (lf 963882476215304256) (lf 15101305037) (lf 15101305037)) (node (lf 8523800687) (lf 7305550239107557474312) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 22541666164743) (lf 3391797) (lf 9002749775282748817420) (lf 22541666164743)) (node (lf 11068316684945203691532) (lf 138546787237955) (lf 1071984262045827152) (lf 11068316684945203691532)) (node (lf 15772262603) (lf 7527055300772736909352) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 123159664394326) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722761) (lf 3375457) (lf 738671707312914452) (lf 9597722761)) (node (lf 103916265447589) (lf 819749693805658136) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 9371900847131911159852) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104127590605) (lf 698140415546802196) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 48929945329673) (lf 139651063988248) (lf 1107967979624726550) (lf 48929945329673)) (node (lf 499763) (lf 1144052852273938456) (lf 499763) (lf 499763)) (node (lf 48933972287513) (lf 116560312827956) (lf 48933972287513) (lf 48933972287513)) (node (lf 134706483601589) (lf 16375832692) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 6641602578041397330052) (lf 98961281540148) (lf 15570108496) (lf 6641602578041397330052)) (node (lf 614467) (lf 9372080982320913285148) (lf 614467) (lf 614467)) (node (lf 8523604055) (lf 1008923970718318656) (lf 8523604055) (lf 8523604055)) (node (lf 8389402689) (lf 675614716265152520) (lf 8389402689) (lf 8389402689)))))) (node (node (node (node (node (lf 548871) (lf 3227907) (lf 7305649318299359805448) (lf 548871)) (node (lf 1368103) (lf 1144013269854871604) (lf 127557845188696) (lf 1368103)) (node (lf 46734412161093) (lf 8855193846986918133790) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321431) (lf 1080987063388209216) (lf 15101321431) (lf 15101321431))) (node (node (lf 9740205152082650513412) (lf 3506487) (lf 108861046964236) (lf 9740205152082650513412)) (node (lf 130303739125901) (lf 1080980469741125716) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921925) (lf 7822230227550390878248) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577798375) (lf 139652339056726) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 3514795) (lf 9932668948) (lf 1204243)) (node (lf 134702591025301) (lf 11543085080) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 131952938975276) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298240007368016167084) (lf 85222083821588) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10330573028832560988180) (lf 85766403784732) (lf 11006410788) (lf 10330573028832560988180)) (node (lf 417835) (lf 7526983236581629083676) (lf 417835) (lf 417835)) (node (lf 12691792317210304249880) (lf 9371954894725486215220) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1135041812513980628) (lf 1130512370469748792) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1597587) (lf 3326217) (lf 7969822176946659196936) (lf 1597587)) (node (lf 8486285992611741450374) (lf 548928) (lf 7969885253729721565240) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 819741998834958366) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 942181) (lf 1144024264971239496) (lf 942181) (lf 942181))) (node (node (lf 11476787339) (lf 3227973) (lf 1062926485121695756) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 1144031966183538774) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062970472097464460) (lf 918826688195428392) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13282160193960214593576) (lf 1130494775062216712) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 83418980840614172431630340) (lf 3252619) (lf 81369229721620) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 12080021528) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364884) (lf 1144009971319963694) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192090799) (lf 891797948437413910) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10537312397) (lf 774706001822973982) (lf 1107975676206022692) (lf 10537312397)) (node (lf 2056347) (lf 9297933718055750565916) (lf 2056347) (lf 2056347)) (node (lf 1827037) (lf 109963377180726) (lf 1827037) (lf 1827037)) (node (lf 140204310323415) (lf 108862053679174) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 10000375941) (lf 3440925) (lf 9076689871766028861448) (lf 10000375941)) (node (lf 101716168335525) (lf 1080973874818842696) (lf 1062958370958917700) (lf 101716168335525)) (node (lf 57729796874311) (lf 109961766567966) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990819) (lf 117661435084876) (lf 1990819) (lf 1990819))) (node (node (lf 11611119757) (lf 3408207) (lf 8781397854696597929998) (lf 11611119757)) (node (lf 3557187603) (lf 774704900767711256) (lf 3557187603) (lf 3557187603)) (node (lf 53331750412361) (lf 139649252048936) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040960235) (lf 698140415009931276) (lf 16040960235) (lf 16040960235))) (node (node (lf 17044108140551) (lf 86865915133976) (lf 108861718052886) (lf 17044108140551)) (node (lf 135802505322663) (lf 139646432968728) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748119) (lf 8855446057362144362542) (lf 119311441748119) (lf 119311441748119)) (node (lf 7584211049) (lf 1130512369261789222) (lf 7584211049) (lf 7584211049))) (node (node (lf 8191210140077751713934) (lf 774711505823563816) (lf 972868784883367974) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 963856087936139292) (lf 12684992669) (lf 12684992669)) (node (lf 6510321749) (lf 8855446061760190873654) (lf 6510321749) (lf 6510321749)) (node (lf 2056427) (lf 138004682096720) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 81373255860236) (lf 10134560903)) (node (lf 3154485291) (lf 13691805772) (lf 1062958370958999622) (lf 3154485291)) (node (lf 119310502125705) (lf 131951999451166) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241445) (lf 16912449614) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961593105863866925062) (lf 3211609) (lf 1071934784022282254) (lf 9961593105863866925062)) (node (lf 64325255864357) (lf 1134993975837704216) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839151123) (lf 1144008871808335916) (lf 5839151123) (lf 5839151123)) (node (lf 132507057873101) (lf 747682759824424974) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 963870386419851410) (lf 116559171977240) (lf 82468741349398) (lf 963870386419851410)) (node (lf 35737953542169) (lf 1080980466318344216) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076770979996205891734) (lf 1135006070465888308) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443662547) (lf 16845946950) (lf 16443662547) (lf 16443662547))) (node (node (lf 88255274378863047984037892) (lf 900815587818102830) (lf 14496235588) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 8265096193911231774748) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 116553870327872) (lf 14832803997) (lf 14832803997)) (node (lf 1148555360443547838) (lf 666607516205088776) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 101164197019656) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 12215148598) (lf 129757942218856) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 94568603549726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967038111) (lf 16107044928) (lf 14967038111) (lf 14967038111))) (node (node (lf 11342520455) (lf 3473723) (lf 129751768203276) (lf 11342520455)) (node (lf 846771849111306380) (lf 14227767363) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162629) (lf 8264961092519480180776) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 9372026976508780085344) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161191059) (lf 3342691) (lf 127553281785876) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 918829986595848216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974708232082422267924) (lf 98967723868206) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9298240007367613317292) (lf 85222083919892) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 237595) (lf 107212853329948) (lf 127554355527716) (lf 237595)) (node (lf 1548459) (lf 9297870667660967264284) (lf 1548459) (lf 1548459)) (node (lf 123709622493385) (lf 900819985864589366) (lf 123709622493385) (lf 123709622493385)) (node (lf 1135041811574325428) (lf 108862053597252) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1409359877) (lf 3211535) (lf 891787497708224520) (lf 1409359877)) (node (lf 31338833174565) (lf 139648916504640) (lf 972878680488017976) (lf 31338833174565)) (node (lf 127008023044231) (lf 9297978755151535980574) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925349) (lf 9298167929425630068808) (lf 1925349) (lf 1925349))) (node (node (lf 24740957888523) (lf 3162439) (lf 972854491232206860) (lf 24740957888523)) (node (lf 105015105872015) (lf 16107462768) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028331806791) (lf 9371864816135868874792) (lf 61028331806791) (lf 61028331806791)) (node (lf 132506789388489) (lf 137997836648456) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 99516339626117) (lf 3219847) (lf 8560181044298291658772) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 918834384642424856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106488855) (lf 8855355985369596788782) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773485231) (lf 1044920335768289302) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8117414155484147122316) (lf 900806791725080606) (lf 101166210285606) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 9371729701549977747484) (lf 4362575917) (lf 4362575917)) (node (lf 1810587) (lf 7896125297933001785398) (lf 1810587) (lf 1810587)) (node (lf 1144050111280365782) (lf 1130522267014070342) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1105927) (lf 3359007) (lf 1098953083654373384) (lf 1105927)) (node (lf 128105521160359) (lf 1135017065582231619) (lf 127550328799300) (lf 128105521160359)) (node (lf 57729259986953) (lf 8855355976573503766558) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 9372026965513663807564) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552835717) (lf 3211601) (lf 9530114062) (lf 112711552835717)) (node (lf 12148170899) (lf 85766202163224) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 7527082324569524437036) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943787) (lf 16845471756) (lf 16040943787) (lf 16040943787))) (node (node (lf 47830836371475) (lf 100066497314840) (lf 129752439291926) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 963880277192015896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 9298239972726016966702) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129722695761) (lf 1044926383417786406) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1843357) (lf 94568939257900) (lf 8560262118987189125158) (lf 1843357)) (node (lf 1564735) (lf 1144000075715313692) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 138550679928886) (lf 6241820749) (lf 6241820749)) (node (lf 139104664527037) (lf 1130533264412213352) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11208351879) (lf 3457321) (lf 82472767504396) (lf 11208351879)) (node (lf 11745452171) (lf 116553870327875) (lf 8560262136579375169606) (lf 11745452171)) (node (lf 118760746303624) (lf 139648580960286) (lf 118760746303624) (lf 118760746303624)) (node (lf 1892455) (lf 123159530176596) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 3359067) (lf 6789077440436839301140) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 900812289282998296) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 7896125292435443646508) (lf 16309215443) (lf 16309215443)) (node (lf 130307900154029) (lf 891797947900542990) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13745439023113) (lf 131948912074776) (lf 891795194960723990) (lf 13745439023113)) (node (lf 101717107974313) (lf 1135024762163740696) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287348821) (lf 7822338320538517733428) (lf 53332287348821) (lf 53332287348821)) (node (lf 16309182643) (lf 16846094424) (lf 16309182643) (lf 16309182643))) (node (node (lf 95119098552453) (lf 11677491246) (lf 16509747268) (lf 95119098552453)) (node (lf 17114325151) (lf 9371900838335818137628) (lf 17114325151) (lf 17114325151)) (node (lf 9298167940976408625308) (lf 639040) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8523849825) (lf 8559955857719852957704) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 118756383326216) (lf 1138823)) (node (lf 100616656707719) (lf 13086867520) (lf 891813885987291192) (lf 100616656707719)) (node (lf 1630279) (lf 95668115193886) (lf 1630279) (lf 1630279)) (node (lf 6510338129) (lf 17046683712) (lf 6510338129) (lf 6510338129))) (node (node (lf 110512261111941) (lf 3408193) (lf 828739301813977100) (lf 110512261111941)) (node (lf 8707709974640019669132) (lf 1144030866671910996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 1008898681950699560) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 138554572243056) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 3309929) (lf 828743699860488212) (lf 1220629)) (node (lf 9002857884217955877012) (lf 11677319192) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307530389) (lf 8264961095818015064110) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856700463) (lf 1071941933398343700) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1269907) (lf 1080949679992627228) (lf 135250937036836) (lf 1269907)) (node (lf 1564843) (lf 7379454319987958022172) (lf 1564843) (lf 1564843)) (node (lf 123159866671304) (lf 963870381587300406) (lf 123159866671304) (lf 123159866671304)) (node (lf 69826975162423) (lf 118757658394692) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 2483134469) (lf 3277079) (lf 1062924286098440200) (lf 2483134469)) (node (lf 57728185999399) (lf 918844288233209928) (lf 1098979471933440056) (lf 57728185999399)) (node (lf 8486466154191170060422) (lf 963857187447767070) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925351) (lf 139651399532616) (lf 1925351) (lf 1925351))) (node (node (lf 9887797112474035109892) (lf 3293511) (lf 6789068429939049660430) (lf 9887797112474035109892)) (node (lf 855780147877691534) (lf 16912449603) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61028197523471) (lf 1134999473396236328) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080992019110461640) (lf 1130522262853320712) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 810733704834072708) (lf 3506557) (lf 8781623037976501747732) (lf 810733704834072708)) (node (lf 105015777091735) (lf 112155286831128) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 11677581358) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1080995317913796782) (lf 11007123492) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10551816850382935736334) (lf 1080950779504255006) (lf 118758396592166) (lf 10551816850382935736334)) (node (lf 4094074909) (lf 98966515908636) (lf 4094074909) (lf 4094074909)) (node (lf 1826971) (lf 1008906378532208694) (lf 1826971) (lf 1826971)) (node (lf 1144050110474928310) (lf 1130534361642156102) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 4764803079) (lf 3490079) (lf 9002983960264349253640) (lf 4764803079)) (node (lf 128104447385737) (lf 112163272900684) (lf 135247849717828) (lf 128104447385737)) (node (lf 57730333745221) (lf 1144001175227056158) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852630117) (lf 14227767374) (lf 7852630117) (lf 7852630117))) (node (node (lf 43432789794827) (lf 3391829) (lf 130851414065166) (lf 43432789794827)) (node (lf 16308920467) (lf 10469212184) (lf 16308920467) (lf 16308920467)) (node (lf 12396716473473078771788) (lf 8264961094718503436332) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 68726792478797) (lf 891797947766325260) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118208171532435) (lf 4496818200) (lf 7305739397988488773654) (lf 118208171532435)) (node (lf 1515577) (lf 112155421147160) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 8264961099116549947444) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507124990184) (lf 1130537658029604902) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 417827) (lf 954857684640227372) (lf 118759604551736) (lf 417827)) (node (lf 8523358271) (lf 9298059818845317169180) (lf 8523358271) (lf 8523358271)) (node (lf 6241755165) (lf 13422362688) (lf 6241755165) (lf 6241755165)) (node (lf 1139548160517701820) (lf 1108016360619688046) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 6789140486433576091660) (lf 13356032135)) (node (lf 1417261) (lf 1335374) (lf 1098997064119550032) (lf 1417261)) (node (lf 127557845983368) (lf 8855211866882985787432) (lf 127557845983368) (lf 127557845983368)) (node (lf 7047274535) (lf 9372026969911710318676) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911371) (lf 3490139) (lf 6125057704176870785044) (lf 96217938911371)) (node (lf 99517816152213) (lf 11274616856) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 11543363628) (lf 1744981) (lf 1744981)) (node (lf 139104396091597) (lf 1130533258372415502) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 48929945346057) (lf 1597464) (lf 1044917583902015510) (lf 48929945346057)) (node (lf 101717040857256) (lf 1135039055815114776) (lf 101717040857256) (lf 101717040857256)) (node (lf 48934106505241) (lf 963869282075787316) (lf 48934106505241) (lf 48934106505241)) (node (lf 13724936101522781798452) (lf 16846258284) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 99517413499013) (lf 1144009971319988270) (lf 129755660517446) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 9298239962830412316700) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523620447) (lf 14227767360) (lf 8523620447) (lf 8523620447)) (node (lf 8523620417) (lf 6789077433839769534472) (lf 8523620417) (lf 8523620417))))) (node (node (node (node (lf 1204363) (lf 3211529) (lf 134149546344456) (lf 1204363)) (node (lf 127005875364007) (lf 123156241842240) (lf 1062950674377506872) (lf 127005875364007)) (node (lf 98531217821735768226848834) (lf 98966650126366) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15101321433) (lf 8855355999663247949896) (lf 15101321433) (lf 15101321433))) (node (node (lf 2885804043) (lf 3522881) (lf 8560117989505461846028) (lf 2885804043)) (node (lf 61026049777679) (lf 14362001475) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 900812289685913640) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282160193960349040712) (lf 137998641618964) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 29139004497941) (lf 3482023) (lf 8707691946493453205524) (lf 29139004497941)) (node (lf 31339772698647) (lf 918833285130780696) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269854716114) (lf 954858784151830574) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69826438291503) (lf 16845553686) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10478164980977407000588) (lf 13087506460) (lf 891802890871013412) (lf 10478164980977407000588)) (node (lf 1466523) (lf 9371702679952213475356) (lf 1466523) (lf 1466523)) (node (lf 778323) (lf 1135007169977516086) (lf 778323) (lf 778323)) (node (lf 13798700558169410289718) (lf 138004279394372) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4630814725) (lf 3473689) (lf 7969885227341442498568) (lf 4630814725)) (node (lf 57727112224777) (lf 954873077803057219) (lf 8781695115361749106744) (lf 57727112224777)) (node (lf 48933166964805) (lf 1134993975837982750) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990891) (lf 1135019264605536332) (lf 1990891) (lf 1990891))) (node (node (lf 13758472331) (lf 3440973) (lf 90169483231246) (lf 13758472331)) (node (lf 1071961176664227982) (lf 17047249022) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644899552838074382) (lf 123156577386536) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080992019110232232) (lf 1130537656016338952) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 954862087519248516) (lf 3473791) (lf 91269531746326) (lf 954862087519248516)) (node (lf 100617327796375) (lf 123151745286168) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215052822) (lf 8265105211006091182126) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1974385) (lf 16845684774) (lf 1974385) (lf 1974385))) (node (node (lf 86441664369572064459407374) (lf 13087522846) (lf 134151559610406) (lf 86441664369572064459407374)) (node (lf 8389107741) (lf 900805692213428252) (lf 8389107741) (lf 8389107741)) (node (lf 2056395) (lf 8265105215404137693238) (lf 2056395) (lf 2056395)) (node (lf 1040507) (lf 127553751547984) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2617434119) (lf 3260709) (lf 7305550241306580729868) (lf 2617434119)) (node (lf 1044928033423917192) (lf 963882483530252364) (lf 1062977062656868420) (lf 1044928033423917192)) (node (lf 48933703852041) (lf 8855401012569777553438) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852564517) (lf 1144031961552699470) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863536647) (lf 3408215) (lf 8560117990604973473806) (lf 43433863536647)) (node (lf 31339638579221) (lf 783713199668314136) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167571) (lf 1008900880973955116) (lf 5839167571) (lf 5839167571)) (node (lf 68726792429645) (lf 1130531059214909452) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 118209782210711) (lf 112155286855704) (lf 8781478923887937257494) (lf 118209782210711)) (node (lf 35737953558569) (lf 13690830872) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 963869282075672628) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175186152) (lf 16845832248) (lf 16175186152) (lf 16175186152))) (node (node (lf 1466531) (lf 13087637548) (lf 134152767569976) (lf 1466531)) (node (lf 4228243487) (lf 112160655638556) (lf 4228243487) (lf 4228243487)) (node (lf 16980386013) (lf 1080976068271767616) (lf 16980386013) (lf 16980386013)) (node (lf 115457101795695841518534718) (lf 639585919246123016) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 22541666164741) (lf 3424565) (lf 9076536751577721241612) (lf 22541666164741)) (node (lf 11068532865973856059428) (lf 138551552344142) (lf 1108013059601662032) (lf 11068532865973856059428)) (node (lf 13758980235) (lf 8264925063722461151272) (lf 13758980235) (lf 13758980235)) (node (lf 7986798663) (lf 131955757547606) (lf 7986798663) (lf 7986798663))) (node (node (lf 1171597) (lf 3408225) (lf 9076536755975767752724) (lf 1171597)) (node (lf 103916265447573) (lf 94562295316504) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135158293) (lf 117659287601196) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104127590573) (lf 1130494775867523092) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 48932092846101) (lf 711654507528044572) (lf 91270471270436) (lf 48932092846101)) (node (lf 499755) (lf 6198817663272125448220) (lf 499755) (lf 499755)) (node (lf 53332287234073) (lf 9298113875234985246772) (lf 53332287234073) (lf 53332287234073)) (node (lf 139104664461525) (lf 16846323828) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8412526040113757855906) (lf 954862087988478004) (lf 15838576720) (lf 8412526040113757855906)) (node (lf 680003) (lf 6420223629252828135454) (lf 680003) (lf 680003)) (node (lf 6376054815) (lf 1080981565829988416) (lf 6376054815) (lf 6376054815)) (node (lf 7584096321) (lf 7969669054559328321544) (lf 7584096321) (lf 7584096321)))))))
set_option maxRecDepth 524288 in
private def p37731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ae29f0c5b90b6615829efc38f056d20d64968834a7bb0c7c10653db8aa24f6619e8166a7af0c1c28e878ca7ab0c1c1bd53d3867a0de217ac2ff05ea0ea29aac1d526a94f460848152a6ff1a24200937ea79f188428d8596a6ff11949bf53cd8c7618f401453cb87f60c9c9c693af273f4e7c45b45538aa6170a985c4010d0e119498553c98ed20ea29e3c755277522ae0ed8228901b20344554923925a248a9e2c8a501094f0e00f80d0a783075402a93558d024d52046c6c70e11022e045800101194efe19d8228a77b0fe40198412a7771b1c39b53b98eaa1a1439b53b78eaa4ba29dac84510a14d0613883a8914b4d0445253b3806615a29d8c1d50d020c9c10653af83aa1a0c10653138d164c4a9d6c93511fe18729a4c1d502ea0c7c9a4808aa757084439c53a987f60754341820d084a0c6c29587b4a74f22dc9cf820aa74b069c023931ea7470fec33f852d08494e8696388b0a73f23ec4355399916e4e6434f539d8b6612829cdc68d0f72152e31f873c8a8f152c2a385c2a73323ec48b53978d46108c9988910a72b18fc3c3456987f2197428084128acf159c2d88568a72701dc972539189d215929c7c50308254de61939378a71b19fc29a8424838b07149b1538ba6de015c48b938981124e1e47d8824a70b019c04d43538d2601ac21b435186a20e541a953838cca1af29bcc1d526f14e06071886990d220c64938830a6ff153c21b537d802200340b1537b801a05929bcc67700be0832218c40108614dde48d8836863301c421a431586320e3418a52c580ee4b129bac54d0861242e315879b121624bc492416b8b5a169c1f487e682cf05ac00c8166a6e70d943c7537183b201240fe478f964e0dac6b2478b821604da387c78f0c621e2a385c70f0c5e1c2a439c91f10e54dbe33a86a2a6db099c152536b86920cf412e53698eca1e229b3c3e506954d963238028a6c7042c0b24919912624620f3c1d3006e09ec0f35361821604f29afc13306254d76363870c8f6f1d943c647b38f6618e43db4741a3fe48043a091fc84571a541154885925622129adc33d0ac54d662758770a6af07741358028a677015c99d5355864208329a9c01b0c954d46341842387f6108a42ec03110b94d3e1fd806308494d3616683a8a697076c348864aa69308349a3c73b10394d16089854709e94d0e126869100d2089a42ec1d3089208c402a81e7010e21749a0c92f103d4cfe39d891091a723ec469533da662233299dc3fb0846021c457892d1039236649588d8a673192c3e2876b0b854cde34286b8a66b074c96081ea88230fe42085333806e00fc834441f87f6107a998c92d115d4cbe2d785c109454cb60e981e6a6571a1435b53258f8a4c92994c3f90ca6114c20853278e6e09a41d453258ece170a991c65308ae1a8a990c7830fa94c7e08581388fd318441f787e8a63b178c251531b8f8618343d587e6a6331f9419d82be9d2b06441ed814903753a3e0c883df01c206f2746c77f0ef2192a706c53b1c17204c4294e079d1a383470387ed1c153a3674a8e8f0fe23a3274ac7f50ff63a523ebc5e90fad04fe3e087d50fae1d94334864a827704ec008813e900b0764022866d060a094c10148038016201440153178d9a120a21cc075087120f6495883c887310042af869308714c561f687eaa627076c19c824f04514c4632a81e6a61f0fa43f2530d8a3a1642985c54d086d4be633286b8800f001c00092f8a6130b541d45307859a0d32474c54f0871202600f81648b0720244748582a60b042c0b447eb8f861faa490c4e90b85203640689209df33bec77c85c2a6074bfc489530191f622aa97fc92f10b94bf63b287b4a5f71a2497a4b4d8a062d32431c04b061a04f2408c81110c502ae0cc80aaa5f3194c35192b908254bde48d88e88867100421952f5880210d2979c68f0d2e0ae296ec1db25b94b9620092e4a5bb08a4345869708e5213e96e884ea5e312ec977c81510a94bb630692eb8f861fa2974c6c70e654b9e3e1822b0d221a543f552e58d2e10d2971c69504514b860ed822aa5bf042c0b152dd927a23f2095c131025600a296dc26905794b662f18520a5af100421c52d588021a5c21c52d383b61a5c115482b924e20aa462c93d118920ce48d8832a5a31d943c352cf8bba128a966c5df25970f14964c7c10fad4b1e49788a4a58b1a5c11452c391fa237649e88dc9193211447f4815902a2322438c93510e1238635a84769027204c47052c1915623ec43052bf914a24bc47352bd90fe24ac42347e58f861f9295dc0070002194c20886a3257322944978912a56f1b1c38352b584d20ae2360c6870d6d1afe35f862d0d814ace31c863f0e654ac6316862f0e654abe40b8936a55b07740ef83a8a55709a414a52a981a60b02953c47f0b854a9644b8845926a2112951c1ed07820a3a43ec93510f94a8620184050b854a7e26f853aa53b0b3494dc26907820ea244fc18f0bb20682432c933112d206e40d88dd0a751cee49688648e731ce431b873a9033206444f4877923e21da43ac93d10e94a660858028a52f13a42914933926a24ca94ac895252724f44274857920e215a49dc93d12754a461e08290a51f17d42fc8c54902f205c425528d831e17341d881a0a51706442fc83d503754a2623e84a0a50f4a1c72684c31cc54a1e26584d11c79) (ReplayFast.packedGroup 6 0x71a5e9c6090c4528e61ce8354925f202c4354915a316019c48a80110056010451c892f02ca06c49c68bd3217e41ce258805d279641cc971868b044e0a6c075882f10624b1c45984230c4a19fc8d3907f21ef1244208507380ba12c483991812716027407290c1905e20c496388b320b710446e9c62508452f4e0338a391256462235dc6630eaa1aea497c067147224ac48a8011231624bc8cf81649473462c860931114712d2e2589188947342fc9c68067122a00440b48165036243048c5804120b6010c0158a39169628ec64f81c91ba62f4c87b836b0672466c83b919921f6467402e9428a1ef462402e93cb20e6460487b9183285302748d181191002228a9e5c05d288622cc41880e5013a41d29c6c09312294e2e8398491230143060338432a17b4ae49c6491580ce245485e809b04b2461285ec0670136019c21989152316430408190bd049a461285ed0bd26234c448c450c180ce10cc860918aa17b08b48c4917f217a4e2c87c831b260942f685e83fb217e45fc83a81d526a24e2c04e803511720c6c407810702d14ea66d09350a74f19d4211538d8ca61a82990c68f086d430686091889b434cf426c491580ce462c2198915270a09449909189262208b46d0831b22fe4e2e9a8939f275d4c8603384332633462421e9186922b019c04d80670866416c8c48103045a2454988c4b1217d468e24893289b432d2c6d083611ba5467e0e68594a0b7416c860c447087a468a82dc067086646ac229919e922b463c3a986750d4a244448a933111a2108c26a805d20b6124486052e7806a200a05dc0bb00514ace95987aea3534ac4995486981ce21a41054d358e920a7c2598d34927b463c11b917e926b1a44113492f925e46a421e91a0925f1144222919e925b1a5c21b492b8d1210da493c0632751247e227938a921f0fa498c490d8cf64e9a483c1db25cd2416039942891f7018c9e548f987f64e3247ac1d3262123ce3e093208343063c0d041b7832206da0dec19103791f363de87cc83d7074c0f541e983a607a20d1c18f034506960c781a4833b063c0ce419f831e067a206c3f90819103e1fc840e882b0fe420a41bf832206fa0ddc191037506e60c881b8841f0754107442587f61092105c1d504151f7e3df87de88430fec210442787f6109a450c457286921664508858909b22844264893920e2412420c9071081203e449880e904f224c413480b91f6202a475c8fb11d522de47d88b69183247c460486f923e21ba43fc92b10fd223649a888c900f24d440348bd926a22f2447c93d111d220649e888091a3249c46842cb925e0b2a414c92f1051200649688008c57243c31548f1921a18aa2d2c8f90b4923be47985a4912323d42d2488f91de1692446c8f10b490e26448838890f7223c1c44807911a0e22165c87b0595002e403800a90032004005480b9016002a407c80f0015510e34180630962108aa20c68f08614fbe02e93eea75f018c9d7431988020c629acc7c526b1079e32d81e6a68b10149a2535180c64d42999c03b26654c5e20193168faf1f043eb4e8f8c063a3a08ac19702291dc63e2877084eb077413a47e38f861f8a3f3c7c30fcd089e0ed8226844b076c11244838806120a0d7c193035d08160ec82048407076410141ff83b207fa100c1d90401088e0ed82228da71f1c36947d58f821f523e9c7c10fa51f463e087d0886f100421b42d983be0b6227ac40509e907f60ec81fc838f06540e347d98f821f62971c07325c54c4e0399312a6370fa498d47e98f861fa2969c07725a542f602e8063217950fe1ce8397069950f61598738905b20b4451542588ae5092a1dc24d281d4d0e2af8693067a4bf299fc0ed0051083633b81d5267e083214cc2fb07510a4e149838f053123de2d28389268623da9c7c457271d50e603592f4a86f02740735435807a4e3aa19c06b28631a3c97a435388ce10042a68352a85f1b1c382542d8386058a94ec3e52539212e42583892687241c4484229849a01a40ed93430d220aac1588228a853042ca14542b80d209349df486d912621b29eec23727b950a61a48168845308a419883a8a84f1b1c3255425807a4c8c95c938ea67f4cfc35152e383b60d24971542388ee4bd2457c8af125a20740b78084a843076c19d869504494efe0ed93bea6eb1a4c9ba48d7926a235a9c7c3f90ca64e3a952d2a507ed504e1fd941288270fe4209541f83aa08329eec1d50cee4f72a0ec3c507514e9e0ea93ef053e4e9aa0dc175011508ae03981db069208aaa0cc893104e022aa0bc1a7026d503e0ed940ea82b00bc0be8088a82714bc2125411a7260d42962c1db06764b12a07c3392589503603892d6a75b4eb446b540b8ca24dba9dfc695277d23a6200869711d150260e68166a80f245c412c8fb104a021aa02c07725a9500e3e58e969233209c48c86a0a80324644134559821205cc0a945538ab2154a9ffc86d0c56224c487537f80ea4dfa9fec5170b854fee2bc8b68905b24b441653f98086026a48dc1c102c9222e49e888b071120de41b891b10454d2611a934899e71f2c67953f787820c5a9fac7650f5d4fce25b93e927dd4fc633186c70eaa1c229f7c67b096e108a9f6c63f0e6d10d6200868908d210d2294c1db2589149629285a90a514fae21193e981ce4f9e41888b2a7cb18bc39b53e38d0e)) (q (ReplayFast.packedGroup 6 0x45060708c80a01b01d42194ff3a282403403180611fe540368a0900d00be3fea8a0c05300aa015c8a054bb8cce52e60228200a30311a48c052618cca4982a5bc7370c5e1ada94cc06d253152d6341820aa83b1e343c382cd283952cea4383a89ba701bc6e954b18a3a218aa57c10f026d52b60298086a9570fbc30887e6a95318243f354a780e250c2a52c30302754e3e0179415114a4e3aa51c82510d520b6037882ca94319dc9915401a8021a8a9f6c63927d941ce017845920e5527e0248200a93b153c96b549b90d6526621d8824a8f7012ca3d54978cce4cdaa4ac76905b1524e113929d11555246039833911552dc6025866d061a080a5b0cb6109862dc2a47c55b25ad52360d685eea62f029498b548b80920412a44c2770c9a080283ec087270e41f248cc675089e00c432a8918a90f1b3c13a548580660222a41c63f0c5e1e32a40c247281d246648c80868a9315242a185c2824f049c0f45079808e069c9d2878b09ee0b6c83c8412a8ff0c0c09b547d82a614ac96b547b84aa199ca1bc30304050b9e1739436a8f301d497d54558cc210429a3c67d005a4d1aa1bc65f03d143de33090f6a7d319ec01693e8a82711f436953fd859a0d3a255c8ad104e021a093c4ab024d4fae33e8055268f0a7c043934704154fa6257933aa7cf1a249d1c4650d794dde34586bca67f1a5c113506d85fa41b2973c03d05ca07a28d6c46b008a095c9c251a78a9e460a477c8d911dd46863368202a333169c2b2513d8c5a4bd289dc045013543fe1e092aaa183032c25250bd80d2026a832c257008a01a4832507f8cce080283ec9170d4941ee01f866120e60b9483cc8ad102207a283bc259013541ce2818412a0db0a240fe50658d16199c455822704064a74100485f872e0a5221ac06b086920ce02281fc895720cc42f44a5894a16ac2554e23807a51526e9c2b3116b1a44970483182164cfc9b1482d856624d22acd0bd12b5146e279876d0229053e28d93fc81d30184a09400983620742001d0bf25ce388c128806902061a2c113829b029e11a4235843b23164684258805d01d220b4001907b013a124401c90c0800701a4128868b044e0a6c08184b1105a0174455831b1ba646648368421116222cc45a92c710624ddc073855900060024832856902a641f40bc93d520ed374e02e84b1013a00e4073913d106214bc4598420905b017489d943727ce1082074d1a100ba462c25892e71c46094403481030d16089c14d814f08d610ec98992e301d241ec8d6809d0cfe4faa074c05d096241e44169363036203a48398831007222cc9d1907e905b0174258882d20ee41940bf861b1ba520b602e84b1013a00e4073882d1062140c45993a321fd41e602e9079234e02749f493a2a343388c0a78469231144ee8d0852f2275518e14386cb28c520b604e84911059416e01c849120b521ee439887aa5ab223447f505b89aa233c46692c72662416a711d18b029e10ec71192d4a8ef1d248c95475859a0c3aa39c695044d4b560a792d508ce462296ac14f25aa11b2a38c2d526b150de89d907900b250da075c2710c9503a6075800501d151be298879ea8db0ce40b3546ba732108a9cbc6750ca64e5aa34c6370e094b56973806925a9519e3679463814609d2a21c8a125721a7a973d2e7217d4ace34692b2a5cf4b9c8bf53cb820641d2973d4632316053c21d92e72272519c235918d230e040c29794431162075402e84b107f64f2c83a809d0072200c0a18b6ca8cf053c21d94632316388e02e8e22a5cf510c45881d500ba12c41fd806702064f2c83a81b1013a4d8c0b290f9020e4b9aa31d17f2316053ca319188a8cb2dd42ba8e7ea8c710ec234810300d6463c8c390750cee463c4ad92c71226194c34f87492892464aa30c1b128bf18540e8545da5624cdaa2dc6850cc61d5435c54598cc61ae2a2bc48f2651374e01e85030b0e239c47292c72662374c20954558a06103aa29c66527c5182e3058622a8a31774311544f87d20ea2a26c5df0fa1512e327874f0d3d512634792d6a7bb017c9ee5319860e147a8d5c5db0a412d2e0d3813a922b1774250414fa17e053c034892d23162d2c8c589152632053c034892d2356094404d802b00821a2c113829b227a010ca24482d81ce20b4207544980b2461c83a90f9013a12449c180e7232a20bc283865d258e105289ed13d227641b4258805d013a1244860d0c101cd46ae8c589152632053c89c805900d224b48c48e238962388a8d1c12d0229388e8c786750206108c83a88b1258e256c8c34b4f8ca21a8a4adc0392345053e85f917f12b6462c25889152632510c45888b910da44e408193cb1c461a0c0ea805d07f6053c0a8944892b7256c8c0918892b742fc98c89152316460c0818b4b227246244ad917f00b24f2c0a5918f20ea4c448c3495ba2fe2d3c4ad83fb00b246aca2193cb116222e40a8814f10da512610780d520ea200c01c918699434634298919695df2bbc650814b1805511e1c583548017002c0735319a316460c98c51ab8cee1a0c8d554458d0a1af2a1ac6870d7950a62d88622a7431a1c9fa538d85a6045249ec93d23094e2e2838e1c801720c40055311807219d48d193a10849467e290919b8b72128a353c8d1114d1a9635386250d494666836852f20f5460e0358432a30301ac49550fb8c22) (q (ReplayFast.packedGroup 6 0x1e0c9c189d38c6e1c32474cf6100863c0476685af0b7a15b428185211ed24cbc2488451012a38720a9c1531eda3d8476688e91d5211647b4849113a63c040be94191c45274e22c802b032a012c79b90f7115a209c0458087030205dc02a8f5b1e3a54c479e48e99ec2054c7b680431e02140c2de85af0a423b347b4932f0922024c65441539ec23b341d1839902a61a1434586891ef23cf415c8f6511d23aa42358f69265e124421e8093193923a60318199032a110c9a389d282a73d8401580af1d9a0e8c1c881530086012c754828f1e6e23a47bc8f6908aa4fa487b8f65115a4dfc41394ad1e392c0621d84651eca4fa47b448e98cc617042d787550d8e128c38441539ec200ac05786631d9a064c78081530eaa1b1c474843b08ca11ac7b28f69265e3aa4026805709221c2404381f703de207c6428b99258e049420741539e023d8401580af0cc63b347bc8b01008a3aa47b4845527d23d9423286bd02a6092c79e4b01809a11ac057866301261af251acd8b0fe23632474c663094f1d5435b415380aa4dfc495930b1e3a14ac7c0816f0212020c193883702a5079e0cb819502c902be7b08ecd1eea129c1c883a3052a17042d785bd0cb2125425481e704f63cdc022804b1d523c040578f6d0a4205f42818b58815f012c78080451d5200ac0c985af0b7a02bc51a8411114622b439d8827160207fc3368f7d0a4e141c6b78bdb023e23a2580c04b1e0201147548197032a08b4045816f02f63c747ad937d02ca091c18d854f1e7a4ebc7b24a358876116c2218c0d1ee102be0228ea903e607ec057845b08863dc49f38f64815f07cc0258f01008a3aa41fc802b0326104445188ad104e23a45808a35193a2f4403e80af2b3d23a6042805700aa014c7b28f3d11d23c72580c04b1e0201147548197032606540b78f1d02ca16340e841e78b5e17042548ecd1eea1254253839107460a540f3804500963aa47808ba11eb605ec5804ba197423c04182959d199d2e8678085af0b7a3df42938cec83cf16bc2e084a91d9a3dd424a8659094e00ac1c883a3052a3cdc0f58ea9009a079c5d083070fb233cc7be41e79d523cdc24a86591eb608ec0f38c7310c2098c98084110876110c606d2fb1ec92e8624a8195181a19640c98b01027613dc20a88ad1022079c040823119d23cf4a988f1d029605dc677858b1ed907ae79b8193174200ac0218f012b36064c0f588612602564c20a408380a605bc0415593ab262e82ad2c09d0171568e21d86a4a833506445655a188761184a538fb0ab3f0464400559d83262e84acdc11f160112ae255841099db141c676559980f60412acbc1010579565619c937ca7a3014c0b793d0ab27048458055918d16089aac6c4611f2527560cc819501f5274e07d8ee8894f0e441d182950b8216bc7ba8ecd13aa129c79b827b13a6124c7b449d59d9a3dd41c883a3052a17040cb85af033207644ea802909523d841168401092a196401c8f652b2228dc2088099115a3aa4413958cab2311042218f7104ae3aa24eac197033208040ec86330051274e0cb819913a62754014558f8132097aac6c057010d562e0a581b891e717941e288f2ab130c140ff5587816a068aac2c6e70de6192aac1c4c30b9202d40d194cd2ae156063e3957f8d9a170aabec5cd29b555ee0ab815d0051559e37b85e909d2162cab3851f25123a32abcc4e90b161482abbc30d2aa955d613782bcaae7100c25055718b92547aab7c6f10dca192aab6c77b0f02192aab5c6390c5a1e32ab4c47708de1a2496b55678d5210a42365565a49e412c2219264aac710f422a9022aac3084415d555f8d92120aaaec3cb0fa9556e26f85730a19556698b85c2aa4317b4a905557875e5492a78c38f0716084ca7855558cda0812aa9c5a3090e142a15fc60d0fcd0aee15f83970575554637b84a0aa9f137c447554d84220d42aa5c72d2a855526a1f82b8aa8f199c10255458c12550e1f692eaaa83230442a553f8d2a0892a9ec4f1022954ee2d48564aa7301bc111553784ce038415255358cd60802a99c76b09e954c619c807325bd54b6a9682a4aa5f19ac0ff552d90ae21e2a95d523255e0692a94c2110571549e336866b0fb154961338280aa471b8c2ea87ccaa430f2c964551f88f6126a046c669011954760a0853aaa37081c3c88350aa3308749b355178f461ea4a8ac6f50dd2192aa7bc5df079218241f492c90fce4bac37694f6a9ff0f24a7f550f8186543aa89c1ed061d544634586b6aa1f02f4014550d83da096aa85c2cd062554262d984a6aa0f05041a855058bbe1f52a81c47b092d54064428852a9ff177ca7254fd8d220892a7dc72d07da0ae4a7cc06f057953de346813ea9eb08c48dc54f3843a53c607982b6a9df213446d54ed83da0c42a75c4e90ac553a63f78e2c897b11ec25e54e780de00a2a72c6f92591538e37d80cb0529538603a92de927f4bbc25e45338d2610c20dfc0e10c061efc39084bd118e232c40a888d10b224fc0df85330fbd537e992878ca9bb1e6473f54db823e0682a6cc317073a0a42a6bc4ff0f99535628a85c2a9a70ed42e780b5024a0692a68c0f50579533e3458224a99b230442454cb8cda07faa64c4830b85531e460849aa98b211441d54af809652baa61c04b03f9530610882b6a97f199c0ff54bd83fe07f4316800d044d) (ReplayFast.packedGroup 6 0x3ba47668f611eca12c470d48f7914a50520dac1b3036a23da093c65f05d6049a9dcc44308454ea60cb819903b601dc01453658482506a70dc491087a024470d5347a6261a2c2db85bd00ee4efc97a92d708ca1592434c29f0cfa12cc434533f81e602ba98cc60503794c0622495a0a1ef1a9c208464f8c9e08e43504bd180de03ea5cbc69f2572256a2acc55917a202bc036806f07320e7c87b843b172d43de5e88559015e01bc03890f6a5cb16dc95dc39925d543de2db83990e7e3de49758c9f1cd237bc3fb8f691eca4ea479e4c9f9ed212bc7b24c7b9ee2113c7b24c03993e31ec0708c029df33b4c779c4b309623ed2777c077267d3b4e2e085b70b5e16f47798ef9095e3bba5e8c0af17a201a40824bd1820a02bc033855907320e7c0488b978ebe198ca1a835506f1156639f8755015e15640828bd100d201ac30a8f711dd23da479e8f650962111c9d44559815e1d54038806f00ca3aa47648471032603cc0368ed30ab22e5a769c8af1ee13b2679e82391ee115663aa86c70e7e02bc00d801d07320e7c1bc83550d1a1cf43d1864b2b0a19ac37a855918f202d465545598ab23b72759c06f02093ab63318685094d388e245888e938f065c0c9802f138e51fc7624e1d888e114c7c74005892200126b5c6c7277133ce21e8f9c93ab0e8c1cc89d499df11ac35e4005887a00e426a905b119e001441480b899db1a2c35c483580a604240b78085103a20d4a3e4ce98b5e16dc3118bd1832606540e84b99851e1c2a4eac2b913a92d2601680331da52bc612786b894d7198c38486370d6d271e018802d1d91260602595769233092c35c48af915e3acc2298eac915f116cac645838c7e1c322accec91dae015c48c416d80ae10920a9c04b027103a6363934a815f02bc76681531ee205b40748f5b0ab23aa4016824108c60604045881f270e4b1c48b858308023d847b286752645160e7b086530ad252849918c851efa3cf433786711f0219a43b281db284e3de22acc1531ee205b40748f5b1d9a0e8c1c888af0b0607640ed828f1e6e3cf412e80370caa08f433b85590d46271c48980b5258e10447b0458382a63dc40b680e91eb622bc2c1856d032e0664014840108da3d840a98f7102da22bc76685c10b5e3da42518491146d160e02280431ec23cdc780823d20f515660c981d9130208361198f3681d305b40a98f71032e0654074816502c60c6c19c833d1e7a3e0453588af0b06333c1068c8500aa244c75492c70ab129ae2de856d0b6e15842008197033222bc01481d91e6e1954119820d00aa016c75481011dd103a60b68f1d01d225ae2b681970b5e16f40cc8f610f6e3c04290850302e625ac4b380288f6f065c0c985af0b7a04e498c813681d33c740b681531ee202bc0748f3d0f6e22be22b8f608f6f160c33b8ccf0d46244c48b92c7270e156475481770115160e11982391e6e011475440e99e3a3dc40748043285615647b08f011f0222a422b850302e614c42c140e981d23d9434b8f71199e00ac78e856d0b6e16f4754846302ee3d843db856525ad1ede9df822d048e022c79b881f258e4bfc2b4841303d23df427b82db0cd21eda074c02b1e3a3dc433a844b01d2018445888b9258e209c2ac8ea902ee02122acc0431ec22284780416d82a63dc476681950ab205b45358f650cea22bc75480451ec23cdc220823d04663d6c79e8f692856256caca8f8111463c7499880610a6a1092457c22d047e090422782391e6e3d6c79e804b277e3c047c0805700560654aca8f1d115e23e2535c16d0ab200ac0a98f711d9a2bc4754823f14d63cdc0258f0095e305b42ac8f6d02a63dc402284671e6e08cc9728f3c94d708b411f824104723cdc7ad8f3d290229547b08f1d08b605bc7b493c512b505b60a98f7102da3d842298f689023065c0ca854f02c905b60a98f710ab2333c0158ecd0b82064c2d7816d008a010c7b08f371e023da4251895b092222b440881e914d6047c5cc809717a129ae5788097169105b60a98f710ab200ac7b68ecd1d5205b45358086999f194c7b04c858ce61a8a606c1f7051d29ae40f92c71ec2256c7b4416d832e065402b805500a63d9479e8f1d0a9e05b41a48f611ed23e0424886732575295602b805500a63d9479e940f1e3927a61168241047e3d6ca1b8f368c8b065c0cc864526c915660a98f71015e0e8c0cb8391033227a401481d903b618d4321828f1e6e3cf433b82331ed23b342e085af1ec2128c22985590e7e1c224f4cf6902a63dc476685c10b5e10047b084a31eca114c2488a3708e21d4c4ad88a711a21244229810109aa12c477441538b82065c2d7819902a627a40148f6909463b347b0849114cd27a61c883a303b20a3c32181db015e198c76685c10b6e0e642d78f691ec2128c24887090eaa3de415c92eb13d229ac3908a5491d3065c0cc93cc83d70a7c79e41539ec2054c7668f69265e12447b48f6d0b6e16bc311861b1c91054e0f58ea902a608b47b08ecd015e3da422a88e908ca3d9402b8ba19742516c7bc4ba1895e1d2c82d48e983d602bc0a9822d0cc6041435e83a3073206640ca86850d160ae407d41eb815e054c11688e91eda11ac7b080451e6e19840218f0107220e8c14786631d9a064c7b4932f092207ac0f193e71eca10f45e88ba102422d225d0c6630b5e16f470e8d6b0a4e)))) (q (q (ReplayFast.packedGroup 6 0x3e0433f8057010e4cec40e84b126623ba403688f8890f027c2438f6100663da47ba81b51eca0ba402b86630cf217041d183910b5e02bc76684a3003a006c0438b010922207c40e8f79258e1cec363868527e210443258ba1051e197412a824b1efa3d6c79e876526aa3e02243c1b500f611ba174c4491ed106d617481b51ec10ba617480710802033c9d48f3d00aa027c33c8f75090e3db42328ead1ef2082c43589e91049121e17480751e3a05dc1cc8401019e4ea41d18071056e3cf402a809f0d123dd433c89e90112207439d820b278e3de2174c401019e4ea479e8055013e19e40cb8193033202bc01489e903b23d8479b8661036a121c7b682e909fa3c740bb8089103e4b1c97f9455265a121463d44fd9eda3d840ec8f370cc202bc27e8f5b20f641e478044fd9eda065c2d7819502ca1edcabc8f01283205f44b342e9813e100406793a90332065c01480af1ec206d42438f6d03b23cdc33089e900f619e42d785bd1392096c27e90791e02148417444fd9eda25ac78e44879e7a0e641cf930b26fe11947c083551e3a0c9c50540cf9ec2033c0dac4551ed1033e00680af008e3c040248f371ec200ac04f86791eea121c7b280cf09fa3d6c83d81b51eda014c9bf8f1c819f121c7b2800d015e00ac04f86791eea3cf40678f7927d603fc77440cf8d12003406780ae890f003405780471e02012479b8f6100563dd404f86630cf2015c0da8f5b09fa121c79e8f7913aa243477444fd849e4efc32f41b5836a05ec9c48860891b03fc05740cf8cc61b1c3aa80ce890f1b1c3aa8685019f033c3638013002a0e442d78af10e65033e38280cf0e0d0ba60be8b4c836b1984973409f80f6027c457809f1f3a11547df409f813e3dc20c6c1d9009200a208dc4b12675027e7b489c71692327c47a800d0092011c33c818d032606547508f371ec2333c78081d307f203fc7748051010e4e3c40f8f6d258e4bfc994841303d22044243848d09fa0ba409182e1024a046c78e8ac51006027c0da48f5938e327c47a8b4908024ea433c8ecb103e4b1c75948f5969210049d48c9f138e19e40c9819901a209dc76488f510c24e1c765c08700aa014407f8ee69d933dd40cc819301a20a3479b4c9f969210044e3807b1eea00ac0198031005e4ea479d8f070cd6242c1468205060609825a4c9c71eea2d2436386791eea3d9402b867513d2021c40f9387258e4bfc48b8c9f1d66333c350873f27cd3ace2428f6926523d8264fc6791eea09dc14688f51e6d31ee13b80d0969319e47b28f790cea3d9464f933b13d300cc7b049c78cf202bc4f4959900de271c63d8b491d963d147a993e91e912d26acc89c713d231ec7b88b490cee19e47598f651d8f327c99d4eb3815e013c33c8677010e207439d941f06364cc41cc806d0b6e3ed479988fb084a3f5c29592eb0f65271e4e38f750d8e02bcacc806d00de27a433c8ec7267e3acc7d88f4f1e5e23ec9e28fd09d6727a4acc8ec7015e013c33c8eb310d64e1c5a480869d6719e44f49599138e3b1c99f8f750d8e02bc036806f278a3acc7a28f2726f23ee2759c0af2b3201b4037804f0cf23acc0168087103a4cc447ccf1d11f23e02763d3011f7e113c7d34eb39dba3b1c7658ee3089e23ea4e3c73f015e5664036806f13d2013c00686791d663b240168edd1d8e3b2c22786752692271c7684ec98cf202bc02789e90e7e3acc7b8873f015e013c33c844f20f93ace7d88ed71f4e00b4230907c95e304fc2db83990fcd2a9e329841094ab04fc38249e9815e01ec4f4420b8cfa082c14f8ee893d301c408246799eea08b40f589e91d92295448580af00ee07ac4f48ec9045a295448580af00de01cc7b28ee90cf212c47b44a559ee208fc79b49e9841a3aa233cc1eb0ab208b463d8f1d1eca3dc452a823f0cea3cdc211866b121622e40578ecd104e0034016808513d205bc78045599ee209047ad41eb845a19e448580af041a3aa40f58eb315e107ae0f5822d0cc619e4485855927c507ae0f58aa71f0107ae106822d0cf2242c75480af00e601d4036945b1ef24d1c0408ee91eca02bc036839900e60e8c15b84b703d62c429a3cf79015e013c79e8ecd1dd20a7c04e93f31ec92a9e55386851ef21f743428689073216dc3f59480954f2a9c6744af19e7a08d47ad4aa7845a198c2db839928b61af49758f7908ca1f7464f8e6892170124a134679841a3aa4106947f1e6e08b411d8f5b28b6197c1d18399284253e49df465f873216dca2d92eb1ef24c4c78e81d30d16076c331839f0b7a3e049a38af10cf21f747b2856b1efa1dc41fd85350ec6197c4858aa70d86192a578cf8126263c7434586630b6e16f457893830eaa3de43ee948108ca3db42b2853128f952067bc8f811e3a16dc2de8f650ad6327c29a8e5ea8ff3cf479b82311d5151f63ee8e8699e733cc7df54278cd60a34100541b81224f32a0ccf010a063d82106c20d279a019c78e4cf399e63ec2106c20d282b003402080aea7cf0e442d7870b0e1219a43ea4e1b832e066432086430051083670d822d279a01a4106945b0cc601ac03480651de60244a1a53cd820602ba779c5b7028216f42b5839907460adc7b48ee91eca3cf47bc8f811de60a7c29a8d32841b3dc41068f3c9c3708b43358e1b04014f1634687369c370a342e085af094602bc032806b1ed2) (ReplayFast.packedGroup 6 0x54e637c890c86ff0dfc1fb552d8dce504aa91c7910e221f7aa8ec1ed052554063989314a6a71cc43979352a9f31bec14954ed8df25482192c3250b4206f2a73c7912a39536e950813ea78f07cc18753b9a78e4ee47c754c1a35e533c8ec54bb8dee1f5aa5ac1df26e952b624a9218a9431b5487f54958f8e09b41d4432583224a4c43a8325111503e60cb82cf253503de07c80f6a91f4324a9c91aea903555ca3ec8731091515665f835f1b91509e8ed87cb23bd50860398226a83f17bc2e1541b8ae639baa0cc78706254fce094812f00514fbe3c38314a7d7180c74a53e99b920d845b953e78bc612829afc3c326bd304e1e983d518254f96363829085ef0f041ce82f7051d4f360569556a78f08ac483806f10c14efe31693e4a773374c4838073038d4ece104835f235d03ae1ce838f074603aa9d4c39d071e0c4207bc0f700514e5e1688770a71f0c44189938980960802420c84111394de62ea85d917b94dd61678028a6a70f0494d92ad05a2192a9a4c5e31e66147a9a3ce8f07be54b2192c2a1064a06da99fc9330f994cb6396875e9ef31ea47bc532b8786064c166930aa62311f423f8274a6170fb43e187a90f4603ae95680eb07514c061ea83d118514b9e024907ea0f70f4c83d52c18d6a1d62945c06f11554986a80832ca1f70de483ec1ed04bd41ee1e88d16a0f30b441d4506d8c6218b43da505b87524ab4136864a9faf07e41494fd1a52a0fda7dfc01f02d13ef63b5864a9f7301944304fb588ee11b403592d69f6301a41114fad814e09d27d3c1f705253e7617983a89f2f1fec7454f8f8c220fbc3f54f81826606ba7bec7310c953de63d1864a9ee313ac28f4f6d8ee614927b2c3d503793d6e39794129ea722541fb4f4f87ce0ea27a2c26d0da53cf642c891e9e7705442ff81ba9e6716e42504f2f83ea098a793c26905213c76393872b0c953c0621e905a865f1104197486980b621a2327c6770c9d166e2cd95529de70eecac14ee980ba4fca773c447262133ce2209396990b194464242e985d233ca771c05727713b7626195709daf17fcac54083805e020a768c3b729b5246e1e094ec859701b448d41d783ae0b2a766c3bb169923e61df88f89d9700fca2a4ec980c652d2763c66d2b113ace33192609d5b11649d94ea18d1e523a70ec06726c538361de9522999f01248364c9f88024dd23dbc66b0f6d043617d810c98f717b4aae4c0384ae52ea496c07712592e861f68731042a4ad25a6c5d72b0d2d262eb92a52b0d04c609881ae9603174409083bf03412bc6108936695df128425285b9015a149c08b819c94ab18241f487e6941747ec0bb914893d3085439592b493ab052494549cb8e5a1fa24e4ce0d0375271e1cb838b052125ae2ff814b0375249e1f294c0923f11ec2e785a4921b0e741c681ed0521028615c82bd0142539a47cc5d9034523d638187d691d30fb439687e4915f180c3f387e3079e1c4449f81bc90c30fbc87d4811870e0f4440883f6904b0f4413383f70712204618e82a08f6f01241468204865f00cc329891f0cea194c9b78033122624449639331082615cc0b6432d865e0e0c196465f8c064bc40dc410d821a5252322c067260916f685f90c304623f6227ec14b029a30b20c6c19703320632253c6c70d1e1cca067c06d01f5027e04f8ea9094e4f3403580cf09fa3eb47d384511f1d13f627e8f97088a3e4a27ec43f087a3ef2253c0cf0cf24f342db85bd032a01ac0488067011e158c5778f1c819f129c067806b2799033e06784a7813e3aa2067c0cf27990ba670e8fa708823e4a067c67905d2033c1cc80690746019415b81951eca3da47748447011e300a067c0cf1ee10ba6a0d82e8890f018c48642e988e2033e04f80cf08d63aa2067cf750cc60ba4a8882e91eea198c99582e91eea198c04f8679019d082e12b828e819f0e8c1cc82b91d523d9479e80cf041602bc02088e90d6d082e7b280631ef2065403280671dd2082c78e84b7053e21ac60888b7084e052c58842e9813e3dd43aa82e90d161a1c24380af1d5201940338ef31e39121e04f848685d33dd43aa809f0cf20ba425389d51eca3da47bc8f3d1ec23ba4031843d1219129e75480af07460e6407e8251057a089a243c1031d510ba67ba8663013e3aa404786bc83cf12dc7d341b5803a4d4a067c67b0d063d4a04fcf75013e198c0da8f790d0a033c25341b593d206d47b282e90cf219ec76340cf9ed2033c0da8f6505d2027c33c8f610066079c34384fd11d1079e243809f1ec200cc0da8f6505d219e40f386450f6e3ba40378f3d0d06197c00d801d1eea198c33c83910b5e1b1c3aa864b027e1d9438287071efa121413b828d0cba3cdc20892c126591ede00d801d00663da47ba81b51eca0ba402b809f0cc619e41c885af0962021c99d881f0c4a19ec96384111ef21214363875514a9191604f81e7090e3d840198f691eea033c0da8f6505d2015c33c83a3032e0e640cc86451c36021c40e873b2662249c79e81db005203fc77493ef09623de44e584210eaa1cdc29594c10f69079e7b08033036a3d9417486791f0219fc0f3865f9d8e3de20f3c679036a3d9402b8f7505d23da404f8f61006613f40f38f810cfe1b1c3aa933b09621cdc1598ee883cf3e0433f8197032a3cf447d8f1d03ce14ac212816311720c6c43693ae89fb)) (q (ReplayFast.packedGroup 6 0x5ec886541986261d94b059418ad77452c80b816f22195ae62ba857b1cd5282e5059014ad6f475c807817d22095ad62f98536ad6715d47004fbf802e3efa14ec3df03220a7216ec3ef05b9546e3029293127621d40dd87df05460504a8d4c6587ae0f546324b4d816a1b745a64111832a04440e3408d98f60234a9056b1aa5e4dc425243298bca3a343ea429da526220444581b7053a0ca2198c3a906620adab56c1932d595abe10c8260ad5b17b4a6d569987b65a6295bc663256d5aae3368788ad5319ac102411182220ea2a59c01f05a652ca1adc35b191e32241ac8c96ac2f0fbc0c987c30796585ab53c33d06e904461a18110ad4b080c00c863105b13ef69508fbd0b85584ea65952f0fa10b760ca87c3255a584a088c1110eda0b6213ec1e3192d06960c782dd04fa0692098c5e7078e033409856a3835e2dc41474be7823e2f9ab50c60f27214af616292bca8fb51f46c2569f875a0bbab48c851022e5a42b4ec4ef0b85085610a8386a6731a4c99c569b8246556ab4cc853110a5652403c267076a201aacac2c506ba5652b4bc07b03115a56316866b25c1152e31c854aad27168474a569190fa0bbaafdc35d05dd0b8e007801f027909fe438880705c609fa150c85110aa201c43b82c32bf60a82b47c3591fa15a361e483a8ad1707c4149568988fa4f12adac6b12b695a1e14786c72d0b19ac38252bd876e4af4b2b56838152120aae9c3ef0f86065495695d325915a061ae832aaba71bb4ae9567f8bc6149a425ced107b20b144255655876e047cb2a8ed0acfb593c3e955879c12561c6e4567b85aa0d32b3cc21107ca4ad2b3bc4f30ee159d62798114ace71f1416b83a8ace317f43008e5897cf048c5f3566f879223d2b36c1d903b6097295ec125257957ae37b87d0ab0f0d646c255258d6a1d821c3c25d070e0982a3ece0906ce2dca43dc3e92b0d0b96344864a85bf0f9caf5427d85ca0b7c43d827c85bb0ed416e4b4daa4a51f45a642e185c209f2b07c927073a2bc2439d60f108d029e15680a685bb210c424888b10e60b721c3c0452aa90b761c382dd04f95536108943f2a9a0704493566b87aa0fdab34c28f2cc319acb305667843a0adab32c2d30751598e3338202acc30114101565fa76a4c62b2ec6d50ec1596e35c86650a4959663338292acaf0edc2e9812503413cee1ed8f3aacab211c43f82ecaca7006409b565190fe214a1adc35b1aae0d946cc435b86b60d7c6b052bda57a0bbaadfc5d9077e56fc47c564f852a0a4402491a0ac9b0124023830eac973a4c3cc8e7c9efb1cbc7be56498d6a098ab23c15b10c159163fa8e92ac8740543a99018ac83003409c563f8626012c188563d8e8a4772b1dc60507c606eab1cc3c50f0617943ec531987c64c62765c43b1d95564e5b995931c5921064208188a7d34fa470456378c721ae2b1ad4551b322cfc1b18c96ac670f441fb56318cce199418a562f8c7e18dc3da562d8b1613a496c41fb83f60c52b15c1dd03b60ae2a8cc21d2a3201b415d5629a3b6461413d9082ac4f0c3cb058200a5634ac410047078cd61c1ab12c21505754d063e39340ac47178c28f56218cc61ae4b0fc6370e0d58760ad8155005141e63e29078ac37011c0248314ac330af415b94878d2222aa7cbcf971c1124862f18920814f029ca435609ac123a42b0bd2ad2c2b17b40c995212ba61b1c3f456138bd21f5c37595d2ac13582474953c789e2170a097c3c3025e4f1a790cf21100d5846429960f907a061ab06c773022e556ab05c30f0cda0c4ab04c7f11c113d3e1668f4eac0f099caf449c98bfe15cc4e456058baa1b6c3e656038e221d7a4a0c9410fbd58062d18496a5c30974131806925c14c4698883a8abff010c09c55fd8bd21bdc3ec4281a8fa0a02afdc207069957e633592b6abef1ad413055f586c20fdaaf9c06d02c557c630781c6abdf577c704559b859a566aaf6c847107a061240dc843029a206aaf5c60f02be071aaf4c717268d579ea3e827cabcb08f48dc55bf909a56fa7eccfd9219208ec85f552d8e4a54b2af1c267109557862dd85ad0a41577eaa98e92abb3184495055b38d0a56caa62d4c50315573e2e995d8a9eb573c8c794f52031573eae78239047e45faaeec6a90eb5576e2e983b12bb304840d0406580ca01a415b55d7873a0be414855d5850a0c42ae9c7c129561fa4308868d29b5560eac18e08aba30f04186828d035d56f61e082f32b79573e802823320115736090955aab9718ec3208732ab530f040fb95a8ab9300540138138ab8f220419447358d221cd2ae2c3c10f021bfc3e9489f877e227a4e4c4df13913aa630695428ab31564754503d888240f2ae1c2cd06953ee60338fb8ab83101c92655bf92721f32adec285075156ee80f87cb203556e67558f5f04823dcaadbc06702c556d6355864aab671a1c3f555b1873a0a3aad7c4f50b8556b64408842ab57019c0b455a980820a3aad3c06928e5568603488aaab3f10ec35148b580d222d2acec117062d4d4e1f69352a53f15cc94f559b82be0d3aacac1490655564e2be8e6e9f03179c7c0558d8c0a3a52aaec1172ab9562e13682909f2f3e5c74853b98c220fbc9dc5589873a0c5aac3c7ab0fd5560e5b9836b197d55de5788141037555c61e294ba97470ec41d78ba2aabb02b40ce5557a54a0672aa9c7f51d15) (q (ReplayFast.packedGroup 6 0xadc39e4253800209847af800104a61aac34386ad06a621a247dcda706c2375a434c7c10f8638d471b87ed1c650d4e0ec866705ca0e841cd834d11f624bc506425383b2199c1728eb11ebe094c00087c70f8a0e6c1d0864b14263e447a3803314860d4c6e2834d10d23eea6e2c7c50f863712521c22d0f8a1f0c52187af0aa23b547d74a439e8e01547dd94a32781284e509844314861f0c55f87c115721fb45594ed5830225da509c22d0f8a1f0c7a1868314263e943d787b10a56154418d8353275e4e7c0b64a1394263d0a758c0011d5537162a887ae94270e6c1d0879106420d3450942e58f8e1f1420082e494a71a241304a438d6a2932243c45b2909094e1d0839b069600042da85bb04c2094c24386ab0d0a1a242b58f8307360e841a58f5f1ece0e941cd82b90f86290c78d8f55064614d468c8dc50e2a3702521cf1f064214d46e1492f86421f043e18d9d1b9e195e3f88dd0890f07641d0839b06960004130866704a61f1c3e2864b08020e841cd834b0cae121c47d892f141b3b047dd84431f4924be5098321064e3c8a47dcea71e8e110c7a1465788020e841cd834b045a10ec32b8f3f1f0621a61908a128caf3d047918f8711f63e32243c5b50b7610042b583a107360d2c3e18a0d1486294c3cc8f8d1eb20c7c79a435386a63adc7d784431f350d4e1a98eaf089a3e421a9c43f08b23ac2129c7c50f861a1c3d8400186a60004243865706a600041298249045a01ac20080450f8e0e942df839b0f8607640818101056e02ac0148107125e001c434492f87f2114c7948f4b1f123b6c77a805f27ba075401c809d125d21a67a18ed51f2a3bb47d1809d10d13c0e1b08e0e8caf000421d86571e0640362a7900c9e0700041a98f6f08ae11747ca465786a60004243c4871f22114c7d544878882111c7ca435384ae3dca000c2571ee65d441298249045a0002003c68f0e79000639d8f3f1ebe19dc9ee8f1f0cae244c96383531f060c849aa93af1ece000423391a680033dbc7b18001008a509400385691e0613dc7bf830d26c10d4e39d8f5f0cae244c96393dd1e3e4cc43e385bf074e16d42d681d906a63dbc2438f6708024ce4335866d1ec63dac7bb840d1efd121e3e18ec9275e4d3c14d831b0a564e6c7bd848702023baa1a9d3310e761f0c1a985511ece3b249d7935105360c6c9cd8f7b095e3daaba8c24904ae08b44888f731e7e195e33b86a30ca63d8a206c6570a02123c20650f7891e196487b84daae9f005c241536f8ca611049b7574d8d0a1a4412f574b8cee1a8aba4c0610a6a109a8cdc5e32336149a14ec3d5075a0b141fb829d11295d1e30283e11d1e1c8442b8940ae8b048443995ceac0f0384b0353538f864d4aba1c1491d2a0d74b0853358cc24cd2ba0c3c12536525439b54eb8a4a13a4ba0851f0b4e53aaba0c06727f15cfe06484a4a69f1a0c9a7573da02210fc809573b8bb650a428f573984764642b9bc10309494cd699a8414844f01a4113564180325902b9ac0cb0525415682a87cb20ad5cce0cf973191921872b97c5dd273a188a9d6c5c70be64eb4aad572d8bc206ba94bc5db0b124a5ab95c89f276a06eab94ced1276a25aab93c3ed0fc95c963448430a8271baca09572381c224faaf4c0e12bd15c861db81a0ac2b0f2cb0a55538fee554a672c3b119c959c62fb96709eb709c47ad53798b964de2abec3b72af959de16b96769d4301d4750562b8746027c36a8391052921e6018918a906b00bc41a482590f22092050d62b014106fe1f181be906301b44185673832e59cab88c54f2e214feeb9080d0a0a740cc2299052a41715fc9fd51b7a41646dab90c01f02715c7e1dd81a2ae3b0e2c1a74ce587763392b8dc017001a0342b8cd015046246d2b8bd011236208d48e85715a3ca405422191f0ae270f544b5571180ea10dab87c6970c955c365bd970b8afe38dab84d2e30ac109ce13986d2a39f090411a91ceadf35bdc81996f920a55c1e1e287d8ae0b0e541c58310821f043c09c56fb83b25bea672c3bf19c95c0e96982609f030f0c7c051a389da468ab70c2d12dc15c0622d924c9e9f06547a756ff8df258e2b7ec3b103455bdeb7b9259088649bab7dc1dd05215be6220903eadef113c22d9242adeb1b5404f56cdad9a47fab79d015046a46d29cac669272a1c32b78c6650cce0c426fcc5cb0b8e37e2b77c7991c01575e1e095d696930eec5a456ed9d0e15bc73d56eb878a55b43ec56e98272589aad7c2cf2b5d160e3188582ab5f0e8416895aeadb70764b6d56e7818a00a2b72c2cd07d20d2a8d1c2cf23455b8e33594b893a718b44e956e18efa4d62a6ac521061a147a28cc51929a95b7e18a83130782080282dc3c120b552b6a569232adbb37846718ecd17955b6e0ed825aadb30fa43f554d987825362b6bc39507160c5ab6ac3e90f4659ea5d3c3b1075e0ecc5d34f9d909e06ea17ec2fd1f39513e3e182cd289d5b4eb5c8b6d0ade2da280cc6710d4108de11b91af237209048044237ada6406411b900eada708e411a91d8ad7f5afc70056d18c7213d2b67c57b0afe38a2b66d089092a4792037c06d00de570a6f1c5cb0b92378ab65d2931d295b261e1819326eb4ab49ba83a8a4170a7c90556c78c7218b43c356c595ca15ec62d56c3a11609ec8c656c1968615ec6fb56bf8ade37dab5ed6b7202e) (ReplayFast.packedGroup 6 0xd4c125874f1ec6123c3dc92c712263dfc20695b906763e0c339869e881b32746428477141a3e0a197cf631ed608e412580050b7605b47b9874f0f724b1c489864f1e7d08e67bb82391ed6000448584d51ec508e67b185bb02da3dcc002803300f616ec0b68f6b065e11dc1a9824b0ca64ca49638913047210343ab8d1b0e7e4062206c6530472092c206974b1ea1103611c85bb04960764243866d1faa32145069214865f0d4c1258001193a08e62dd816d000a07647b98f77047219ac1974005800a10340b68f66881b10342dd491189663bc22ddc0051ecd10362068f731d562a9c68d8a43154e2e5c4888d1b1f9607643e287c708023f4c347864b0cda3f5428085bb1ed60d4c2488e449a3710043e387c503b219ac325868f1ef52e5e20087c70f8a07647d08fa30cd61a3c3254aa79ec6092c3388f6b0e92194c34f8913258e256c0008aa7148516ee00085ad0b7657845b8851e922301ac0228001172d10364888eab1ee63d8c0228001081a01ac5cb440d83b21034243866d1efe076420684870cda16ec2d6851f1ed6123c1a98e450a023dba206cf6b091e1d3c02286d508020d4c12580010f8e1f142d685bb03b23dec347864b0cda10347ab8d1b1e9a147c28087611c85346e7ab806b0b5a16ec23393f91dfe149c9c5440d80d619dc7bf840d1ede2e5e233809a881b10349638b9692233aac1258f6b06a6346c33687450e221b542d685bb1ec61d6c7bf848f1c3e119c4888f6e9a3701147b587450e221b541a9800107361f0c0ec848704023d8c3ad92b5091e393c69787211c752e5e489944a9223147c2808e428ad315a495c9322800b00147b547bb8f8e1a143e18732800b3d8c1a987c70f8a076400287bb0cce1a1432589111eee123c53349118f8e1f043aa87048f773d8c0008b97091e12443dd8fcf12163b7a3ddcf63172e12440008aa7000a3d8c5cb8491122219d42478d1b0e7e092c77584b10f75346e1a987571f9e244468a4b979ee60d4c5cb8757000a105c1258001074a0e4c3e18d15122202b414a8d1b008a4ac268dcf7708e21d3c70f4d158f8e0e941cd87c30e661ce434882b6972f00147b1824b00021cfc5cb876112163b7c68a8ec3122300044168ecf1e7e244411c80fd1d553456329867527322d3a5cbcf630e7e092c5cb8f7299e701742588f00972f19d43298b96800b3dec1a98f63095e001468d83531eee1d5e3e387c12d0900161a98f6319e61cfc3ab8f630002242c00284d589223b3a002cf63095e000448583530f8e1f04335870d04ee0014329824b1a2a104496384d4800b001476f4d158002242c01c8ece89ab12bc12588cf09a91d5e1a98f630eae33ce25787c70f8a07643338cf30cce12bc3e387c11a2a1c147bb8d1b891e1d1471d4d1584961aa47124cf394f6192a5a7c05d09624e9a488cf631ed60004488848f09223ddc553c90b1d9d290e0818ee09427137c477955a92230d4c0008caa90d34b0c30e47bb9dee3e8402e865328d51a960259436874f11ec96a4353800216fc2d684a312161282125c24b1ece3dac21e8f6285cb00041d2839303fa080c3358294849710ec12582e50002091a125c24b02da3e7c12584611f290cbe2438f3e85cb3abc125c4010f8e0e942df87c5074e16d41cd85ad0f860e840ec83f90496194c22d82e5090e4ce4325866f0d1e0cbc027807500e201ac2178ea506aa0b047518ea71d823af4193829f03aa34546898d1b041e1c643c993fe865f092c22d843b08a63ad4000913a85cb092c22b845b087619b4335862d0ca60fe418c913d009e01d403b806b1d4a3a9c75b8ebb1d7e3a8c33b83531d7a1b1414f8253141a3b02129c1d50ec60c9c315886d041d092e000816d10d23ae421d824780d644ea0b6c1d90cce0b92000c253000210ec9c9816c80033dac7588253048e092c000822d03b20cbc352816d090e19343dd89110e9e1a844898917258e4e1c3dc8f8526ca3c92488cf9f1e6200cc247805309551eee03b8697293a1a5c03b942282db05b47b347b98066515a352c6a50cd63dda352c16d04a607647b384878f8e1f14200970e865f3ac40b68253048e092c3e387c503b219bc19784871f663f3c200866b0c95121e129824b048e05b4758832f0ce605b43e385bf074e16d42d681d91ece3e0c7bb84010cd64ce2197c32f0e9e3dca197c22d065e3e147cf8f910ce63e943528917270e4d94792855f0f710cbe33786250066123c20888ad258e209c48986a51f163ecc03b808b030205d47e4949d1e6105b60008eab04a6092c7b98253048e3d7c5098f631efe015c11687c50f8219b4521830d02da121c40f92c70f0e13dc351416d865e00cc227867500ae1eec0bd8e9f26de33cc4898911258e4cc43518aa702da173c26f850d08f617ec4774a438f8a1f04b5547b98f8a1f0c34a83490f71284e227867500ae094c123822d14262d3c488891726624e1c0b684230a56022c7c287c70f8605ec0ba8f091e4a2414039810b26c605a4165954d04323bb439e84b71f45284e116844f00ae00cca03940a84a7094c79f4a0d8f8a1f0c50642538002094c7554a0d8d2615343d746a38ca6116c9de425384a61a8c2308f6a8d4708b43518252925f21340cf46a38cee01547b186530d4600cca03425384a609547b9486988aa3f021a9c7c7074a0e6c3e1868f294e))))) (q (q (q (ReplayFast.packedGroup 6 0x19043198403080a188430f801525421f0453d800501fe1d7452b84a30e1900161748004802b1014310861f0f72009c00a81cf027225c439f8401003a008c4ac848d03ce2a0c4c7898912ca29c40908ec129fe3b947858f071e1e03446798ec493131fc453f4959804e005409c840112b2286c4c48a1702423a9c78584af1e1d1ee617487b892e30ba44b8897d080a188430f87b9a5761ee24becac3155925c6013801514ce10140e786210c3e04e45108a75134a25f44b881210fea2a2a4b8c7f512e129d62008ea71d864a847858a751e1d3b0e2008f111e1a29d62578a749d4f0ba47534a21804e005409c82e912b2286c4c48a2102423a9e78b8f1925412a5e1f594d092fb25f40908a96972718243f14a3391e61642510ca2114661c4c50b4ac38c923cf255fc3e925d52ace063828e95370eecae74a6794ce2ab2548d1db2e72406a523c3e312d524f649e8a47045e5792533cab30fe62afa530c27b23fd297e1d28f66949b29343a987472501293693f874b250924462238461205d001648880051f8e12dc77a491185d210047db89111f55079e17484011df23b4c0f38fc4947b1c343ae4a2dae32462a174ca2d155a073c1748a3d145a2ab45c98ec10bba1b5404f87b914533b0c5144a3d945228f45268ec294b71ef47764a57880a188407f801d015e4a841c983a500020a3a526ca2d155a101430f862105d2007400a80230f8253fc95080d1015d28f65168aad147a101431087b9013e299c2478f60948f46bc11991d8947b28b45568f77080928de26f81210b36223a516c2e90c9319244b049df827a06ba4dccfd12e2526c69189219088248924ccd1fd23ca11048f8498d8af6277a4b0ca290fee2afa31dc63b15861ff4519463b8fee28b2174cf6f1ef6572c753863b05d226644c684c5131d18ee2ee8b932dea1ee2174ca912b963a9c7bd8a4d004e0074174863b0b1e1634ae481650c421ee453d84c51362296c4b08a5f02963bf241ac14b13e118ee52695cb1ef62a44174863b0992133c52b463b949a572c7bd8a9105d228dc2628a3c85d329844dc8a47106a18ec31984010bb61adc17487b8906b25c47538a8b2b9204842038f07106926e64dc8ea7004e00742c7858d2b9225c45458165153604840a58efd10692a46ae58a9114993dee7bd8f6e9eff034c05681049ef7572c5268f778c423da43dc4f6f9e7a2ab2548c62115213d9e0008290969b0eec5a64f638dba3bca79eca290ffe2aca79ac17b21e52a862e68f5093e30ec4ba249bfae62595a4cfc2cd2c4d25de2279030874f137c1d348a5ab9e0484a62484f8aea213cb894649945219244cf89f12c2a3b7c30689bf079631ec2f695210daa52ec45281af015a299c53d8aa112ee3b74aa09712914b3cf430a930d114a47ea4f8c9f114513bde1f68ef69523065479a499f945227c4514861503a2065479a85c51d8217944528a7b12ee267c54885f5076215ec30e88c92b9d3d7e40a89030c393d664278e8e9eaf52ac9b588609eab048cba14f518c3a2324abe484f909e18727a6c3df2e513d2e37d90c09e8f0534ba24f43858a59527a0c11f030d3cf64bb857515413cd63e195d89e631bdca904f29826e149a792c3c90df21f4a791c3c929c93c7e1e983f69e37078c8c24ec18bd23b02286d65729de143278ad71302965842784c26701c24d1a780c0c909453bfe262951e9df703247c04ef78e5a0af2778c6f91e4d3bb6301819109be3cf4b894eeb8bd603240d74ee1879606ba76fc7c1032617b4950490d921a246a52dca5b0242258276dc24d11552ae63718ef293e31ff455c49df82425cca202c1cf1452293420286091d4a188c2ed954b13e22ae453d899f15220ecc4ef95cf12ed277e42192931d1e07344df4405949a3b0c2ef94ff1d82101431185f10c0e267c0c78abf0f7e29ec55089df14ce2a4426f8ecd1dab213448f4ecf87aa2d22761cabf0fe22ae2202c027002a1012760c4032aa13afe12b82029d7b0f54b944eb18bae5ca2526ca4d0c7618cc2008eb10d6d101620288f3026d3ade75b84b7095e431275bd1cb0962431a758c46f01321ae2753c1930bc21ee2526c40108da29324d2c9990fea269270fc6070ac1293670f8a4c9d4b177c5e94ea38c0e158a721d1f7231209ec8434a2d8fde28b2202c4052355387e70f84011c8610fc22891f09c87387c20091e3088a479270fce1f1c853a7e2ef8e4f8c0e188a721c40123e5387e8fd843d23cd37168f3844323e534be33f97489a375bdc226846308b2491264ec60d0b85321e21f844b2069321601f9334973717a43ea4b9788ae410253aca7515061fd450b4b938bba55ca575c45b20792a9e1e081ed2b124a8a521c2cd0782544a506c84711b2142a452ca67098629ea41ac6210f731f0c30492a08eaf4abc44f469f88be1134920464f8c1251422ddc4610ca600cc20888a506a5135633984570ca6510a243c62d0c6e1c22206c123023e2e6a1d0cc8717260484575435380a21184043432f88de1af2172d2dd07ca5642125d1fd047a475211cd2c92a42177c0e8416d83360742002c4b1095e3bea000c5bb065e0004294831b00ee1a5c0b6800500f6092c1cd83a104724e4c96b84770a9e15342c58f31069e20d478a804b06062d2c172423983b216ec19784870cda19340008529047205b4002807b1ed6) (ReplayFast.packedGroup 6 0xdbc77581cf0c8618d4a9087090d6a009400d816313762aa44b98a0f14c629240a484cd229127b650481c306ae29dc51289db13360ebc4f6836f0f06283c4b98a8d07a22a1e95295da93db28944cd8357140225cc54383af039a27ec55489ed2afa0f4c9524a87933625cc51283af137607441ea8fc094ef25cc0e18a2513b6266c55a87fd1552073453b89ba928706544a14a5987622d241fb8897108a576c54394bb14b1407e4218ecc9f3b0524ba24a09941228940e1835703be07644ed83af039a07244fd8aa912e6266c4f683d307ee225c422928d2afa045c5008317078a3e7280cc5e92bd528264b98a0913753f561e98b489f971cb415c4a09944a070c4ed8a09039e266c1d783d506ae3f061fb8895112e4a4c42297132bb62a745468ee18b123f0253bc3af07aa0d5c3f88abb0c122d241fb8a63112a225ca289293108a5c4caed8a9d0b122a32504caa903a231ec7ce49ff853e46d24fdc1db03ba0fac7e549918202097a4c1c7f71575259e237825908d9253e1e1972c92871f0c1f792ac90833e7455447b18ffe2aba18fc31f1286259a18fc983132227fa0e1c1c32db6026452441c392e6276cb6d8101020601ecb3681db03ba077c18f8141144a1ec40e681c3056e253c1a683af13da2aa450783d30afe0d84420494f8c7a18d421d86b703b607644f6894f155215fc8c6908b21a209ec8db87552411253e2a885948f630504b6d801b0202076c0ee802503be05940b189270f620d343c887ab129d1ec61f489bb0f622aea420c84107ed1ec61e7838b075e004c01281df03b258ec949889507ee1fc43fb8367156a2aa450085df0faa073c187878302710c7e3d8831e93f317b4770431f83b60d4418f8a0e8f635b6c08081db03ba077c3c887b1124e0d2c3d787ab07ce253e55d89bb13da5d1c53b47b18c7a191c3d88861144a26ec50783610292450a190c9fb13f228241b3894e863f3f5418f832122850c7e193831f235d3f568f0831f22a53f4e3aa9192929b2ad44a68a009f9f46548df8231203d3f2e07a82b69f9346148078231235d25363ba8a8c9287253409289429323047c4c84fc58c8618f43f38fc50fc53f1e96c81a72639270e1ea83d713853d1e2b98f469f8b0fb439b4fc18bb6393a4c1c1210246260a7ddc3671e293ede7db8fbb225a11548924fbb888611248934fb79fd23f9c21e8fea9f67177ca2886f72a1127ee4fd835d06b225524fdc94d06c227ea7d7c1930f820f2c95647af8c7a076c32381df06960d441f487ae9f571824aa54fa587160d2a7d1ca251f3b1ff455a4f9b858a5a02369c6e51f364bac2d385b325920e3c3694f9b87160e5c96485ab0da53e56561930e9f231e9c79e4f8d86b24af27c5c4c509792d8639687ea96bb08449834b578c2a2d5c5b08b5c96af132c2688b569f133e247fe915902f643c27c4cf891fd605d488d4f8982e205bc8124f87857a03a415b4f85990e40ba7c1c64b1da61a142364f8190e6227a7bec7bd0ba222327bdc851108a576a7bccf1110853dde13894129edf19949684f6789e2055c2b24f618f4e1e843254f0baab63c2c4b5440384d2100a79fc26925b6100e15b92ab08060a3a79ec60d0fc53c761ea8f19ac2206ea78bc3c50fa93c469498e8e9e1f18242ef87e71dca4baa786d7231d1d14362e981250a1927260a589c89e1723644294f07a62650ec2364efd86723ec277cc28505160ea277ac6870eda192a191c6090e710c7e191831f23810c868a98321227d12ae019845500aa12aa774d6e309493b9634692c90d8e04fa35dc6850d753b7e03884329da71b1c347864a9d8b137c2f985389d8717e47ce861c9d831ed4a2787ae9d7f1b240528482800b001494c4ea7800a416a746c0052dd5397e00294b49b4300149ba4d45800a5b22194c0050651350600293f29a670014b0e4b99800a3df207bc00501ed2d3e002935281d700140754ac3800a3de2556c0052a2d2a2e002930a9507001499540a1800a02820c6c005031903a600280e894ff0014a8a4a7b800a3c7253ac0052af529c6002956e94cf0014ab34a57800a5612514c0052ad904ae002812a94430014a874a1b800a53da418c0051061285e0029356934b00149a5498f800a3a3209fc005027d192e002864a805300140144989a5ea18dc241497d888e36845a74971808a3afa47bc8f720e52596085941692c30014b6d95b492b31a2c12895a0917f201c44b47b980020e942df83930b5a1f042518b988c93000479f8f3904623aaa320c6410c9235043898d448c931c8438b8e828c83397c69987151cb518ee27485890a3d18ce090819e80df00141f28269059a4a7407c81992c565934014806f2ccd184e1df80b52a5512361ce838f061d103604e8ee88183001405f96e68177001406080ba880b2bdc645836719350e8620683a0803b5afc00e4403800a19ac0744401800a063405742e980224dea0f3ce530fee3782013c0052daa3df2011c023004e42bc24790a4804f124c24a924c804749cc85a849124b500766f98dfd0ae62cfa00ac8d9117d001600281cd12f900160028ac3155a1014310861f0f7100160028015003a16244b08aac803b10144be40158046005400e86210c3e28a43e092a1091a079c53d4023880a005655681d10c260052002c971000a192455640159dbe18ea002c97105d2)) (q (ReplayFast.packedGroup 6 0x3c3eb048f0f1f071ff43fb8e9c9e1f58247878e149ec30a0c17e4f3f8efa0c0207bc0f7038d3c3e3f78e169dcb0b34a85831706de527a769d37308093a3623d81be9a833b44ad68f9a9a670ff41ff888c99df1bac1804b9997320d741b08d6497332c9c1ac8b42958701c44954abb8bbe1f62556d7052b852aa633186bc953b05a49c24a8d8a6214b48ab4a7f84de02aa53dc04b2cc529d607a82ba94e3455c8b1852d22b5299e3b1946e8493092485e4a638cd21b24180401380263cfa52bc01322a528be009903c9453004c82d4a2580263e52510c0131da5286e0098f609403004c7c149fb80263b924edc0131e1d01be009806e8177004c05d40c180260302013c013004d00160098004939f004c74649bb80263ef2194c013065126a60098d409023004c408499b802634ca4c7c013173103de00980f6930b004c561498380262ab24b9c013218d25560098a7e929b004c53d4943802629d2418c01314e11ec60098a668f5f004c52b4789802628a2095c0130255192e0098a208c7b004c50d4635802620c218fc013131d04fe009813e8603004c3254029802600a2106cc870401077602f93b083b74f243ea41d9871a1f3c3b841af82060a3a012d3e70b724b62009ca25002600940d7822d0c7a18d40ed81dd03b21ae449e837b06f21e243d883c5289e177c964820d28fd006e3908f088027289400989fb004a2a740d7801b0fb60f5c4c189db039e040c4cd89731f66298c1b58b488037009400d83c5153a06bc11681d913b62804010c36503c60dec8c2401b8026009454e81af2976006c4ed8a6315760ebc4a18ea513762aa44b9836b16920fdc4cd889503264a4c9568300803725341e983d5063e250c4d44013804a2a740d789fb145e08b40ed81d9127a0de40ee837b078a1d84106944f1306004c3e0801b004236840e7895511e60f3c1ab873f0f5d25560128a9d13f6076c0d781d9145e24f4116837b11e60de40ee83c50ec20834a27898306ae15b403d89cf12aa073c4c283bb114a2a32517c1af045a18f431a8cee93f706bc51289fb256a0dac4b949fb802600943e08a9d035e08b41bd83c503ba006c0ed81d928fe00846d083cf06f2513c4798357144a1cfc4c181cf0f5d27961fb92951d2927362f08622938705cc0be8ff4908300ec8f046478c0e4b5a0d7c9cd035e00941e48a9d108207640ee828f2df61b540ed81030c8e097a420c7891449191e04f92c30c124ab43238fc4804b21040128a24935b1ad4ac7494d935a270c4fd894c935b28bc1f183e1135a27ec4f2530b823e441296ed31b06f14b561e2878c804b073c0124ab5875a2ad2323c63d0c6a191c75287b50b1a1ada961c7b11449260e512898315514af61b28b488f631ec455452bb816a520476652ad8f860fa495651a78bb6469a95bc3c1289d3e8e27485890ac9287e1f58ef090833e8c4208a1ea56b076c0ec8fc89e4f07c479352b180961492957c09f07514a862949708a53353f4a9f87e2a51b1d7c3638760a50b07dc72f434584c2011412e433f868a0cfc1d4527f82120164400400b80b20274005527385a654f208dc449023547860848126a39716cc2d8931d2aba4b628e0c5d508f616928dfc5e5236f199433187d0a34f163c31151a1860a46820b4c011001a05a285ec0452179454e0cb8a212c5544f66638cc50fe2326a89dccc519361fec660424b8496462a79fc3e504d20adc10e87c107923cfc51081972cc93cfe1e487c107ca09a4b1593091e7d3be688e816f204d3bd61f2839d05aa3e1a530ca6121113b162b78ec4990f000477c46338ba618ca309c5d70c2511362268c8695d7114c57541df83be3bd2879c755256d3d9e3078f6696c30fb45b0463b8bb618ea4b2c04712c94196332936881d70e5c0754ebf8002419252fc49f1d7d25c6333897087270e4c52f4f3980023ce2878c2ff035204ea868c3e12a3509fe1da827e834b0eec0d250c78f82536a412c89d10492bbe2f18aee90231f04b56433187ca0cc21bec37d102143160cb94b2a16b0f1cb5141bf832206fa1cfc39f2b5d42be3319694a14b0004ade42fd80020bf2839c3db2b290e961e495d281d70e94075505b8c1a4c547bb8f60a07b18347b087e69f970b543b84fc187863baa54ec3c915393ebe06594f89de31f04b464b5d87da0ea2559c3c715652ad61ea968f1e752abe1ac82c52d3d2a7637c96fa863f076c0ee831e94b30f247784a09a54a068a4fac30706e927b68448751211d25361eb83d313e91ebe4cd897314b2276a3c4cabb0fea2aba321c14922b10c861d885d703410c7e1f68fca804b1ebc4f6831f0c8618d400980250c8e076409c93ee863f27b43d7831f06424c6c504431f8c6a004c01286470f1204dc94b894d063d190e3218a08941f54ec31149ed8f5e282498d83750f5e282498d8013004a283c7708139156a27b41bc4a0f8c6a191c770878692fb12c44be47af9336073400d802502ca25cc54e835706c21ebc5074a9d92e60ec454e89bb13730f544dc431f863e448a55ac1df03b24fda53bc4df0a1929261b78b5c94132aec3f88ab48c87176c2c48bd283871e444e441af93da073c55489ed035e282431a86470f12070c1ba8faf07d2260c51241af944a27b40e781af10810c064ea8a0e835f076c0ec81c314120c044f683070bda06bc081825f0392) (q (ReplayFast.packedGroup 6 0xffc1fe888d10a225243f889c092934c643f889a112f229f47668ed101c2278450290ff13e518063df894707fe0ff48f08600928f175c2ea81cf134118063df83ff07fa27044d985d50c02073c447818f12fd237e54f857712e923563f88a4e8a13073428487bf07ae235446f89b50c0a06441ff83fd039e264c4b485d7111e29a442181730641237e0e781a3128a181446f898b0afa3ef24a2c9af0afa251a46fc3b1031e173c3df8a6d03460ffc1fe888f1086573c4ae8fc70fe228c246aca6d11aa073c4cb48d58a1223544da92ad0c0a06443df83ff07fa175c44788431d9a275ca7f87f1152523562e785090a6e26f48b189450fe22ada284ca95138a14244d188df034623545284509952a068c528850911ab15f44bd450983222a542e781a314a214dc1fc83ff07fa251456087bd15022864260888f1176235424c85090a1602b43ba8117129e281a4a2c19107f20ffc1fe8c7b0ee614247cc88d51432223a29bc98713ba14dc552856d12f6144c81e48df92be25ea29bc8df136e14dca7f86092a96261c2b681a30b2607344a48951128a25748a989ae92a30f4c1ea89aa929327644a48513134d251647985d707f20ff405a8ecd1092230424c84c114e627f44d9972912c5237e0e789870ada26544a28513039a25fa29bc1cf130e15b41ff83fb143a25b44bc89450f7a17540c781cd128e17fc4a88d3314aa237c3c88536943b261c2b68a9f0a26287250ac97f142a251a4a8c3d50bfe144c534815112a126de536856d130e2a640e6896f0a2626da95ac72917252a8e4bc8aa30a2627024c3c987039e26724c3c5890ada261a956c1cf1325458e4c3899c932f458c4cb51e18322181444748ef91de142a4eec9dd1439458e4b7895f151127763df856d0c0a1fc44ee8a8f0b1225d42898a9e93bb06442b68a6d07f20ffc1fe85cf111e210c46a85090ee62ac455b94ff18f62774766899c802b125c00a850894db073c53651538ada068c4af8513147e162452045138bfe144c705971294db28742428a6ca07b07344e24a6d8ff629943fa8abd133a2adc536903d22a6280c1e289db13dd454e1ea8975218f175c7e2503d87aa169453c4fc587620d9c9528ed08b4b03842d24a6d8346133c2628a3a94632a4c4bc857d1461297605694a1140d276e1f689da94632684549895f12f1068e0d18a1d839a26f250ac95f136928360af87ab2d4127462ef8622930f2a3c4ba895f87f20ffc2e98121141a576a4abc8c10939238ea7795ce8a2318044d941a38a22068c50a88e31d4a28c2288ca1511c63a9428845a587f60ff430192f1037914461ea81a3142a177c471897b0a2225ac7278aa48a23068c0e789a3076225ec50a85df11c6214442295db152a188c47991cb140e29b408f83208347238c50a85df0c46181c30283e3039e068c28885d31f7a26544b585731f8914464718a150bbe188c30385b3207a0f8c2d28843252614444ab896b151e28749f387f50dee2a624abc95712d21fd49f386f712dd169647181cf142a177c31185b3207a299454785a527ce261c37b87f5132d16964718a150bbe188cb378a8f23960ec41dd89d08347238c0e78a150bbe188c303903d0c0a0f8c3df819107fe0ff444785a510862164288966f0346257c4b58a1d132a276454283af2395257e7de894912d20eec8e541a38f7e06441ff83fd0c0a169442c888f11aa210c1f18a690bbe188c30381a312be25bc3fa895692bf25ac50e95db132914464af896b14b9068e2ef83f907fe52ec37b8fb307561f4405687730346144428481731f7940f650a85df11c6188c303903d0fea18141f187bf03220fec1fe8a790e26131425c88c7119634cc42c85d703763ef40a58a1ca07b238c50a901f8bbe188c303860507c61efc0c88fc7039e26742eb8a6902962a7a7e3c3ff07fa3ef44b785d729fe223c80f89489f7b073c4a24a15942a25d4471903d218e17442ed86230b6216cc3048fbd0bb217544d18fc714d93ef64ba903d218e238c50a85d10bb6188c3048aa5029617c43de8a6907aa28c22e8c7bd03220ffc1fe91531f7a2a144ca85d11602210c447860314e53ef654785ff03220ffc1fe85731efa3ef28a9c7bd0bc2188c2f88609152a2a9451885d102960f5453450c7942a1fc4513503d91c6181c31185e10b8a3b8450a8975207a180c53c503d83222a3c3de83ff07fa223c4218b01133929a60c883ff07fa1694515c859037528564ba88e303220ffc81e8aa30c0e188c77085dd0bc22a4c53489a1024228ac1908843109a4a4c53e8603123e3a543df8a1526362b0285ec6050fbd40f681e8ac10c1225d447186231456073c2ed971313423dec549503d92ea17fc47181910f7e0f8c4b5885110a6211469988130b8a144c2b98a931456188c0e789a10762175c8e58a689f8b214c40985129f7b237c2894a198c06181454048e392ea16342b683f907fe3ef446b8a9f0bfe144c47188592e263f1450c903d157a42f44c385d30242142a85ec5ff0a26238c42c83cb13b6416e1e7896aa07b17fc28988e310b2291a50cc58d0b1e2a7c2b685ff0a26238c42c971314313f162c6858f1f7a2a7c2b685ff0a26238c42c9713143206441ff83fd1efa28aa7dec58d1f7a180c2ff8a729f7b237c2b68513153d3e561f489da8a270ffc1fd814b0a71143e28785990a25) (ReplayFast.packedGroup 6 0x141c8f34aa58cce1ada549c54d1525287e1348a1e95471ac43ad4a9f832e4f1a54cc26d05292a563e1826916b90b663d087c3152a0b64a4a8a1a952b18b4318862f05b24c9a549cf8f294e2182547c1491e392a265a780a095031b34b414a6f94de2a02542d49509052a065cc8d9c94fb4f149754a6f973229ba0b0c16102b200a253cc1ed252129ce61e8def1d1e3492537cb3506ce3562536cdcf06c22de2534c82d0e0129966b28e150eea37da52ec3ef0dd21bd45174a51878e064c1d4949504d21cf2527c5a92331292e35a907c8e030b341aa46ef8e021bbc18041b58f5a1e940da4977aaca2bac4bb924093bf16a427889de81ef0fac07b49899312170a3b8c4ef0ee1291600f84f1299104f6007813d13f1290637f878c947f1be49554a3b96f615ec73d4a319cae15ec5b14a2785a63bc250ec8b10849286624194de942b297c2e14a11930a23a2503c019001a04f2502d6d31cf9280e4a6875c93fb42c43ee90b293ef0d9c08f955693e7163c2374807a526190e1d683671ea50a961ba8642836f0f4c0a4832b036e2154949879110ee225415287e285c321c41d683d304ce0b8440349ef85a600a24f5c7f51d0d279e37f86ed0601278e1f2952893c31fc4743499d933a33d2478c80b11e10a9638882a486570f541b08149036e2154429929310ee221444a832a93bb163c9a449d986ce36024ebc7c5261127164c294aa8347068c93f400b8346002a129c1a304a5203e0d1880e9003068c40048f1834623c2315c1a30c55202e0d1880a9007068c40149c186c2370a4dec7fb0fe23a0a4dbc7fb1cfd26d630189aa9367350c7478e5c935f047c0908d7a93570f6c0a489a782425caa4d1c46d0d263ed21bfc5d91da10a961bf82a4934341e4760499d9962078c6bb4997a76a55f24cac1491b85264e343875e92bf180c4af498b8dc64aea4c3c57b1ea1257e38b80e11d1e4bbc7c5493f8bee130c23d8e8f01c21c8449f495dad323a52369c68d0f824f14ba082cd2c5d17460fe94cb256116962f180c1233d150634989868a27286c4a2450992f20c021ffc60d07160e449759581145d0ff630684e90bca1f043e892c90efe0e2c1c88a2f2afe4baa1fdc6650ec10df635787608347289c1be81a30ba2144c2e6818f07fe0fec1fe87fd0fee2adc55e8a790bea169430d85410e221ca43968725097227bc4638509111a26f43698a2f0de2257c434c5e5063e1f42369d4ab0e52068c30d83fb130e3ea22a0c1a30b4a0df42e887f7157a1ff455b92eb0fd21f94369860d137a1e4454f895d0a8228444c291bf0ebd16960d1837d0fee2af453c85f50a2617344c585a50e224bac3f2860d0f2221a454f498b83460df42e887f7157a29e43fe8ab70a260ffc2618a652976406437b838f078a1dcca968a030a1a2a3c9f3831f0b661ca4975437d8346174439f838b144e1ff43fb8ab7157a0df41f783ed14ca26f44f7898b098629e24c5c50914f121a628981a30b9a0ffc1fd88692d69261e96b843900e221822a0c1a30be60ffc1fd854092af255c424497f8bca1f543e8838d0dfa1bac4c28a2526b2263a4bdc3e90f461faa4bcc4ef272d25ce3e192eb25ca0e2c4b985c30d924b224bac7250da5237e7c784e90c22218446f856492df1eac5b0496d81ea21824b4c71707be54da289c5130345044608894aa92c7045c4fc494b8c1e250c0e348bb84da09aca6445138a2626722a0c1511e76382c2a045138a2622ec4af48d5943628bc79e83ed0d1e1cda45dc513117623544ba8575156e2af44a58a9e92bf25d42bd8a8e92bb2a7c2b78a8e92a3297c2a445138a26068c46ac7f7144d182e27485e70f0604cc29345138346267446a8513156e2af41e5860d144e254454785c72c2e26f42fc87ff15620df453295210dca1bc450d87e314f21c443054951933a252e2e88949aa4231ec372831f128f1ca47c849458c1a13a41f789431f1e071cb5088df8ad6162ca5345138a262a7a46ac1a311771ff4513489187de1eacacd41a383462aaa305c4c30b49180607880ed0051174651387ff1561144e28989748b4b0fec1fe8f5f09710df6a5d8ab086570df419545138a2626740e489bc8a27144c51345718e5a59e229bc209065914261ef85a48347068c5134499ab661ada1fcc6071f45068e1fc856d0346292c0e681cf137a1424770916287f30fe40d18a4b039a26f428486070931142654f897511be144a24cd45114c90fe60e7849914da0fe40d18a451512265c2be896e87f307340e783f90c12552c4a8853703463b842b885d122c625142be89630a12252a2e8c9eb14de14244da4571834628fc4d78a3b13ce262c4ae8f792bb514de1fc81a30932073428886010a6e15c451f8a410ae6257229bc53707f23a943ed81a307f628549318aa30ba2257426089628c030fe429b8609139915c62b8857d0aee2a122b8c9690ae225b2288c4310a664ad2284c4c10b4912661fc86090a6e176c31143f9957a12641fc853714da407c4de44998a12176c29b860a87f307340d183f907fe0ff44a3849914a22714560897b150206441ea8a19039e1ef426085a5238222444d189f7109a23047668ed111f2125c52e89e28933068c46a849909821fc453e44998a22180445d8843128e0fe41fe849709321b5405681cf1292063c0c8897e8a23181428849498f7e)))) (q (q (ReplayFast.packedGroup 6 0x102462d894911e62e347a88c1e88130f4c47f8909108a2064aed8b8d29da303c1d783f68267182c6f180b31686185461e8f0f1bc20f7c98d84091b3a0524761857f2d82375c6f785e70bf21854787931b1b3a3a5442988850c1a22bc3c890731aca04ccabc460b92c6182c70b81e7127e37ba305cde10c1a258c1ef87c101662d0c2e4894b032617b463d95210cd2182c4c68e0f12ea26fc4a48a45264a120c052813c931b257c6f7460ba636182cb608ec3029236724a5d31b0bf2252cb608d9d179623cc74a89971ac9252e2e4931b07be17e4761861d029223f4949894a92c702cc61e44098166517a0acc40b081223c205dc14102b2061c05d8962930f09ac1368482929730847478d92920717242e38b58918f1ffc6a640d98b92036215fcecd1da23332059c0b3057e1ff46a882bf0c2a3c3c05983d30ffe1ff415f931b29561fa45bc8a6d1b9e3a5c72887251436231c6848b49119307245fc48c79ca2172428981c914ba0a4c5fc81e103f23d0c6c542bf81660afc3fb8d53057e079c05982bf03921fdc36785c907a62dec5fd8d0b016a3f147c588f31b191b3e3ff87f70d9e1e5e2fa8e688d9f17245bd8bfb1d323c8c2f28a3b1cf6187446495da857f02ccb0b82bf0ffe4c6ca558b631a6e38f45f18db91cc61e9c3d085c9031e0ec41b089bf10620ff49ac813b1cae0dd4aed81210f2e0a5c40b8f05104a33da15fd617016617d415f87ff29562d7c5ef8e4d0f4e1e842e689bf10620ff49ac8e45130e35ca15fd61701661ffca5587a10f4e17242fa8297057e2c5c6a68bad199620c405a83fd131a34ea15fc7e90e2252ac3d087a7263617242fa83d3057e1b3c4df883126b20ff453783750f2e12f44638815108a240c30e857b1afa3b445f547978f22034c43081410aa24b0c2bd91d68d9f2fd46e58d0705b30d845a442bf87a64c6c56b8b0716ea26fc4188b4926b229ba14bd4ab0f421e9c3f483ef032a0f2428982d9074a279c3e982bf0bca1b3ca41949505f20a5a16cc51307de25d49aa8f250cda28ba059c1c91bde378405982d91796385455c8ce289c7187447f88452db90b6605986151e1e02cc6f18b431ebe144c9aa81e105b215b4b608a0d179636742718b991e86359216ccb430166378c7af85f50c3a23fc42282d91796378c7688d6485b3144c27182d88a270fbc06180bd01fe252a271c3c114ba4d5414a81f703f209ac136851285b302cc5a18df71bc62f2c1e08a5d07de26340569355052a07e406fc26d145d02ce0e480b31bc1036605a898c8167349416c85c91686183c6ac8bcb1bde385c2fa87210166367416f80d3097a231c40a884512065b74768861d0df23594b1c96c081670f843df8bcb031e02ccb6085e511e63c8c6b28ce32dba0edc16295e2816717241f087210f7e11ec2fa818f144614ac30a861d1ea223f447f8d6512762314447884511e61f7c25e84b909ba37dc3c8879701b2037c20b85610c66138c2cb80b3100610ec50e4d599b2a0b665a182d91ab237ba9acc3c50f021f4a6acc3ef12ea28bc37894ab0f4e21a4b6085c90bea187447f884517965b747688d591ac935760908d5c85b32d0c98d94ab0fd24ee43d393bb07fa37bcb6087e90e2217242fa861d11fa23fc48088c5108a20f425e80d310c205040ab931b07de183c0ca8bcb2dba36741e482d92d8237dc0908187030a0d5c1b1807b2a1a326a9abc3c50f121f4a9aaca5d052549f6b00850aa4d31c546f64273890209ca929d26924fa11049295353935227e29a8c205009601244fc534f9352582a9a5d6a52c314d2693f8760a5831cf49605347808a010c24695a8a6734bc48c54a998602279c54c53158f8254842f693148fe72dec3f98b74a66b2de43f78b7aa6571c941804225844a53f43458758a6531beca9242d98fce0b649754f8b9cd22fec7c58e7aa64f40548a4816f22154c560ed89e6897b17d425e53098d620c02213c683084d430e85f90d30466430a978d1b5046647f24efc26d27c90afe39c93c5057d1fe65ba87f916f1159e2b3856126fa13a44ef52efa5921f4c2f2956aa5872fac6de8d7d1a764ad61ec8d40993b1f0c64e52ad8b92171c722527f8cc65962939c5a7273948361ce8115142d458e9dd9162a3c32dc4149487b8c1a21ea8cfc26b015546660218520a2c72a6439b4fcb89de3f2a2b1c22b0ac5454e232915294a74e4c529515388ce5c0a859c42b00f142c614a8fa90e092a960ac927294a7294c5524fcb8f4a3f2a552c261154a096a81ed6f323a92aae555920ca0635af4b5b818102fe3f8a80fc62d28d13fd680b81791fe93f1e3af928d0e793ef62d48a4f29c215827d4c2950cd60a3a4dfc97514360c043948f3c87730ee41db8bcc8af317342bc89be9f470b1408f95fa9acf35a43f78d669f33118c22b9030915f11ec07088ae9ebf3d7c74dc7ff0ffa3a5a70cce190ffe1fdc3fe8e9a9f1717d44c64f5f9c1e1fe470a4e199c321fbc3f98e109c33384c3fc8e189b2b385c3f98e0e9b1f36546c884071b1d3cce306954a9af7183437686ff169e286c98a4d778b523cca6accf2512ea251c3c44d33a6fa4c7a689ca1b1e7933d63c29622996313a42b0807527212d861e883d31a252d762f489ce9583263c514496f8c1a25ba55ec5cb0b9a2f3255bc5cd0b8e2f12558cd8d1cf6595c5fd4aaba21a) (q (ReplayFast.packedGroup 6 0x72479983dd0fde3bd479986150d9e3c3a3f7cf330c2a339c4088f0e87bb0fac07a95f102ba055c0a081c905be3ccc76e87ef0fee09a432588112c320adc5e68d9f2546081c1ee8d672afa0d7416295c710854e462fa85f71be120463258a3e81774e64059939107da183405d8ea90fce1fe439787311512204487f8b74a73302cc799939181762dec3fb80bb16854e2e422937b960e3b3456b53758fee2d0a9a6c72b2c493bd66858edd8fee338a51dc211124e0aec138943f0f5a1cca3c7c3e5269902ee059861528be02ec30683ed1e663aa43f38b990e5e1cc440840bb9af602eca2f9369016617e476e87f70b92185478783cb2a421b943c78a3b0a8e5c2a76ec0b30bf2172430a8f0f079654843728edd0812187276ec57f2d82375c2a3c32902571cac77e40bb9af6517c9b488fd252602cc2fc8e950a8e0f540de80d30fee240441e88ff117a064c30a8f0f1ba21f041e5929118f654841f286d50de239a476e8ef5015a0ea44fc826f022e04ac51d80bb1b1a0d9cacc818a8a8f23f494985f91d2a36746f784c301660f9430a8f0f2a421b9437883cb0bda1f040c993750e5625344fd832905aa076cb60826f0556120c1aa854723f54dd647e92931c2e0f94a9086e50de24a441e585ed2c764c640a080d305763bd4ab0821f1dca0dec09f834e8e0b0f1c06392ab1c321c12110c221057538661e38269018e3ea2616c361185902ee1e585ed07ca064c1668ee5268202ec4e7883109de1e9470c40bb859a0f9439587ad05761c041a680f306ae02ea9b9c0ef01e600a251cc2111472249a9b7c5ed2a42121c49f413187ca064c13480131de204c44f7c0ef01e627ba772c7c103260f2c1f282cd075209bc9a085ed043e08744e7878926a626a43788ee4a523031c51f412b82561dfc3bc80f3043a253415d4bcd979a1fbc5e750ff8ffe37bc6718f63179536567668d0695130fb430695430e5e28bc3f387a10e621f0413483c91512279c793967c9af718546ca95530ffe3a62544c3c907da09a407c8a890b5e027cb1586d501864a443ec80a103f21dec4c74a8987da09a46bd90ff2522030c0fc8a88a6d331bc3fb8c3ca6cb37bc6718bcb1bae3bcc67ec6b52cb910162e4840511e64a3c5fd93691d9a339caed8cfca51f1fdc6718bcb1bde4d946fb44058b9210145fd928f26d3211447f878f9f2e1872202c7f7179635947d18dee86d310141b4878e8af717e42bd5365898603629b0c8fd25263a546e553559da23b3466852c3802603fc51f528f9da23b34669520b9d9a1334b9851c1901e22b2140cecd016a0a02839c4c32e613f5e049825e9f47130c5504f97898639a27aac3bb114915ee2bd8f548a6f0d8c29b4f51a63637327a1c6f51fad3c46358876093ff48044ff90ce8da31b442414a858d22508217bd62b05ee2a140a74f05820a01e432541fb8f0a04d40fd45638ac6158277ec6a90ebd38663c4939698335c6c08246d18da20ea2608cc110e263062703d6cf24162d4a289c51326a9378e50e8dee9bbf1ef48e0420d8cd60832129c05f04a512f626184bc95471bd45514a938a9e2a4a6acc3b71f452e667af8f9696c3386470343b9875a0ee251fc3c9147d2d6613489269573093477e4a4987ca2922197c685065d0a761ac829c904b0ebc4124a018d8e2802129c68104a5049e2ba93ac807700ec09348f788b223da037c3c100dd213e2ff884e8ad3115c2b44811879620424eac7ff1c99258e1e983d5182d22161e983d707aa3062438c3d307aa305216cc0ff26a506de1e88dca816702cc71e81b701660b640f38c511a622d7c306931b01c222146d9461992ea1862059c1b70166130c50e80b309860b640db86170c361fdc9438c5516c634dc734931b1b720d840a489d51e3a214408b884510e2258c5f194ed2a4227e467b86d52799258e1d89745023e3b344b18e568c330f1449f87890b521f4c378883114364e5a16cc61905b206dc518c7fd1ca118660e482d9036e02cc30c81e70fd252ac9438d3117be2d7c39287290f42286c1e9883126b23f146b942d985b202cc26181b7143b1ff473342d98166130c0db82d9141b1fdc734496399ee5bfc6bc42d98392258c05984c3036e0a5c98d8be31b7233dc5b082d892c702cc4a5c4c316c5252640788b8927f0f143c487d48813130c6f741b7816637bc2618de0826704cc6ef84c31bd904ce26584d11bb102ce09981b70ffa35440db87f70266354c98d81b70ffe04cc0598b17182e34c46a68d1907aa17240a48d371d8615ec69d85e507fa252479186d5175a3bcc66541b79a4a04ce0598133081206dc305c6151e1d06de20487fd16f231b498d860d0ffa373c5368e6701c206da204c7ff0fee102463783d30fee079c5bd893f11e636341b383ad07ee182c44a493f8b921fdc2fc8a3b0c3a23f4305d2931d1e39a22f3c367075a0fda204c4090bce182c27485e507fa23cc49f89750de20ffc4df8639065124fe2fc931b0c1a39346e58d8912ba1e444578e628c1710242f3931b0c1a0f4c956860b0af628c46de80e1110b0d840db460b8bf23b0c30e814911fa3c446dc45e78c1a2d7c5ba897516c63a3c45788510f4e1e8450d884510620ff4a90935916d22b5cb2b8b2688132b946338c510b924a3c20496c50bca25241fe8f23171a1b5495d8c0e88134c6c61683610c3a) (ReplayFast.packedGroup 6 0x2832244c36708110d06059815b0fee1724743884f18dd0cbe19781c90166056c3fe84890681122e94a84088913130c50e4409875e3c7a1a0c5c91d0a213c636432f82b61ff40598f8328be3a142ba85f30fd21c443fe85c917f2378c261861d154223f447f89011b162314422883d097a5bf4aed8ecd01a602b473c8d0910c2334c0a0810514da5a5a160d3b52e250afe1b38f4082b7056c0e4812682b702cc2f7832f02b62f2c26885c9081217cc2ba861d11fa23fc42288d7057e3b3424588f319b5056e197815b0b9202cc5e48dff19c217cc2ba82c0865f17bc093815b01660cbc2688bcb0b9235ec1d285e52d7e38042f9861d11fa23fc42288d7091637da197c15b1c1d04c609886330922122447742c19d9a211447f84e28267237494f41319086236c4234127987a056c197945f0bde548463d86690daa0f2c0c987c30b9202cc2fc81270e121b2c363813109a238042ba814b0c3a3b0c47e88ff079e0f7c94988dd117a1f941d48ed70f22034c29d85a3093602b44fc810d06820b0469241319bfe04cc0a585750bf21f0c2e4861d1d8623f49b083cf07be4a4c98783a91a463b5c1a092a8824f0cbca2f85ef0b9202cc09384d12a421bb463d86690796064cb598e0102963b0c1e783df07b634946ce8269144a1cc498a412782b6517c2f780b31bfe31ec3b985c90266031c4fc8117029615d4761812707be0f6c6fa8d230262366a2f7c15b1ebd138e099861c881333747b18de8880b23cc67c432f82b635ea17bc11f10e5056e0ad84050812061c059840508125acc0ad961729561e443f487290e4a272c2e4832f0f6a243c1e282f70be6138c261861d11fe211415f8a891761138e68e8bc31ab63e2c6c9432fad6617243d1898510624d6417b85f31bde130c27142f79bd217d451b41878fd21ca439294ab0df23c946b388690eca0fec3c6415b880a102405994ab0a821e443f487290e4a1c444e5861107de06543e185c90c2a5acc6f185f50986187447e88ff120223144408845107a12f40698861028208ac0e496dd02b63efc83687b51b3a120c3b2876d1a8226ec6b285ef07820ea454183110626246c14181170c8a0bdc0c28187065e473c64d4a83878205041ab93d3030e07b4ace415b8fd21c94a55898502b605543258f4315123592487c7e90e4a272ca5583ef032a1f0c3b2876d1e4a243c1d4414f829e04e2487c2751f5a2f92204c40501661854a2f8f9b1c0215d448789750bda54844798a33127e1bc43948a2502ce30848b48c3d08123b740958d8e881317241ed8408921f02cc202945f1f36380477b872d11d215d42f983c303261f0c2e48c3d1bc6052c261861d1d8623f41ed92931b3a3b5c3c782cd1506034c137890f2a324d3a77bc0b31ded3b762e48d111dba364a77bcef71c013e6e059840528be38047cd85f321fe3bdc47487911aca36744ae8c3ca1ff3084862c1670aea18547d1c3cb12ea29bc1ba915b0b22165419487291df93e6e70085750be617247cd872d11d228443c88de3187a130c0a5861d11fa4a4c46e8ed70a7e034c25b82bb069245ea7cdc3e903261f0c77b94ed12ea0f2ca9086f1027b289439490c5065220c44eb9467027a09d277bc5750b9234946f18ef7187930860a6814b18413e2e0a692b49eb3130c7ac4a1192ea1cb4aa58a110b4e1bc48db8758946f2f1c6af8fa31bd1284e0b583fb130924be6878ed11759236e46c818f146d101620281c91c2e02cc2e493692d6638040a583e30813102476144058166236c3058e010be615d420248db816638043058f230bca3c943b986f92a42236c5e78dfb0242102409348db8be617243df8bcb1bee063c0908a13024e556c244892f11b53bde0a58edd87be130c7614e2392ea284437892c89b3f58bcb9349a19342029c13a8be59f7e2182066c00f001a03349a94bb5a92a26124d7c9af176a048c5f24cd394d2334a6b3cf2512ea52ac3f4868d0f1135563e183ed01f209a41e08ef729f603bc52b864b181a36826a0d57d1f360f645d44a6983da29a2669c7c307823d3c13583e9059a0654a4a8bcd062e1df43c28ea7130a1ca47c74bcd826a04b44cd860110c129a63e183c11e9e09ac1f482cd032a52540fc81f7130a266c7c78a6910c1122e0c784df2b9e18cc090848a951355f45e549d58d1a26824d4c3af075a334a408c2cd06de07b4187960d12351fbe063836f03da4a8c246826b1352023c10b950c8c2f0e741c783128917142c1c08e2287bb122c28542d9adde36720dbc2bb01e60b6205dc36706c23552059c0bb0166079c306954b02af27546f040bb836e02ec26184d11cc502ee05981b70c36185c26180bb07d603d4af8815702ba0f7440881c91e6610145b143dd9e66182a0dbc3dd036e1e5e5a186cf8ffe2dd20dbc0bb01660f741f580f52be205040e482df0b9218546bd8b9929561fa454487a1131e43fc68381b726b21b547318ef317e906de6bd94ab0f22383c0db8dcb17ea35046c443dd817602cc79983dd16f602cc05d937507bb0fac07a95f102ba072416f8f3307ba1b3c30587971e662fec79985c91d9a211447f861d016a1724734970d1f163bcc36a875d02561c9c43446cf8fee2f2c799860b0bee1724766884511fe18742bf85f70fee09dc6f7928f26ca3bcc2f296190daa0e3c96443dd87d603d4af8815d02ae))) (q (ReplayFast.packedGroup 6 0x2de45bd88af015a2b7245ec35f07ed22be57b83b32c5622bc1e08f43117a0d7c59a8a5507d20b345da48bd962e0f541fb8acb112922be769837b121d1a0634094ff158d1a063408b44902b261452a468196f618240c88681076617543de81cf162e2b5c5b18e8f08f6180c070885110aa2114499888d102a0c8445e8b5309823c3445784bb0e221064551875d15be2db245ed525234e1b54a6b8b688d0353fc5be88bd29fe073c56c8b190d0206c430494ff16322d9423d8e8f0c0603844288855108a20545258b5509823c3445784bb0e221064551875d16de2b7e3748a1a949753fc0e78ad90132469c0828b6b2cae2ca49518a4b04d62f4256ecb1715ae2ddc4218acba5263a3c5b14681815a2b2c5bb41a596e623bc34081a4959b2b1c5bd4a338ef620c2340cb5f0d022d0a4a9ca3308611a0658389530d022b1e3f88b788db3501415d4681839e177c4a983d7039a2b9456b937b10864a4cb1d93190282034c36c8b4906ae1a047694ac5a69a0f941089561124e1c9c1ce838f027e0d524a9cfab16f51b661e287d525921e043bd894d10621d7c34582ba8d03583c53741a596e606940e68b5f039e2c5c36c8aff0d022b8236ccb070dc64aec56b41a596e607340d2462bacae0d9495241a596e623bc5af81a516f2177c0e78ae5164e2c5c36c83c525921b5456b92bb160d069656281cf15ca18ac58b83df12a62bfc5678b47016a099c2eb87bf0349254e5838b7b15ae099c3df8bb28db32bfc340cacf1d9a210c9498e8f167118ae563819107be2b344a98aff159e2d1c1da82671d9a0a045e187bf0c0a210c40b86d50dc21b640f28389252624ec43a875d05920b1c98c871101b6035415187df101e1a043154acd87be0eb41fb938b112d2b1e5868af91d9e2b22562c1cf158a2b1c5848b1915ce2b647668acb90864a4c7478b64958f2b945f289750bbe073c563893f0e52264c5c94ac7963a2bec5658a6f1d9d2b165bc82db039e2f945378ac505b60dd45378191158e2b341ed8b4316922c1a566cb2b07aa2cac5a48afc958f2b3c5638ac9159a3d7445f4ac595c22b745628fd515bd2f964ba85df14aa1e8c3d4898510622f6e8db8760978702d4af38ecc917f0f4c1ac82c5117e10225d9c5d7016a06945a44b4d9ef23b32480c5d70dba02d476694cd1dfd1b4e1f787e929560654ae28b4f052e1b4a477cb7311b624045ba8b5f160e2d345d988ef162d2ece5a6892f2c2e2c5c1338b632bd22b925a6cb4d125d2dde2eb96fc969b2d7c4ed83cb160e4dec56b8b630dba21242eb80b508f61314a634b45839a2b92480cb7512022d7a59dd5d72c9d0ac61348213056259cc3254a8f94be04123ecc3c90dfe19943ec4a8ba49e49c422c904a95130f2437f8f268f1f0dec3c78378944f09a41f28a2695075be468d8f84946f2b3c59d8125163928ce347892d057603cc2194901920224ba518c4770d1211ba506ced31685270600680fa925f2d0c3fa8b7a921f47448ea8491210524263888f909203236c2ef83a50792276c58b8ae512be2d8a477cb4d15ad236e5bc8b430ff62dd245ec1cd15cd21ce43987ed0fea2d12439cb410fe22dda1a1c3431515133620d815b01b202cc30a881912ea17b4b0b813d02ce391c2ba853b099a28cc49f8db30e5237841b0915b0ebe1aac1bc44cd81b2056c20d8819027a585c0598e470a76431209ed5210de253b42f689750796064c3e183e909c6388c09e441b81b2055c06c8bdf02b60364059945f0fd21ca440c841b099a0f142a344cd8b9a391c2ba8db3029a0d746b9441b903202cca2f815b29561fa4392872901b2185426687a31c8e20c42ba88690b2204ec20d910c903303642f7ca311bc1151ea55890f0f690d761ae82f785ee3b4229dc14d02963092271c975127e0e9e31683a6899b25d43f494ab0e5212f63d1898510624d6220ec41b1766048c5ed441b823e04846b743a78e5228921a0c41b083a23c2197d3b5153504ce099884282b7079c06cc32f039202cc0ad80d90ffe39fc3ff85c918ce4a1c427432f82b603643ff85c9065e0d042ba85f30ffe18545cc8bf511e639ccaed884511fe4a1c30e43418aea17cc5fa8d89250e2a82197c0b302b603643ff8e7e854b04841b08a8e81b302cc0ad832f0682036415285752a421bc463d961712ea185425e88f314661e243948a2502ce13f47968f2b074e13342618efd1c490e9e2ba85f30b92213c30e8c55074e316a25ec2a50aea17cc1e5961729da25d425e84cd0986389462a8d7919ee0f54b89814b06ce4a4c78c88950246102472b85471a6d12f615285750be6585ca7685c90c2a213c30e8c0f183e24241b388190812305c508816709fa3e8a152d5210de20f2cb0b89750b9231841ea8e5d098612f4b5c83290e5228940b38dc311e6270415244bd8bf23b0c30e814911fa12266e19293142226ca06cc341065e056c059897528be1fa4a5589cb0e5203642f98575030e12241e287890fa61bc44188985121d12262e484890c3a130c5f18cf71af234dc1b38fd4891323fc484884510324d544978ba509122eda06cc7e90e5225d45f88e5d030e17d42618cff1de6036436a88691cd50d0625e81c9068112f6197815b0fee17240598bfb1d0e17cc2ba8f970979134602393fa897b187455088ff1b1a211447995db1cf50d060ad83410986) (q (ReplayFast.packedGroup 6 0x1fa425e87290a8d08560ce80bb02d63a4a0f2c75d0ef625320dbce09033a02ec0d281b703ca0b846e488f304290b8698088f318c63a4c25e8bf309164ed417d41e5836e4fa40d281e505c2318c98083af1b923f44ac642e1833a02ec6a48c7b2a421e043bd8831129a0b8474941e593ca4fa40ce80bb18f61e043bd8e93137e4c0420488952526122c63141b783a207940ce80bb18f61e043bd8d4907ca3b944a68281036d079605d819d02d607923bfc3651e351d6637b8975297621a41c587290eb21f92370c5e50fa21d743bf877912990a06077957483cb318c4bf8e9281b70e347d240d584ce0ed41408bc326321b840f280db01aa23c253ac3bb0501284644b840893cb25fc63148b5a76a58ea10acbf305f6210c949958d18c506766818d851c1208540ce8b731b920d9c13c8bf2842b340c0ce8bb3042a36149f48375142118663968af905c3264c47442159b0a02ec0ce83cb06ea07241708619116a31eca90877f0ef21b9418086ab042922d65a28c7b0ee63a4c7048c631cde3724091958d2ca22aba30cd4bb03490b8605d819d06ea0b8463d95210efe1de437283010d5627941c388b50ebd0b8605d8bb3033a4fa41ba8c7b2ad64b8435a95930b2e475a0cece091a0636140ce837b2b0618641708cbf1e362fcca61930a85c30dec05d81a515ea1bdc17084a48c3306745d9958306f629d21d3c975074e186253acd8514233c6c65f419d833a38224e7c3e316a9067650880bb033a08444e787bf158a03d453a934d124e0b7c393838f2ce2340ca5d83291b0a2fcc7308e491cfa2aa47374b55a52624ec98c963b01a60504ab095231471273e4e7819c958b0744508c19d16e602ec50881c918ca273c6c285ed18c618144038ac4939f273c05d4ac5837a06ec0698141158928a606084a492f31b94194419da8fa28a44bc8e0901762e8c1eb8d491b0a340c5f98409031e2d2444b8e49033a1bdc560c0ad094928a60e48c6312f23524681897f803639824bcc0bb1d2625d409e83a703a252ac3d1898510623c42254c48728b10d268ec94bf23090bee54d8ecd1c810bbe00c800d2dd102ee05d8e0884f30f441d783f704f2225a0b6c2ef12fe1bac37e8779131e289205dce8b1a06577c4bc834916e60bec5d1816d017616745f984a907a23722254d3e9145109e60c7827881772e8c5ee8db1031e0f441b080bb09520fda514c3f7112e063c6e482791b0912a644b88452bb623cc720434992f205b472484a92c8a03d443083e705ba52ac1c78349056d21f62bb8e2c8953577c4bc816d05f62dcc7248ba3095216761e282dc89532fcc25483d31a9112a60c7859d0bd20fdc44b94ab0fd235246c28bb5278a067423e80ad095109e608f82c504f102ee5ee8d71017636c408f85e7058a21f24bcc2fb03a121f613c88968b3b0d9c6c240e9878a27ec96480e9260d0a8e1f4887511ba0a8c10396e529ce4c1a177cf5b12fe21a43bf873114490b861b280ad16a90676422971f033a1674170427f84fe1bac37e8ac114360bb63bd897884ff17a4b838f5b16ba1e043988a2884f321f442281a1033a0bb4177859d04f609e413f4085887602125dac6eb0dfa261217dcd032bbe34046268b73075e0bec6a0819b176a2f4460e8d8497a30fb43068bd117ca1faa6a0c1c926024fa41fb88952526122a626c1c905f64c041d78b7302da31346d8836107ee22549498e950c0638e217dc2fb1a03072463142fba6360bea612c3a905560d525dacd492c0e398217dc3cb184a3bac5b983e9176a548463d8d850dd61bf43bd82fb060e261451280e9069930960b68e4897cb1cc43978b5d0f121bf44bc8ac097a30f2c2f687a10f4e27ec5608f7716131bf45ae4afd8ae65d122d0c8950b425b2a245c96b17c905b6745816d091527961ba8bb304c5122e63181c915fa2fca0b6c485034a05b49f483d51a0639846e483af0363180c4f2416dabbe05b41f48e8b090a361457e8b09078a0b345f9819326824dba0b6d5df036205b45e88485034a122c60ec3ed176a2fcc3068ea90bda0f2c45fc9fb0fcd122e1b382db161234046a3848b117d2f966df93eb1cb122fe0c88dcb2d2622fa5e8d5df090a069498d8bb587aa39f4403896a94730f9451c4bb3879617b4a93935096fb2c247454b6f830e05ac60e4b6b9b923e34737462b997e18ac7374a139e46179416d8f2529061be45094b65872a0e761ce82d11f0d2d5616d8f1b26e2420a5a2c3cb18f655ac57cc97511d2552c2d3813e939f2844749494783c6323a30cc97510d20c7c3788af91061138e2458e8e897b251c30c416b92ea138c0b587a9097922fe6a38d011b0622fc6e3462b876218aa050c3c904d20a4495583ed0f8603e40fc80a10e621cbc5a785af139d2c762629502864b4a4c1924b099cc2257c6a44afd9a0624047304afb943625e257cc98528e11e663cc8b3495cf17ecaa74adf86de0c4256cd2eb0fce4fb434693c50f6a1514ac047598d0e1d62554c18f29a623be26f8ed48d03274c55441a596e623bc0d2868115b22d0a291c5db0a452b76325829295b33eaca7f8acc8d031a045af4acb8dea1d8245ec3d311791a063408b42958f18241f48a5525d6260c3d187a90e4a1d8493f830095470d7c59a48af8e222afa340cb7311de0694a7f8681158e22bc5a24a4b8e4a2612457c1cf29fe) (ReplayFast.packedGroup 6 0x16745cc412da772072420d86110f8606540db8de3179636743f494ab0b9a339439287290f22206c2f1858b12fe41b43da89bb0eca222c08b830905fe04b409a81a11342210c0a095ab110214dc12d8c9a903752ac3c887e90e4a17d40e4841b07de5b044a18a2f1bee251470084df1035250e0e48bcb0b9a1bcc2fa8945108a23fc30e84c706fa375a445c5b92cfd162e30883ef0f860654490888b08fe11f42c58a931286004400680c5026a28a48cd86f30efa298c50d95b30e521a624a1c943134104ce09995ce93432184300d1a30c0125fe34683ef032a26824a2cdf71c2a2c045e5491f8aea2d0a464c72124d122fe38b8df08c170a8c30583c505bb0b740ad8b428b7f16fc98842a3854622fc3fe88c910ba2c9a464cd7501b22ca245fc8bf054623243ff8d8911e352ac2f490190eb21bdc3b28bdb0f192326151887c917f0a8c3fb8d8c858f03c4b2342a385460b1c45f81c908362b2245fc19b08361fdc58d88bf0ffe2c5245fc1b70ffa2c62163c2a3117e23242ce87ff058d232645f81b7113922fe3fb8d52913b1ff46a848939d9a2c0a408c0cb078252ac3f4868d22c51b3e0f68fae8547204415181c9036e224c20d86ce91270a8c448c3c505b921d63fd8bf485473a6c15187fd16f23d2c40c42a38ffa0a8c3d4c81916f10a8e3fe8d0911921ff45bc88911d0a15d41338a1d0bea52ac3c887e90e220f4c30a85cd10ea1ea473c95db09be210c42282a3112e0d5c20447a9a9561fa439289850de61ea405f8785179a1d8429286af0b2921d65bc85750bea0f4c6e78a6d029a102444a889d10ea2374449936d0a7e12c430e48918fd21c941f781c902be28bc5fc8a6d0de617342048897108a2b04b7e42df8de61d820aac1552345057e1f782df10f622443d5815f0e020dbc416488b8c221f0c0ca892108fe11f42748cf5143625146588f67026a1692408cf830ffe1fdc6bd83c52976204243ec7fd1b152046408885d8836585c0ad481196ea06dc5bd42dd85ba52ec6bd471f8b9a171c5f5471b8ffa2fe2164d0731d990b1e3fe8d4e8587171c40840d58c0a1efc1ef8267076a3b3442192931276222cb1d82c305920b1c0a0834f0f221f7c38f871b01a91f964e58f0e8f533c3c37cc65b29551b4e2ec8fc48cb71ea43d185478f5e12921a4c349230a1a6c41994bd046d0b8620182e089170e34a23440388063e64545440388a2117422f9034869701b440480ce85c3414c82442b180ea0592112c00f1381031e04a80910051029e053966f018d044643e8e7c819b196c42e40c7814e0f243e08111018e06540668269152e03d41f58a1f20f2100c15b80f90186192c348821300e6279c07b8b3b0b4e5c1a0ced6bb138643b40bb8fe2819b0ac405380c7039204440ce83c90f82560cae288f305c21be40c38f251e46575c2d485a70c560d2c1bc8225019a122c2a38397052a02f44a181150c961804081875d0ec242cca224547832a3bc42a3826b1285122e2458dc88a8f045430081c6819b2dc498f829105260e5c066434b8c563d3c135834b0a8d18ae0618fa68a8f09ac1f385a70b52266c90680f1038d0d2e1f38b710526030c4cd834a89171eccb2585910c5648f21a5c2cd060e04e49fe854706950ac6053811103da031c0ca83c92b8a0b8437c8f252a7254744e3877b292a0ac418042e18222029c06386d32bdd0ac635581032e9a1d7a066c0ff038d031e0538111019a09a406381d083cb571437c81e51e49031e06385ed18f64a8c85a40cd819a074206fc39701bd033606682e106f258d405385ed1e46318caf780a705c231ec08895210bda574437695c505622acc8a18397145e059a10dc3b1114904a63468300819b029c08882e103a207b406389f9019a548463d812915661bb44fa8789142e023c10d950c8563029c37c82e1033a052415842e18222029c24582e08a8f0064a39448b8f82004c94e80f314ad0b8617081d10222029caf786f9018e27e43f791e118f50e962d785b7117e4b92170c11102d6122a158cd1705c230a214bc00d026d0446053829702224a440e88a3f14b2012496182690792065454b80f507d6287c39382b726960ac454489a4822357bc1d2829707da029c13483c90f82074407a861102210e9614b95ef014e031c4fc82691566012c70c820303260f245d083ed26290a5e70482971b090bee07f829485c3371c6d8895f1b6d0a5e17080a7052e53b47928f230ee617945b58bf2852f0b840ce837506ce029c2a382fb2bbe318c1d285e5033a029c09d8be703a20a5c2c8911d0c57506c5024597813209822a3c1c909170bec63142e19c120b8424585471b0a06741eb8d490fb6029c37c83c91e4a3c8c9778bf30bca047c315813b29064b04730873d0b2e564c39091368a8f151c17080a70fca2dbc6c347e585c23a4c50980a68a8f0b84004848ba9da029a170ce0905f60b840ce42fb96fa3922170ce491b0a352463183d30392431c5f9419d814e59bc0d240bb86022584b5740a7817606741e294bb014d085609085d31e15029e68180a71c1106de0b582e0814f06dc10a83d7014e4fa472481c916922fca053c215036e06741e280bb0f8207247a78e4917e63b3417d82df01ea3eb405386e50eb90bee426819d11e639bc0c787bf1cfa17f426f891f1cc108560ce81b70176085474982e1878a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28943c68a070fce1da40e28c249513059c537837522b5049e30c81c902ae049c3cb461987961862541cf5f14c2552c2d385b3064a3c042664a61950629844454a839686298630a8f0f02b618547988a1293872c3c2618b10863b0c744e18c14917f232445f45f79d521cbc51745f58bea17dc73440a18f860fb425680f901424dcc36a86ff16ca027c94d41b7845a06da52cc3e52a911f963f28b98948b0eec5e1471b8e362f2a16cc52b05b128fe3018f0c8b4b00342d245d1a9aa1742514c5d32b990df6379837c91e355c447844038ada100a513c63115f5049e2428126943f381cac94a139af657ba474c3d511d112b606184ac9207240c0d24a05832e289a501c2a31a1903a616d80e881bf0b6c06f40d9890a03624fcc5a71f7927d60cb8a448b4b00442d2497392e61f8a0edc7c503b52796530918a93870c7460849c1ad8648224dfd25b226a141c94149a19bee101c6eb49938be617e461b498d8a5253d2484c56f1ce523f63888f0891d30f8c1ef8d26913b35447478e6691270fa41aa46938d26503240cd17d24f214bc93647f9a81e4c4c23945eb8906507a161c2db058516fe2e085be896b0f4461741b3836612d429c430b860a4ac214cc30b0531172e67281a0873b172c2e68bf8858703a4161839d0f2e35540f29334873b0b0c1e082db01d209a430a839d2cde538c5cc439d899a227214ac7c307da03e41e080cb052a58ac54a4295878209a406580bf095a0a547d4839d00510b0e04682c3099a0c9416d80e9011a17ac474872d078a264c57c47f395d21fdc57045eb811a0b0c26683a591162d0a192cb430ffa2de2161c98d0bd60234ab882db01d21854787954b0b663c02110c21f0e010236110808d10321fe2046c22105b603a41e287f3011a0b341f683a526821e5c9b7841a811b08843f980b311e65b4c16182db01d20c949b7808d1b3d1fce0ad87f2864b106c4848ae50bf22d5c30e88fd11fe4a4c42283251e762cd23ebc3d507b62caa192c0b3064a224c56a42218c2a2e6416d80e9078a1f5c2f486eb127e02fc4c680c91af64d4c39880f304412636161945e84df02fc063810501e6013401440bf84de03bc23f80bf01550e76079839c92ff0eecba2494b8c5a18bc5844945a5121cca4a1c6db1dfd24262e685c915a51136b7c8a831a3611345cb48c7a5e65032448d405046d182e15d82b70d0a03aa16ece5502422f82161c2db01d20b0c4e5860b099a4cd41e282dd11171fdc5bd47998f322dea440c12b0f5e0df4501484f808a522a40dd37b16bd1e268ba853524c51c5e35686b30601158e05985628c170b6c07482c301ea18543f283c50dee57f43c0877b129a3ddc15d875b0d161e22161c61505862e622e3d381041d12b613483c118190b0e0e4889108361e5a0a8c15115d905ae79a8ffe81d3037c151812d01d20b0c25683d30ffa1fdc2958ae516f22dec1e294bb02d623cc5af92ad166a5b4c0a8894b1d8512b65a182c381d2037c151812d0c2a1334256860b0c2a07441e9871712d6214446b87fd099a55c42ba83c31f82045c78a836b14da39e466282c307a625ac429881302961ff46848e790b8e3b1450e884f095e3c22256c4ad10361332256c71707be1334ab888811bee15d40a58df91d8625ac429881310a206442f984df1d8a3df42568dee910355c470a471791021332074cf5f1af604b430a81d1078a037c09681930bda167463d95210f021dec38b83e9289e518c36589f9144a0c1c07447178a5623cc0b3852b0c2a1644b6987171115227606c81569117452c0a88dcb0ffe2caa38bc52b02961854b6985912295167663387ff1879158e2668b6c864b106c5ad431d863a1c8438b8c6a863b315c38a8c5281bf0c7406f832501b22db2192c31d01be391a18ec0df01650a9e969856281bf037c2ce82a70ffa55c474242a79c02037e445859d05460a9cab886151e1e037c18e87fd174e1c6c6848de304ce1734ab886151e1e4c6c3fe8dcf0c1a0f7c0708f09064a1c4442187e31f225bf43d087af15810c76ab88de30bf23a3c4289293108a23f418e40df8782538c0658f4301bd0c76ab88bcb157a33940d08117063a58b46eb84c70c3a15fc5a1431d928a2d0a153d5710c2a3c3c7a5931b1df6378c7479293112a0a9c3fe8d0914da1022153d5711b3a338c6fc96c11d1e4a4c47e885510ee215c0708267078655c41ef85f9032218742638eeb022e38543de83bd0712375c5a181491e320d8c18e8c9b054e1ad4b01488b8b3a04b4440d571106730f43fe8c6c9037185430548118e7a1a143b0460b9df607422cec2a3025a167473f85e38ffe38022cec59d18ce02cc30a8b99078a35ec2f4966f0fae1bac7318d07127e2424784459d8c2a2e643ff8c3d0b3a26340ab459dacde338cb038dee8b17032ca8e43458ade0d1229bc3db068b054476142a38546343a184c17f02f25caa151c2a3118e3492151c2a32ae20bfe44e8d248547133458b425d850a0a0c252412d825a0a8c692412d825a0a8c6b241b7927a20cc11b415f84ba0d14b54412d8c160a8c5a181c9083604b440881c91e96106a096c1c90836185409682ff058e072420d815f02ab055406086f882bf07240db815f2d66185455b85911bc61fa4a5585f50e4a1ca44c28945108a23fc30e84c71bae1abc7da412d8392106c30a812d05ff) (ReplayFast.packedGroup 6 0x1dcc3cb85f92d223a5209ec61501b22e6400e8187027a06cc6b280df84fe037a09ec01d01b2061c98d813d03b216743cb85f91b3a2f2c4cb8e9483b304f430a80d9173206cc2f482db003a061c98d860d032a52ac1f7879706ea29bc0e283fd02765b041a2911d15b215444b641c58dfa1bac50d413d8366185406c8b992cde0b6c00e8187263618340e483cb2a4203242ce8eeb0dfa1bac2fc811711aa286c517856707da15b409e41b381b207120c3c5e31bfd036600e80d90ffa07640c385632ae252ec478966f1b02307c1c58d7919a23ccc97688fd0545061e0c381b31d09076606c801d03b225d42b1875929764064478966f1e621bdc38f838b0ee6129405683b91cd6318467f8bf12e3e3e34244884283b303643fe801d1d0a3ccc98d82ff1b9e0d640ec8f4b1a12079441984e31439079606c801d0ffa3a1498d8dcf06b207647a58d0903920c9413c871a83b303643fe87a881b3007406c81d903ca12f46b241e59abe037c4e581e52ae223cc30c899319ba3774b5f8de905922f1a06cc01d058625d470080d92976406437b838b07730fec51742c385b600747008f3326360bfc6ce82c507b2079c1618abd07721c6c0c78a6f064a5954abe81e1102e3ebc671826707121ef470a42c383ce0074700931b1b3a3ccc17f860d0f86064c0e488330bf20c942bd895d1bee1e444908f3d0fce378c23c8711071628fc775861b022e5d0a0f3c01d01b107660c38e0103673ccc06f416d898e15e20abd2bd03c60e1452240d981660362092cf792b9d036659e80d91bb9007630a81251426055c3ff801d058635920abc01d024a0b0c6c440e9877e1ef40a5818f09be0484ae7972b10864a4c46e8ae703663b5a00ec0e9024a00742f987970aea055c3ff8def08362f2a0abc61517320714b37879717ea341c0f38dcb02da398c30a8b9907da17cc48482c902ae17a47398a770ee61f443ea86fd176a4c3c3f3898f0b620762164c5cd05910d7661989011815079e2e6835c81d300740f387ff179603a409285f30f2e247c6b28aa1099637ba20dc4cb1541079e092801d03ce2fd42e680e90f2e35346c483d31f890d762ba835c876b13b4ac043a5871a5c720f3c1251c1d049e04c86b508e250141304125803a049c1da81252ae2106c1d24125876a049c00e81250fee2fec6c681e70bca3c8c77a888b083655f41b386f7108a225c20486e11aa5079e092801d024e1fdc5fd85cd1b1a0ed42f9852b1cf65bb45588a77108a1dcc47f861d20321fdc7cb81e6824b0ed4093801d0be6247c5e581251686106c1efc5e50dee1f441ef8dd725120c7c3548760898728dc1a28d5c87bf17947918ef507be079c26184c71bdd130e2f286f70b9a3c8c77a861d11fe2114560971e87bf173490542d985b2385a092c3b5003a14ac09285e90dee1f443b996bf1bee2f2c26f83de824b0ed4093801d0a565afc6fb84df1796049477a8f250ee60f7e2868d64824b00740938bcb031e37dc26f852b2d7e079c55b85f31c2e1efc6b2812529a6210c4238845111e236447f859b0c390ed630a81271e1d0e76a068104868b047c0918bc4830f21f46b2412d8f5e1d72093c127003a5182093c01d025a049c16189cb030e2b943ac841a824f049c00e812d01d2061c1d385e50eb229bc791841b10362c1c58b88451421061e00e812d0c2a061c47881d0830f04ec29596d30c2a16441a285f308362b945af8b69164e061c0928b63160e3c4c5544345971a2b5c478885c825b049c3fe801d0be61c6c1928833073a15d420d89cb0fd204b43928de315420d7426383b51b9d049e00e8345024e106c5a14345803a0d142e685f3123e0c94419841b13961fa409687251bc62a841ae84c71b3a0ed6503837d13890d760a6835c868b2b3c5c1841b11e21c6a0adcdb91d1e3462093c8f1187902362a094aa803b007430a8a13076a585c04680e9003a548463d83cb0bda14ac30a812701923bac3cb859d261a15d40a58a8907d22ed43f385b3094504f64c2813d1672356cba18d92827b3a3c42a8877027a056cba18ccd2c0e358a0adcdcb2c0e335209ecb4112d22bfa093c1c5003b0ed4798801d02b6222c1da808d024e3cc400e815b168e2c3459b8b390b92130c7464127876a3cc400e815b03921fca00ec3b51e62585c00e83a711e613345728b43164e2ad459a401d876a3cc404685f3027a03a4266856f0fae00741a2812716462c841ef8b1e868b240c4e18b0b068a2c4a093c13d1e62133455a81268a6f1ca43af41278be62cbc59883df16650076266852b12061854093801d1656130c29b456f876a3cc4b0b84cd15c90f7e2b78768876b3d7c30a8f0f011a17bc06481c905fe20cc1ef80e9064a3d2c4b59293112a0ed43fe85e71b150ed641983df064a25ac42888d7029614ac6b28ce304ce0ed4512931d0b6629841f4865b0fcd29866b288330322059c6ce8a6f06ea0b147904a259aca29946fc969b1bed281e6eb87fd1c6926161518d112e862c322f7c5ef01b20c923b4c5c91eb1130e26184cd166d049e59c80d91bb1023629581c914c22a0c1e58619024e1ffc3b4966f1dd602343cb859d28ca045c7dd8d888ed318640e2c15701b21e5a093ca6115061864a908c7b0cd20f2c1f687c30392064c2958615024e59bc77586eb011a1e5c2ce891f261a052c544816d130a)) (q (ReplayFast.packedGroup 6 0x8445788a4912de0d0c15d86352c1507ce05380f11731071e25884d281e303c4a5540f583ea1422078c7e907de183c07881c70aae15440a089090392029c39687252772286c07a837506f21ac40fa851304be01ec04c87610de619a40d281f30a3e14942e28117030620ec42285cb0be907ce03d8141014e287c0c4883b108a057646385f51602215207ac72514361cb49dc83ef0c1e03c40e385570aa210e40ae87c30392029c0ca80f5020607cc3b090af132507ce6b586b10cca1abc25294eb0136003c2f540f58e4a286c39693b907de183c07881c70aa210e423780f50d62264a07ac44d04c208dc2f940f192120fbc30780f101ea04044cb890729561e840f987e90e4a286c4b086af06b20b524cbd4ab07de183c07a80f1120e04040f98261132507ce07a93b90382040407680f106ea0de44cb825f05e60c0c0f9953d0051265e1bc86b114361c943f4499385be217c19293b30bdd25a61e083a91b424a140618984906f227c4b44083810620dc9e842d58f8e0b542f993b310ed2646b6393828bc7178c1048874930b0e34ad8497da526251a4b6c603037525a6190888a928f0c9474785969283029c5cc45ed8bc63a3c2f6491f88aa247a282c505007508861f287ad0441005623d85cf080e130400a49278bfe052c4d3401d803a304a088c01d0221029e00e80a6834b00740d24921803a25f248fc01d21ed0d6e00e835a92330074ac34909803a4fa2481c01d2b0523fe00e945491fb007483d48f1803a2c12464c01d1a95134e00e84d2918f0074748488b803a392a43fc01d1c91161600e858489b7007426d44d9803a13622c0c01d0b01161e00e858690fb00746ab4877803a369243ac01d1b31217e00e8dc890bb00746f94855803a39ba419c01d1ce1206e00e8e588fff00746fe47fd803a39f23fbc01d18891fce00e8c388faf007459f47c7803a37523d8c01d16491ea600e8d608f2f00745b94769803a2d423acc01d1a091c7e00e8d028e37007457a461d803a322230dc01d18fd186600e8c748c2b007464745f9803a325a2fac01d17e517ce00e8ca28bdf007465f44d7803a135a2f6c01d1bd517a600e8d3e8bc7007469045cd803a3a2a2cbc01d1cc115e600e8e2e8acb007471843c7803a38b216ac01d1a510a2e5cc954505e108fe7da842b08d907be03a806708e1025e7b9823f1d55009e5ac80f50516026401382112cf215e416a828b012e158c1e3826925462d641f2856504aa4dcc0e88471118e2a94770813a812f07bc04b8564804f0a2c108802703de025c12d402787ca08442bc967905aa158c1c6834d26ce0a2c5ac859724fe009c07781612565165e1088596851715e4b3c82d505161a1493f86b6851715e416a96790ac62d6410885cd051626422e6c579052607c416a96790ac60f1c5ac80f503a20bc439788148b93187c2e145658aca0a4a2d8d1270b3b44c4220912c8b3715bc5e5457f8fe22fea16ac21107ca15e4b1582692cf215ec4a689d705aa0a2c3aa825f02022d6216acb5901de0b522b8ce350fe238da16ac01d0af20a4c0f783e52c5659e42bd894d13d2106c2b882d514a21c9c5ac8a8104221d8412a82572cf64d9c4cd8005034a074481886210c3e26ea2bdc6f52d1515e607f8b588aeb21d45fc456f97f6159e3f88bf88acb50bc331825e8ac709a4b4392aa8a83003c00684ad01f506e63d581b88a1b1e9ca8044cd8156031a098c1210ba615cc26f85ff032204c2265c94d057b03ac15e44c790ae18144a044b58cc650ba250cc3f0fda30ea244ce030fda37fa20dc7c50f8e0c02201c3b113710ff671d8dd90ff638fa1fdcc310ff6313a1efc3b1150d0f2e1f694a88773199c48c43ad8716217a1c1d1af0a52474a1b9c01d014e3c3a13cc27918b90d9612c837285c30b8420183651516115492c436588c25c0213ec01d19be09f46b04359a01e474422a91d4864b00746a442ff803a318a178c2f105fe1fec3f88e9885ff383c3f68e1685e33a5c74e87f51c290b7e00e8e08859300746c242c58fe239ea044c43b01110b0e3fd87f118d50a8e00e894719ad079e46481e684ff0c7ca3842798fea31620f3cd230e2634720f2c123023e2fba0dcc1610ac903760a380dd037107661ea84b4836b1a2c1a8413d86b204f20d9c5a70b6229ec290418780ce05920b6c3ad06ca3c7a09ec3ad2c65037e3df87bd1d39036635882de81670404001401d8c2a03645098f0f01be1fdc00e95712cde3cc4a5d90191b1a3bd44d48bfb071e1dcc2fa8b7b06ce55f408f8843108e2114949887f112e3564b4f82f1081237441c181e31aa6331c49380d301ea06f4637401d81be1fdc06c801d01663a1a06fc61501b23c3c50981e72ae23cc480c8d6517961dcc5a1957d108e21fc6ac813d01be367209ec0d9168618545098f0f003a38040f393911e622f2c1ef87b10afe375a06fc0d90c2a284c78781e71e622f2cab88d65003a38049c88def20321dcc2f486f71bee04ecb60948302da2a942868dd709ba49cc25084a508fe031406080c702c210ac2b584710d5e06d206cc01d0c2a03645cc813d0ffe39fc0d9818701be36220c3c13d01b21ffc30a8b99036659bc683801d1cfe4c6c6e58359030e2fd413c8796830f036409e87ff003a39fc98d8dcb06b20b1430a8b99036659bc68383af03920f2c63d859d1dd6) (q (ReplayFast.packedGroup 6 0x4b7c0b180f91ba64baa07cc7c307da03e400f860d0af207447e08d45020a09c40d689f48af3183408281cf28a2034224ec33906e91206a02946d0c021204989849d08ea15e2300d313093a11d42408e330c024c4c996860106724ee40b34601a626127423a84810ac60ce4a04456395a6231a2acc75f0b9912769898339049a11b454e4481a6260ce421d844d049a2a721fec1cd0be617343d580f087bb07043004381a82215aa0fcc6f503f21e14a6c435f8bae235c42295cf024215cc26f838107ba223214ac0712891084e1628e788143362474b87751ce501966aa829501420fb425687c301f24dcc96d872f0e0a01940ecc5751795019605082951aaa01941fe8065095a1f0c1f680f926e609a415b80a1052a0f046aa848112d201cc4308aaf04264b6c2b180ad0bae127470a8cb703b236ec1d8835f141112760328d551cc60fee3fd8dee80cb2b5425687c307da03e49b98269056e028414a83c11aaa12044b48aaf00ca084c96d8563015a4c5c39883fb0c06230c2ec8ad708f623e44218849252623044a1849d0daa0a440fc86b9169e06941bc8e950ab2324224ec7bd0bb2063c47c8843111e137442488c1252618243e1809f2b7e12742e18dcb09f6176c74a8b6695af0a5413487c307da02841e08d55095a03e49b9848112d22abc96d8563015a0fec4618ad91b22180c47c8ad710852b663fd8e4c91870fec30184ad0f860fb407c937304d20adc050829507823554240896900e6218455782131c2a07641d888c3195a36d41af83f7112a2b5e9498ad691870fec0508e150c060fb413484ad0f8603e49b98295078235542408969155e4b6c2b180ad0bae2ddc4218849252623044618dcd15af3a540d248c381420fb413484ad0f8603e49b982950782355496d8563015a131477f86d5052207e47b48b4e87f712b43e183ed01f24dcc13482b701420a541e08d55090225a4039886118da12b43e183ed01f24dcc13482b701420a541e08d55090225a4039886107f6355414a83c101420fb425687c301f24dcc96d8563015a09a415b848112d201cc4308c670bb21b6c77f88c3109a23e256ac0a11aaa2e624b4ca5712d10a8e151887c84470a6c11193b295a753a42b242d585aa26c2567ce9929ba372a55ec2632a22096a4ebcabd1989270e4eb8453088e45924cec99d02960534613453b938614ec6d74ac98cc61d72463c0a7118d2b1608f81211afd2b062ef80a6957b32e43ba8c8a956f0ba404d4ab3a3b2474c49090c895631dc4b3b8164955f0f94a794aa982964532550c49112b61a9c26d4a078f82281a261d08b20ce05cc837434589860d145d847ef9b12047c3f74a978ae2375a54ac37912792a4e3559308948329048b8922702ea40fa520ca4122ae05dc8114a4182f206047fd459da4324894221902485ab0b542ce912702e2459a2cec44108a616740b8916e83b71f5496481db14812a3637e8cee940708245014a4386de290a545c2df039e2f2a544ce851dc239e24cbc3d3132d2a1e5ca87f5173d2a0e3fa8cc694fb1fd46384a7b8d7228c435f4a778fc60bc2530c7fb1ca129461b58e0e94972d0c3fd8b78948b45648128177245d287650e8cb2944b21c45f04a1f8e72489c91589450c8128768a08c0694272afc94c4a11943614ca503c7c305e1071e22481c690e321c41d883f7112a225c94988452bb6316469c8e8f1ca922fe3fa8bfa8aaf155c71941e7917e079c70949a99352326a4fbc317059a0de24f4c7f517f925de1bc92b706f52516546922c922325144bb8aeb1221275e8bb9173087a45aa1b1c36b06c636724e5d21f2466124485049c38a76052462549a986d60d8464949a786f20c3a4cdd23921461244911499787aa2ffa4b7cbcb124e38024b0c2c318d1257634e88ba928f319c3fd8c6c928b25dc4a28455087a41024a2d03508924912484cc9f28822e4a45fc1e7117e349a45dccab181232d4660895f190509fe13f830087470e8c45d448184d602f405584812161241e7bd971292070ec44fb426d8c120e5c134826d14fa52a241bd45103491e564a085cf839e2fd2205c7bf2e26214c409883d10a2235c0a585ff09be15cc776929f0b9e142c29c8f15030a1e54203840b06d64cea3f7cd8902462fa23e3c5df1e2d1a7e08b8f808be7029c39f8b988bd7029c39f8b608b97172cb9e90168b97371422c869e8af307342bc45a18ff638d22bcc0a70af21fec3e345578fea38da2a8c4c9099e38f2289c7f51aa514262eb83e32e510a76301895c827b052409e85a105390d663b9933e868718b4b0f42d5a2ee48c40b8913085430a8487a915d02f6400a150c2a1223e05bc81542a182ea05c47f8416b854205ac0c0817f1fc10a867fb915b02fa43ba132d2e9128907d60a5814d1855064e3a58f88825f1e5c481890906ae0b7c1b382c91282029c46387bd025e0f040f687ef28ea3ebc2fa8f0f022e21fc9bc8837031e4c6c2cb847b10861ff457392932e26215466982fe825f029c78783571212240c16f83670592250438f812f05fe52ac3f48a4b0d6207d4131936b02022182097c2df12120d5c48183670592250400482df014e231c1d987bd059a064c09783c303920bfc0c883d506e60fa4a27826505aa0c944a3931b0b2e21443fe80e112660a843c889c910aa3bec9af887f0ee6383216ac2cd0e5a) (ReplayFast.packedGroup 6 0x58ac135c5190fa9072e18e814b0c8102f656083c90faa12740e580bd01f601c40678ad3044a2b0405e80a72cde073c1e487c101fe187c0d281392c564b2437684830b864c9427a858d00423edc23a816f2e2a11248a340bd95820f240cc80bd04d60a3c77887d505f2076a0e5c49d15a6029ca7f8ac107921f041cb8399039602f40548fa90c3e1f542e1932509ea1e342c6854925461afc29f41cb893a2b4c11280fb00e259bc1cc853f0b92072c1f845c995821f6405383c90f82182496486ed1ad6120c3f185c3143654ca0e5caa30a7e0e642e4877b014e53fc56087d9073259bc0e787c10272290c35f86b90b1a18dc0e54ad59ce604843ca45c9814e2b0429f87d92cde1f043c694830ece120c2e44ad3803e006407d4ad18b72120c08a830d29052ae68158ab5a23e05f491d4aaf8e2e098a551cac107921f5223bc3c904aa1c5c376958a85c30b8423b8020953b1fd473d4a978e4e380253ac7951cfe39cc63388351c1d291661e87f518dd29060a589eb93d6380251fc0210d7e0b82507c4cf00411d263a491d4842b27341b58df71c02085461e49cda3b21d4c8ea488392ae1e5217bce4d0f2a36242eb888305ed2666918874b247d1fbe196841d0fde133c4cc49c3938627343a591931413407411891bc939b4684186874b203a444c0bd91dc938728b48d0903c935331047028d691bca23a47584957917e2a2a488cd6511f71fd46c648c39ce604845fa48bd814e53fc45e814b1cfd22f605394ff18cd22be61d814b1bfd22365288cc082f305c40bc81751fd9221e6c4888386ce383a190ce4d0f2a0c8470746178c2e368243bc2570d7d209624994ac8fef153c29f47e5820614fa3d5c4ed0a4d1dd631187d50a3a164a0cfc5d712ae067a3a4c74923b91da60f681f70d7e4e1429f47418b7213c48cf80288acb54842b247318066194c22d9401010d1caea02940d056d106620c80208cb7196c21947278ae637da382c70f0742275c89146018de618043d7465ba892577496b4643a046455c0b791188c03106cb4e45eb9da2047ca6243638bd60d8c5518b428bd726a457b459d8b3a558c8108449242d11d68099015087a4042040c0810041113623a844d004116c60e680a70fc9167e4e59097091e426a29fc47112220082203c407004114f629f859f0a7916865208a45088a112481345718cb629522b2d2cb027513fe08f8d88878f1ba4392875c870b2d241c28a74840f1bec3b040f9839e029a010c0f91c6e00846eb40f98aca375c1038e3509fe33ac07c8e210dc60f1c3fd8e331f56073c69592bb17a913fe2d08bd5078e375c1d880f91c42175c62381910ae2081c7198e351f561ef46958e2508f6180c7478851108a24cc446832116ee137408b85b10e2228fc24987cd0ee613fc71485db0a4d16c607c8e210b422f541e38dd7188e15c47198fab1a5638947478851108a2ddc0569293112a0ec45638da7117a32942bd860925d62e4c3ae83970dd24a8c50d8d6d156a38aa2d0c1cf078d15c66eb85a1040f311c1ea80f91c420f1c1038ceb039e18f45ea85d716a623ec7e283df1ada23cc7144207988e03e471083c7040e38cc7d581cf1a562f545a68e24840f0f1c10380f91c42240471240f9988e0f1c2b88e2b1bae0f5407c8ea516a6164cb8988f32526190c6b640f9988e38942d88ceb1c6a1ef41e3860901f234ac7d587fb1c6516c66eb85a11e9638ca2b8cdd7078e17745a986070042073477086231c6e311c71481cf0ada4c6c5ea8da711f6155e1d88f9c8043155c0108d2a8aaf159462383c70fb6155c2b894ff19d6006c7124565839a0f1a010c3c7004207346234021878e1f6c2ab857129fe33ac01088430aca388476682068acb159479886f71ada2f5437096571c51008694986050042369c74a8b5280430f1c3ed855725264c6406986050ae253fc67585df139e32942d8872b0e4e24fc6b69613004116c615d875f043e46dc35e45798ae60484af695ce829b05341b08afc8acb55c454b45638b5250a22aec607141d14360a5814919190cb619685b0893b07340534495a9fe029a196c32d225e10f4894432d888e0cb2240c9c322ee459c220916e865b114c892424d892a124c8934207839e2f520e5c48309ea17220ddcca7195e31f4639801b180906b6a2680a681f33a3c42b80e10322209478488af1b4d0106020931308ee010498981ad272603e42b181bb0902183c07c86230bbe2a5a0ddc1cb067201cc07c8481040e05041ab824d0f22157428681bb184636ac596963b10a221143118ee10bbe368c5808da883770d5c1968883110e211442b849d07b658ec0dd86031c4d127657186230bbe176c6248b011885072e19c807301f21204103814106ae072c12687910aba14344e68b8517b22b4424e8bba8a1b1fdc2b2876910ee127630292611d29072e24080f90ac6183c0e58bd9177e072c31185df0fe22f5a126c1630226158430383c68083120419c824d00824a84307937d1e0e4e12138c74103e71d4c3a8920e80830ce4039824d290e50ec240942b27c2524455c80f9262616a408981631e0e0dc404d8041095a073425185eb014e274c3ad85cc81f3120419c80730c1a07cc2868edb01f107ce306807327720a9c0898162835b4e4c22640f98672120407c81cd03e503e624e833900e6120430683ed26fa)))) (q (q (ReplayFast.packedGroup 6 0x141e48ac1014e1f54b3781a525921bfc376861f020658ac0e687c1018627ec00985890b1e1de428c851d230600844d2898709060a3c00b801f100a05941a881928027030c00283c91582029c3ea92c90dfe040ca7f80130c7a276c13693ed051e1e3440281ed0305004e06183c91582029c3ea92c9000a040408194ff25d21ce4ab5826900264a8c10ac37903070d8c4e640c387922b0405381310faa1dccb3781a525921bfc30f8005020658ac0e6807b039e53fc3e08183051e26144c3826d07461464992878d049202542c6810f061e0d5c4ab80c3014e073c10a424987922b0405381310faa4b2430f8005020658ac3e0966f03060a3c4c38519264a279c1d194ff04da069408081cf0042164c2a485450d3201a43a08043065a08564ab8121153a37da0c1c131000a0f2456080a70faa4b24376966f0c3e04040e681cf29fe1f0402288050306092415d82151dc227d4431827900d64bd404d81ed2ad509e601081a5065a1fbc0f6876912ba12040b88998842b085400280a70306008409883c9158259bc0d2861f039e53fc8c185930eea23cc1968883023e244210ac18300420f2456080a702621f5400288052cde069496486ff0dda187c0e6863d0fc6286c508877502ce064e16a8481099e14ea0c1c3c91582029c3ea8005100a4b2414281032c560264b3082f91de20f3c0c1863d06c61d244cc4183814e04c42c6858f000a02641e48ac10faa1dccb3781a5020207340e794ff12ae273410a88bb00260d8a098c3c9026223d40d24131814e3a9400281cd00f6073ca7f8ac12cde188c3038131013200840c188f30325079e3ca8e4d1b12221c2eb94c52e41064e0c987951c9a383c74c8c671cfe36242eb83d72e51064e4ab81930fea3a1c7298c6f1b1a175c75e41939bc2380461e8e170a1235920c1c1830aa2255c0c98df71bc22a5cae0419387621fd47438e7b18de052c2bc41839c9a39cc56a8e0f1d32319c2058e7e8263029c0e781cd1d4a53fc002966f07922b043ea87730c46181c2068287030604041b1801303261ce445d836b1bee37847008a97187a079c93a8fcd0261064e543836b1515060e05394ff039e3a94b3783c915821f543b986230c0e10341438957014e53fc0e7800500f60734752966f07922b043ea87730c46181c2068287018604840c98df68187060c13c857301861c9a13cc18b107220ec94988d7145209e461a8a471bf509e678a82788307060c41d88451c02576c54e41838306290463042878f2a39347398ad50bae0a1c190440d814e2b04311860707924b2437f85630faa59bc75280050202040c0e6807b29fe4664479837b06d2080c1478269081a1e547268d890bae047cb908847107a22f40c1440d8e721d248ec84350d7e33b49d085210876387450f83f113fe48d484d840d21b50fc63a591dc851b04846fb41938186048444140c3953a39ca002c0a7158200140c980c3051909ae0b58ef902e605dc7f240c3832600141708ac10fb2029ca7f82af01860b3c23b826b2e4a02a2167c7791ee10abe53d82e0818759bc0538005055e0694167826b03262b0417087d9039e53fc1e483f108ea18fc31b86b7153255a4061965288eb0b8423a851f0ef20c7c38b86890b42008223ac4eb295e1c5c55e43f1814e53fc56096390f0607b448d86ed0a3e2af43b78aae859f0abc002966f034a0ad67fa818102ea452a157c26b0326029c00281cd039e53fc1e4936305d2059c03a878b08de1e0c166876915be28fa146c5630a41064e135800503262b0417087d9014e53fc34486b72ad201d4b3781a5039e59040ce4287908e2364aad8e7e84d700140edcac11c9e029a0c9c005017b11bc054c5cb0041001656080a707921f0400281050c3e4b243ea86d50dda1bfc52f809f0a32170c9929345060203cc0548a9f032502a605394ff000a2b041e492c9020a0a3406187d50daa027c30f87c114be14640e785c3021e1bfc992878d0dda0c04054934501e602f414381db061e25dc39c83572cde06940e6826b138622ea135c56d14e9076e167839f0327152478240f38d2e1a2c29f40bda0fa0fc43448593153e3c12054c6ff0792004c5b289a72e9a5892002c00504d602f405480f314ae03bc134966f15820f2406184ad1f524aac3768a190fa9001600280bd015203cc52b80ef014e09a42d88029140a064c1ba8a6f03b6059c2c6854f0523167401041db95820f2407f8fa90faa076cb3a878c832702a407980ef00522814002826b017a295c05383c913b609a42d8966f29fe2b043e08da11cbe0abc15a829113ea120c2c981670b8613cc1f88379134e064c18943f18e2e41f20c9c7b3034a07b4182836301fe0c740c98e4d159e266a18ed02d22be05bc89042918152281405e80ef04d216c4b3780a729fe0f2431786370dda2aec1488f4515a207b40b386b90fed001613580bd015203cc52b80ef04d216c4b3780a7039e2b041e487c10276150472f8029000a043c2e184830d922aec568829084d7187c05341db87920e5416781da817b02a407980ef014e59bca7f8ac10b12163c4a9853f0fb21adc31b84830c3e295c56083c90f8209aa054c0a7017a16242c78edf1582029c05e83c9063a295c0e687c101f602a430f826a863b2b0429f87d9014e02f42c794ff0d6e18dcb3783c90f82005c24180ff0c3e) (q (ReplayFast.packedGroup 6 0x462c3908cf309fe4624234918e8e9314ac059474188b21c9e95f840e8e43462c064918d05aa461a38bd2c529e91bfe3a995a28d5b1d942be84590a5613dc9d08ea50f0d16ee2b18ea28b23140475688a925ee116207ec82701090326356918f23161d4c07e90050dfe03242c6918b0d5a463c2dd90bf00a224848c491870ca600cca0290050dfe1ab48c7917f29ea19dc2c846718e92108a2ddc76923161ab48c784ff230d16462c09499122d15663a9918e81fb1ab48c786ff019216340019187231603f483a83538ea613fa064c353230e1ab48c7918b0192244c963895b0ed103261a980c90e2e4624356918f230e194c8c586ff0ab2465c2a6829528ee464c33885808ab31ab48c791870ca6032437f86732b3d0d4e06491870dfe1c5c8c48467200a00cc356918f0ca6462c79c8f37217e16ec1a98485091e207c053810523224b1c20984f70b22297ca46854881931bfc38b918908ce4014356918f045a53d412080f31dde4614a4891390ab204142d881d10192069c39381a48ab3462c41694770ab11c5e35684170a7e02cc35684170a7e1bfc04c86ad082e14fc29591872316463c38b90bf00ba3b9c9e547178dfe14ac356918f0cea03f483a895b1dce228c031933122fe107c41684af23251bfe356918f2316114c8c346ad8236401423586ff2312461c21e918a8237462c37f918900ae11248c380330e2e08b43a0858f0b1a046c312867f0d06465c8bf824f230a1ab420888ad104e02240bd817521f2241489c46ad890a12440d2907502f605d487c93a52271046e37f918908921d0438b86ad0d6608b439091870066015c08d84230ef222e208dc033023642fc2248057095e464c3b78775082222b43bcc827010d1dd632c865d232246543638d6b25d204a41e5476f89221da607f90748e9f4cf426947178e421bfc8c491870e2e198c8c8875109e51c5e22493370d72464c33784af0e961c5a3a4c8b311a213623a0c9410e431bfc8c491870e7e13cc39091910cf63f4a395c1a72c811c9e0b790f88e431cfc22484f323221d548c984af0e2f136499e8ee28dff119421a9005231611548c346ef866e0bd2376c4190a7914d666580b517590a7e89f9151053e42e2244ca710912489c29a923c891314bc4a242f98dda12243fa82f88ddb3a244de8e048da31e645b646c58c0a26aa350c16705d24d8c4cf469d922a242c967410fadc2043c189469985aa409a087c10f272d191e1438081114919062c68e9e837313c40dc43bd877e0ef45d2463d91fe0b7a306c97d112917b617f87fd13721e5a2f2c0b50dc6126a094c7650251177e1438df68b9f493c53592508b972dd45fa8e0f1b1239fc08f8f148b931bf433687d08b43472c71e459d8ee64a5c4eb45879cfe15dc65e43ad872e59a41d6443b887630222c2c9d525d5094e3628252887715dc63340878876021a2c0c43b0d41134e21d84d28afb10ec2c244db8876136a26cc43b09b1104e21d8412881f10ec2074411887610422bcc43b0b01116621d8586884b10ec212408b8876022a211c43b0845107e21d841e884310ec210402188b200822bbc69d0041116e22d802088af115c01044c989920082260c4c10041115622a802088a7114c010445f88be00822a8c5770041113e22780208897112c010444988920082223c4470041111622280208887110c01044418882008221fc43f004110f621e802088c7118c010446188c2008222ec45d00411506979872a8a2b1bbc86040f1839a03c20dcc60d037114261a28a3689ff114c55044f58baa250a279c033123d137604c95f6899f550c50940dd8c060372167c5e5059d12d63aa84b487731a2c1dc44ad8c7e289a240cac1127d11de3e380a688eb07342f9445195825c1a06ac18f01a90d261168348881b18144e7440b88363a9a1edc41b13750f2672987f11ca10e8e6a987f11aa10cb673487f11ccd0936899824d20d50c864f58e7e85f326f4740429780320a5a16ec2e90f150b562288020853b08945698138851f47548ed874f23b10a1e2be802083630a1c74b8e0f07660d841ed81b11cc50a1e1438e0f06c217341ed88f31ce60f7c2e742879c1e36241438e99051e04f46a6428f8b9a0f2c3c8829d1cc50a1e6c48e0f07b6201cac64279a5924b543e841c18382033a136c6d10b8509ae9da85ec849343ec1ba41ed834a05ae0b5826a82f31a5c03b864682d705e40b541938a7e529c3af41838d0a177c8db861f0b1e1adc3aa87d110d21454ac041318126023c014406780ce2ada061c01f026d005600880190135004e1b1929d06d10016002807b014e53fc56083c90f82040c098856d0c3e4b24b3787d50dda06940618013002a23cc3ca84ff03cd005605381312cde53fc3e083c915820014081861f0faa4b2437680c3002639340d281cd039e00541478045100a060c010859313ea52c40c9808f03da1fbcab592f483270084446809b00d60cb44d884c105b9060e2b680a7013216344468a74802b1f041e48ac1014e53fc00281030262187cb3787d525921bb406180130ee6069436a962b039e261c136932513ce00542c68286802b0e8c26e82690e72261c72681a50ada00842c989f50a92151434c8069142e010c19682dd002a130469c8e770e42494a061d62b08d61afc43b8093011e0a3c50b898713ea14642c940138262) (ReplayFast.packedGroup 6 0xf261e484c1065903be0779249089240e2077c45501dd118e6968dad041232a222cc5090276299489143eb9c9a0dde4e588250b3d0cfe1b08cd8866716143f342c987620ebc5d2426b97da047c0b6cd7f02422ee20aec26b02ba4c6c31085dd158205b48f391fb0206422c163c491035509ae0ae85dd034a2b042958287151209ac0ae85dd034a0a1c98d85db058909ae0ae85db0bba177c0d242218bb6177429582e10d12264435e8663227a088414385df058a2a22110c081206641540d58407151106ae1e48de081f7088407d41a9ac6251d435e838b04a24c1a0b6c05523ce47ec22a901682ab169c2d4815482bb4c6c5608f0e82ab4d6c2b0401d8d623cba004c0090b620742004c12f118e1e5c0aa85f50012057400e85d926360b241bf884325260bfcb94881b1d1e17a20aec7d70fe61ea4135837e82ab0b7c4a087970bea05541bf8845064a225c0b684090bde1c7c3f481a90af61ac407f81aa82ab0b24004c94100120b7c0e8871f0bea1e5c0aa83250bea262c43f85f50812225c42288f9015a1be20aac2c7014e1d6446483d316920f7c44581551065002646380090f7a029c2fa818f26361e5c17f85970ffa29a466985fb1f5e057442a88ef10fd0bd608b8a4285cb48c490c844124490b8e2eb8ecd299a1792154d57103010a663fa8b3884db0e2c9ef42418fea2c320f8c4af096243820d5c62d0c5e07c47ab873c83531c944e24181959a2d0a0bbc13b0e09043640c87890a6214b48b7410ba07610f482340fda4ae49b4221905081df411421e904e814728cc23b408b902a1c9455f408999c653fc7074075a88214fa02ac05508be0b548084055a02a00848f24053800a407a026c6632e6d00b62ac9005005a461402a918f048203248c68463009a44e4029817700ea022440e88230e764bdc9ee857d22fe14ac2979405231101d62ac90050066461a02ac559200a013489c8053019246340bb805519421c842be88ed230e209c019808480ab156480280c9231a03f42ac9005005a461403a823522fe08b434380c9231a013489c81771e723cdc02a85291dde461c8c58347006616448ca86650eca514c07584cb283a13dc3b7874080eb013489c80750e4215648028053019246340bb91870066164404491951046199497b86ad0bdd01d63908559005a096c02a80750a56501202ac0c9231a1564802804d227205dc3cb91890a5e16ec5b6402d8ab24014064918d01fa013489c802d21f21564802802f00a603248c68177230e140c0518458805b156402a918901de462c016810b231e0324802918d08c6013489c86ff019246342ac900502ee022a085c22d0e2d00b608584f70ab24014064918d01de463c23180552312013489c805302ee32842be88ed104e04348ca83070276069c83a802d010904362ac9005019246348c78463009a44e40bb8ca10afa23ac48b88e51246465c339865114ce567c18d822d1319042e2ac900501924634077918f08c6013489c817708b2239c96386a3230d03be064918d0ab2401407780fd88be462a077c559200a013489c80c9231a05dc8c380330b22465433280ef09ee1d0424281a481df0c1c2ac9005009a44e402980c9231a05dc3c68765194215f4051c0fd11d901d6064918d0ab24014026913902ee06943cb85dd090a461c01986891e723cdc3938b6d0a02154c8ca847d0cca1d9418040558ab240140269139019246340bb852f034a1e5c5b6860728a101362ac9005009a03248c6918708de0082026c0c9231a156480291871e723cdc03a918b009a05f40c090f9230a028c83a849100a9028e085804712ca00a405182f50dde50b202ac559200a03248c69187004201340c09185008245fc02a8075006603bc043822d2ad2156480280c9231a01340c0918502fa43e48c38021021a463c0198f391e6e14ac2ad85550e4e13dc28090f1232a199418382af06ee0b8c09d870f066e0ccc0d594bb04d903be2ac9005019246340268181230a05f487c9187004204348c7918b0d1201d4019881f103a2084963892311a23ab4207841109a6136c8ca84f70ae61894313864d0cb21cfc9a18307232255a48cb94830f36235438992e923250136064918d0ab240148c3802100ea00cc02683eb0109013679c8473045a15648028051217e04348c7868900aa45fc9458f3700ea5644154833f019246348c3802105ca462c3079075092200cc07794050a560584393804d09ee14040d49195053204ea307d1870c1e1564802803301924634010808500a203fc85f460f819246342ac9005230e008441192f70e921162239c0c9231a1564802918700ea008404583eb90464bdc2be852b2ad1043608684850ab24014064918d08c6461c3ba87790066194c99192b9082104362ac900501924634231869b230e11cc01987750ef24c8c2b494251226465487c92c70d4613dc086917f00aa1cc2086c559200a03248c6876900ea3ce479b83392a620c1c98292d3021a183c1f582e30276155487881ab04d91de62ac900501924634231869b045a53d412087f923091dd634d8559019240148c6846308e619cc21c91968dff4e1c37f4769a30a06040d2474989ee140c9d290f88ab315648c346ff922e1bfa393c7270af115663a4918b0e42040408190bf20ea12443b48775231211a42ac477580ba12c43a784208ed3))) (q (ReplayFast.packedGroup 6 0x4d657889ef2c1d04be3588aca8223242c973876081db20443ae400985be231c1d9812f00120bfc076860d2cd503c6355853681db00241d98373025e1cb475485ec814f13048f2408da36208c4808400986e617cc2e680090b624ee4076812f0f2e03c404680090b62264c2f985cd09ba0822046c0090be61734078879703c604bc07688c7029a07242fa85d9077e0de405383dd10c20504046807b0c8a02640888189107624cc09a86d51eda1f3209ac0090be617341bc808d04b21d82046c1e30be617340a680a707ba21840a0800906f203c43cb812f01da07242fa88c7011a1ad409a81110d3d0236046844c826b0fbc30895b329564bf429240a78012078c2f985cd06f203c4053879701da05341f785b12772184409a81690b4a0c2c7eb8861135a56cca5580ff02221ed497e8aa70b06270438f40ed8012078c2f985cd05460de431e814d0f2e03c42ca80ed012a04d40b4900f228605bc88240ed801217cc2e680ed01e216543cb81e305460de431e827d0ada05340e485f5118e0f7443081411f02045c0ca907f2a6a47540f7865b1565065600485f30b9a18441f78379029a1f0c0ca81f91e960b9c0828fb906490b9e1e083ef0be61734004819512160a0c83c82e706021ed43928f8e85cf1aa439482e6864b0f044b48617130e1462151c5f30b9a002407885950d6a0264046847081db03b443080f11f7d09f600485b1277217cc2e6827d135a03c42ca427d80120de40f185f30b9a002431e814d118e1fa4a55872504fa516ca138785025109f600485b127722a542f741e3801224642d881e30be617341ba879706e64ee426e80f10b2a082608891d683c709f42f985cd03c63d2c0d2800906e20d6c46381c90bea17642d880a7064a3c3c9dc91af0bc6082447e8fc510f909f62f985cd03c63d2c00488c7039217d42d8861d0c2a186c1ec81a50da617e20f1c5b100120d6c2f9837123aa0a8c1a481e304fa0e0ca608921291d0a8e30c861c84fb16c400488c7039217d42ec827d054623f47e28a030c39186600488c7039217d42ec83bf031e1ef42d886190c2a186c38d826710951d2621e8ffa8e8b43740be90b68e87096c130804b2a8d1d063a784228e7b45243a9914c8e631cc40d340239382008c67841b58d7a50d40da46c18d7e0154360473188be0b5481c4727880e175c09082871602212442388c111b249f224cc5dd08d6188c08185b3259d0fee24c86bf00aa0fb436083fb0fc5126624c80550d7d1c5e1b08db88e2b25d409f46338aa23c5226fce0b0a790d7e1af82d508ae47f21afd1e508ba47a2004c373039200220c2c5730ba6048426f85fd031e052c1f18a472e522724785885110a61e4c42288d7107a204c319850b030a14e41af865d0072110c208880d0eed0ff61f18926829b52ac0e483fd0bea00243cb88c7077e04bc0a6885d10ea3d1c3ff414d8ffa217c0a688548d67136c351c6a708210fee34294b683c71c6c3d881e311e1074635181d085fb0e441c7838b04be0bf413042e78eb609c42e6427b84f633c2010d219245e008481241a78e2e495202ac62d0d660154333871504b650e41fd918b0cc61994358822d12825134173885b0e7647fc3938743236a47c40d392008e4f500c901471587f61acc12893930dff1c548f242e7845a479401f91d505ce480a31dcdcf1b3a1fec6e5462f9bee141e73c87fb1ce5109e14385df06c236f2129c063084d074637f9250834f3b2414d93be80ab09641fd86670cca1acc116802d23ca480c02a8f6923f640547b5871526fe4524283910b279e18bc12c86b300aa0fec8fd822d0cce00b48f286652406405438a937f2292141c885864d0d62198c12791ff0c5a129464f81a706325c9497a920504a659048d4863b11be0742283c50702de2102129d1b513fe094c9004717a09e008493b462f8c5e18b402a91fb202a110c8f8972525ea5d3c2a44715a02a110c8f847058cc619940d646ffa4ce110c82646f997260f2c9df46ef8d461d148f6845520391ab68f6843d23f10fee33186650d621acc4a0944d0d5a132473384c907f51ab635889410cc61994a2686670d661bbc4a082f10c12398c2608e4d039a5144252856d015a5cfc5ba86ed11f21ab442146ed8aea2f22356d29311ba0bc463389410d5a37b43018e8f1d2a348c6cd83cb26361e4445786ed1bfd1ab6b8981b10d5a39fa377c941289a39942608e4d2e7e5cd40e68bf719ca31a470882f116ea0f543778843252625ac9f58f511d011bbe25280ad0c662bbc73a46ada636372a351c6a3087a112481b46a3a48e11548214673986e05246cb46518ebe0a5429f462781325922307c2670e2a43422fdce1519c61b8c6f045e993ee0dea2f2c5e5144a37b22f2c871174a2e2c2718baa8b9f5b5c38045a99fde111c7f445a78b52169c22a8453205116a690c902508b648c22d3d02108c248722c8d17708aa45aa2accdf70e7e37842ac8a0f0b21167e6708c991bea2f2444685978776191a2c8c4070b9d16160a585ff077604cc54d8791108652a4949905a8afb02040c4457ba76a573a161c2c314fa2582250c4a118811586221916e880b1014668455b8fea2d0a2acce0f19c61b746f040ef81de49ac827844324a9154e93d845520b114c6229845b209914a622a845f24b5140631c862d090e09e2239d56b2705) (q (ReplayFast.packedGroup 6 0x35f41e384ad0601057622e931b0eb2069c0ae83830eb6073c1b28e451b6631442ab8bde86cb4c6c0e781db0d12109c1b2837488bb1d640d381db0a5606ac3b483c908b91da616285f6884f486c010922f0922040c84e415d8a3e0bf40ae8361084e36cc6de840723cd069e3ad81cf03b61d6434487692636069c53783658ed61dba0d3c6890eb21d6c3b4931b03b6073c3b5876f034e0d9422c476f8a3e12b454987250bda4bac1ca838b2dae0954a0c476bac824bd23b4c1db1c2a0e0c28f82fd039e2f2c0ae8d9d187a385c3628df68eb7076c3ac8f6f28f215722efc2870426177a3acc2ad2e491d3e344822e8e634e4ca1c825e8e5f23cc178472d85d205aa1fdc3fb05e11c7e2f683cb27d91c6e2648b8d17d62fe45ef8bcb17c6296c5f847079d0231a478a8e148df30ab421946d985c20ab40a78edf0a7d1b4e0028ac10a7e1b6408281930da51b660e780052e361b6429f86efa8621d7a36ccac12e3614fc28092f485bf442c3a9910e83330c941bd85a6829f00140e781052e36146c16f40a58482073c00287c10db2041402380d1003e0664052814e8db314fc0028ac103263b7c28d86d38a020c622b2cac10ac91b4637786fe8d6f13b42c946a7927a05da34fd1e523d2111c8f1461d8c3a44c234ec44722d518867fe8ff908a64002220d1f10882479230ed12d0882449a251c103020202ac098449993a64bd222ec407050e493216ac2d50931112e310861c888b073425185b305f910fe1c1806680470a4c01142d585aa117422542d5887e111416a9244887f10fc92746999b9636743fa8dd088af2914633443f887e4992225c4990896115c9204695a37608c480d464f89b619163538eca84e756041394641801e262231ec1cd03324a9a311c9471879117e28f855a8043008422f84550d31117e810845f2435069e3878a65034e1cc482b845524b91886310844505aa478a310d1f1087e479230fc35f240d18768f991fb087a479a24cc499249a490c223925889331264931844124e1126621e845324dd002624c80088c37277400445858b0a002230cc6f90011185e96680088ae315c40044221844200222ddc5bb0011185634e800881130224004408b81160022308c641001118368d580088b3b1674004417982f200220c1c1830011182648a80088a47148c0044607aa0a00222fcc8150011158e2b180088abb157400445f7951200222fac909001117ce4e8800887970f2c00445ef958e00222f6cb930011144628880088bc73e5400445e197a600221fcc3f9001117768d380088bb752a400445cd929e00222e4cfab00111696327800886470c8c00445959f6600222c7cea500111636b9d80088b135cbc004455ba8a2002229bca550011149696780088a3f181c004451b8b12002228cc58f001113262c68008890f176c004444d8c12002217ec623001109c6310800884df178400441cd8bba00220e2c1c516e9014e0298486838b00240d281b9125e09c41378b63168613240e68ae52c0e1fec58b8b791d4a0f2c64f91f10e9a10648ff81c516d909be0dc826f16c613248fe42718e7e2c1c00288da837300240d281b9089a51420dcc92f04e20024137821503721cfc46d8519000a4b3457b837b036d09c6004861f0b1e16340dc826f034a177439f809904be098417e827111b64b343e885c906ea520c0948a5485fb098412f866b0956092417e44ab80122afc363881485fb098412f837505fa0c145cd95f90e0e1286b1787e28373002425081b90b1a501425585198012069439f88db0ab61bf4375881516f512ae0d2826f0fca1292250c00903721634a02826f042a026429f42418c3e00220dcc00904de128404c8091037209047d888ab0d2a5c9c25586070da22932120c0090372128404880990a320904a3986092db1146613781b9043e24bc43d8fb48373002425080910132025413781a50bba1cfc3488935290e02fc014826503723ed2255c83700111286170826f801209bc226c609125d09be004826f106d0fbea0686d887db1a1411742ad9dc20022137c00907de09bcaa2892e84df002439f81a507de16c424286850f7608bc235858f0b1a0a641f6872f089a041499784a5055a0acc331945b0796263c40a812903be08b40b383a904de095464395f908ee29bc8ef91af23aa403c8e8865d095509be12d90f10a3609ba226c00907de1cfc0d2868505321cbc30485dd089a1b5424f86630796027c1ed444d801206941f7873f05321cbc2ee83cb149651348db812887df0fbc0d2873f07b10fbe00483ef0e7e090430483fa87df00240d285dd048218241f7858d17262afc34387b50ed625cc52543ef801209047528a4a87bb12bc33d874080c7018c341820e87b300242ee86851ad64a2439b4299801217743428264848300245bd81cd04820a640d2873f0fea2b84b0388732cde2bfa1d2ce1f00110e0e0e6800886e732ac05a8b9c86e3447c1adc37708390d26183851f2bfd0cb61968dee864b0da450641cf839e0022185d16722de11048bb42ff80d65122161c2c309410b9e15c8295056d0b7e219853e854719dc119803f0ad109f64f98008845f1afc02a86b6841319f425780630e810026004894083f30fb42fb41e3805a3f24117823b201107260348934832b0c5470e8aac82d30e341d28a850699053649e9661046d) (ReplayFast.packedGroup 6 0x9042828553058e50d435e86850fc601d2163c5310bde155c163857d887a1a7a2abc4530d3d0b1e92282c72151154e37a93488a630de41b183aa8a0b146417b845d00d2146c1c9804f0a0a198c294c69f087a114c8fa45058726040c3b0907f03a202ca13dd0a7087a42aa0e8c50503a2124c13d4505a10a10f4843445d88ba4d74a22876088bb1d7c340875c80eb06ac260832c80d31464027828f0a32146c17b972500e9013e17b804f0a32146c03a9725009e146437f404f8a320bdc034845d0a3247f4027866326ed013e28c804f0136146c21f845d014223cc8fe84ad8a32198ca1a86bd13a656a49a3839703f1013e17b8519009e01a608187610eba1a1435e866724fe2794b668cf0809f01a402785190a360bdc1c98103020210fc22e81a523fa4524867908923ca46d48f88755013a00e434189ff01510e4e035839288bb146434d82f708ba146c256809b00d6109a256c69b001a0e4c213445d85ee1a6c28d851900eb01d43af42f78a3614642b6845d05ee383c2568577193512b628c845d0d7e47f2227c0051c2910ee64a814b18010bde0d284ad111a1afc1c182f724620dec1bc88f305e2188c29b93d3089e45da17bc88d0b0e10ec0a5971305ee214c479883d0afa44ea256c6bf23fa02842bb88f32275117628c845d095a14145078a608a0b146472684c11cc512b628c8e0f141e378222ec5190d7e069447986d906f60da41d5845980d61be2227c14b088f26dc74043ab875610f4229922887d70c4c18a83c118050eae90e8447242d0e4e8c093210ebd0dc603b803d051d01de01e868926fe08bc3ae94a7020a09c45a585930a9a01dc8609289018a4e4caa3834b06f60dd451c931b01d90d2e2c9835104b6078c5378473035a16748ef4077807a1a24117875d294e164c2a6810504e2073c9bf834b25f600f42c9854d00ee5c6c1a89317000a0e4c53785490e1e11641cc85db07910d2e344822f0eba0dec1ba8255049e122c964870f1f962a4c4ef971b25e90a3e147843d08aa404a147d0110892478a0f2c74d23f907468fb843d23d500f6017809908d600f41bd8325051d00f6017846b0132040c252837b064a1d841f5402f805e13242b6803d038a0e0c0e781d1110e172c63341d183a21d4480a41d18a32073c09d8383038a1d44885817b02de14243fa91d522920dd49ed853703ca3632041c48f0c9d00f628c82a10e7e00bc01e8fe3221613cc883403d8e7e00bca92803d010613cc050c37b064a4752041c37b064a474201ed0152022123c32c803d0d6500be28c81d10106406c050834b22221d84232802e81431c3c90981c50142073c532813b0aea1fec562911086971464150c1cf0275020e1a58ac1099214641c181cf0aca4b24a9283ab038a020c1ab91110a1226bc4dc8263971a048462d4083869654940e281ad0a3215941c1800503a2132415082e92aaa098c232808322210d2e0028ac103a214641bd8325039e1594b09911f15220c9e1d08af683a3146404c8103039e12941bd832502760dc40d24083a03600be8fb803b010600bc41088d103a212140dc84db23fd0bae86082b7a5ce1292017c057005e00ec0438085045a05bc25290c101fe4b9c548837906f6185c8a793d3262614dc51685bd09620cb2041d1f700ae00bc01d81a502f605bc04184c9056e021c1c1914f02ce0ba48ed822d1eea4f4c1bd9313066e14dc30b91eb23fe46ec0d58231092200b48478f6120fd0ade0d281d1810605bc0bd91db229e00ec264838302ce0c6c40e93310e76015c98993db242a19fc21191ff237612c410790d505360d2a041c17d241100ee0e88083007614c42a941dd856e03b2041c08304e20082041c0830e9e4bec00b97250a3e00ec7ba81dd05fa152424186cd0eb9020e97d97250a3e14ac3449479272600ec2ad84a5055a327c3959215203611548e4917922660c9c041822d04621af4333918a83bb3aec22a8fc280774e4c227903724be470ca3c916d08ba44ac017816f021212b432686650cce3acc8d282eb046200ec0f48505137e216c64f873b03ba4852256c68928f245b4b92852b2726470c35e822d24a214a464f8083064e485222ec44f24be4becb92845d206e494425285290a361caa22ec44f1f4240dc92f86892e4a4bec00b92510a52117424186cd0eba08ba22ecf7504e21522227c44f206d10ce219843100325b42227c46124a1112e225844708a64492225d12f087a44a2220d107087a4422085c5a91fd503f607e810b08aa11249254427888247f21b2c44f088e3faa1afce17148e30f216ac7171bdd08860b391a306e907e61bd870106f1069e2e7837882bb0e0c61e41459d0e38043f88e8481c727847424021828a038c010815c828b038c8fd413da63e0ab470e40e386be008601086890895008611780210206069a054c0a9028605142e340a983aa202c401886b105e083c0a480e2804307e40d2813d01520084b9241f9888a117c08180a92e4a04f20d3c44b027a11140d38105034a00848c041a7834a04f408080a900422b0a0aec61f08a6479a09ec2d505c2008e03586ee804304f4010851f05fa076c3ac86890d7a177c33186670046040c1104021a6360de41b18435004104f61c1875b039e076c29587590d121ac40d3845d263607e40ae828718b634ec6de85f717d639144c5813d19f2))))) (q (q (q (ReplayFast.packedGroup 6 0x268c0b386a90d6a077c1b1837906220c4c4859641053a4b5c299822389fa2654630417f889a0bf413785c90bba01442d2815b0dea022c2e281a50ac6163c36a85ed0bb61ca43aa8a01079e3ed411f82e1272e27e404c877306c60de40bf8df709ae39e20bfc17f024244120bfcbad15162ef41118b9c82b7113417e858f0b4a01442ee939513a6056c2f685370bb652ac3aa935d072a0e2c7da866b13f20c5a0adc44d05fa09bc2e285a5034a163c02885dd0b921e441c1817f05f6056c5c68bad17c62f2c1ea89c901c22fc4195931b1779056e2e48ce50342210c4229293112e29cc0d285c912c6109c0ad8c51182e262c607415b8b92249c4d9931b07a2056a213c89d18d905fe2d2817f073f172417dcbeb1bee39e467c8e45131634ea0bfc5a5272a06942e48121174a048408b8bcb171a2eb45f184e302fe2aaa144c4c928090a0e4eb83a122290146028844d0be605f630b803c80a30bec1c1844d0ec21abc04586b506c60de43ae86a9084e073c2e494cf0bba014404a884f26fa04140f180c5008e4c5c0d2816b02ee1324138839f2c360c3c1c8932480a30bec22687610d5e022c35a836306f21aa4213863f039e1724a6785dd0e7e0a0c0b38d330992286c27783a50b4a11a40d2846300a22ae4247911b204a05f491740518512014455a4463a43640840be911680a31964144874500a213cc88d903d11ee48ba144d0271fca402c281846285070bec22687610d5e022c35a836306f21aa4213863f0e7e154c5178283001211a42ab81a485071d8435786a9084e18fc2a985db03be28bc17d844d01161ad41b18379039e1724a6785dd0f8604142b09143034a0de429d857903c65c5c81e820105060a2424792ae8af30d8c21d4561819608040f191430a1b054421dc50d132e10ea2a9c2fb089a1d84357808b0d6a0d8c1bc875d0d52109c0e785c9299e17743e1839507160e641e787e10aa6132401e846b021e04143b382710b864c5c065820103c6450c286815195e6054456d450d8a1a10ec62d83df16fd154e17d844d0ec21abc04586b506c60de43ae81cf0d52177439f85a50aba06942a9846f0aaf040c29983770a75154e96b82ff2c8205aa17dc44d0ec21abc04586b506f2073c35485dd0b92155c2ed94ab072a0e2c1cb829d044a2b4caf982fb0aa61574a0642fb8d6a00f417d96268aaf17242ab83830449155e3b086a9084e1e84349875d0d5e18fc0ef8129089a073c35a85dd0b92154c01e96df07060a722a9c10108dd14ce8aa907122b2455c67990ba867f0cfc671453196c62c1c7848b168a530d9c5db45059c2a14243ab87cc86ff38542ec83bf0f9a24c449b9293102e0dfc6af8a471835131e1f184c7148d135e1d983f710ca1f321e8c3d12be912b6b898e8888e7451c8a68921217111862bc92bf0825117675b842288b72e443f88b8288b3472c2ad4453883237ba225c4732ae22642220cc6d087f1fc463744278ec21d74357932a882b07a4981858083534e840d443658716176a185c0a30c2d05b63e5816c82df05bc898845b224d07d60fa8dc10292317a172c2e505f109ee8a49147087a4512135c30b04d609ec8b241f3a236445c21e911883cb07cc0f291fe85ef1a149db42e591b6052c16142c79f123f9c2298fee80d301a48b385611ff901a6034844908aa4592135c453087a45ca0b6c16d05b6048c135428fa24e3fac221912c821f58fc087427b8d3a0c2a132c47d08fe0c04217802883fb14642c641fb8a3e132417e41a3839a1a3c132410b8216068c89784492261068e085836508c244b2033c1a30706019c2a78042836b112c30e41a3a01a14fa084c1091d72114c757410988c211547cf40e58c42164422d846122cd01a63a48ff880171464072800b008501161bc83630a620b92005c1090202146428d800b00d2129407282410d7e198c3aa86f7286a1f8c196814508320112084c06101cb01a428d85191dbe116408240698a361464034810304825c940cc88f300ea14cca208a7680eb51043af40698206018628c804f851e1bfa022d0cd23e212cc35640438a52109a005c51900d2040c02781b5087a421428c804f00d2146c21f81b5087a451428c82f7009e01a428d8101072601d40158043008a02cc0da857d087a00340d290cb0a32074c39f8441013a12c4030843d0212068c0058803119a0a6c41788b109ae56440728d2f0926052c12991c3238a198ca1a41b58a3601a403a80450166074c021802b0a320bdc1c98103020210fc02784f7036a112c34f84530cc243ac85491730922027402c8109238210520dac51b00d2146417b839323c6146417b80690206146c1c98075008a0e0c027843f03fa09ec05984f7058e07ec0da8c8505b60dea13dc2771c86198c22e41fb8a360e0c027851900d210fc08182f707260b1c0da837b03fa01d4a0a800d091e124413d8ed9095a198c345949308b906d60348075008a146417b851b0726040c21f81a5036a49fc33181fb1c860da41d5c37719e10b1e0d2837906c6455c282909883fb069428d851911e646fc1bd836922ae42640da855280eb146417b80690a360e4c0818101087e013c1c181a500ea23cc002837b06d207f41d580b3237e06d435e8685058e455c84c8553a42e1416248853a858f10f40f8899d22a901d6034851905ee146c1c98103009e) (ReplayFast.packedGroup 6 0x158c30640778ac6073c1c1807705ba183203bc5630c1a008435a832506f600740e78047096a0a5c32d858d20ca12240a240478d0a2b0400293f1008e127418581a5035a4b24a90838d07160e3c1c8814d00ee07b4370831f030625d436680210be6158c9fa86b503660c940b4816701a205aa0f6c077029a00149f88ac1008e4b241c7838b035a1a14185870504f21d940a8817d00421ad42a583252c2615040f6846e82d705ac08a815a82fb00f42c94077829a00149f88ac1008e4b241c5838d2a4206b40d2868506161c140fd81db055a1af42b282790eca05f49bf943300ee3e220bec1a5009e0944081834d14de0d6c0f9414d800a4fc4560804725920e441c5838d0d0a0c2c382837b06ea1ad412c824f0042060c13c85930f4a0d549bf804e808f00149f88685045e05f4342822f158207ec023411393522f3a023c00527e2011c0898685029a08bc4b39569052a04140e7971a842f365472641539be2339c5e78e1312023792089c6850225053612c8113a5f211441bd40478d0a08bc00293f1034a011c04c8c03042e4be42288368808f1a1411781130992163c28f81cf034a2b043e0945d008e11bc399842b0d9a100454f958109d215540a9816a808f0534342822f022613241c1858f000a096c023943d0209011e26481cf034a011c0b593ab02c75c6c9be93c302c505365608685045e044c26483830b1e147c0e781a5000a4fc43e0845126ae0f143c192f90d9a096c54f943d020a5c6c268947502c605aa089c00527e2185c342822f034a00149f8803d0706044c4b88667077252fc10287430e59044e0e7800527e21a14117803d034a044c10b814d027640c210bc00527e207b608180c2829b00149f88685045e00f410b814d0132596a0a6c3830b1e00140f682e902ce08ac0a6810484572b043e08a8101fe01b4165945d015e13b412d85c304220c8a10bc00527e21a1411781a50226034602380c3ac520eaa023c04701860342089cac1007a0e0c2c7836914de026412d82110e6a085c19181cf02260ad40efc2e902ca386c1da4113958204eca41816b0fa605941c881132b0105de23d8603097228ac465415b82060404266415195820d94964414d81a25c6c404413f8f6e00f417040dba58e3b2a051c32508ce11ac28c873f007a59840e7810102760144193910480a32acc125401d87060074028844d0bba073c05186af0d521ad43aa808b06f60c942f692eb099e0e2c09f814d039a1becb58800903f6078c06d414d889a177400e81cf01461abc35a837b0d5201443aa85ed25d60e2c09f84cf064a04ec1c187db0e7e06940bb814d04e2054429587a114362554361952f03c611a408091dd02b6065491281b7896643620cac4af096e436a0adc15b123a22dc46984d9244a19ec20f415b8e4619f48d74151834a0e2c226808b02ce05fc0b581030759053622680a30d6a01443aa84cf003a0c941bd86af011617740e7813b07061cfc0fd82fd02ce11ac232831d1f12190c7f984af0cf619c209fcac10e29028e22685dd003a073c09d838300a217240ad84c9014614dc0b3837514de077c94c814d01b61bdc0d283a1087643ba06dc1670e1e05dc4eb815122c1028e3af8729251a014436a809f089a073c00e85c90fc2028c0e686f30df61bdc3d783db079a1db42df40a381b6028c0d240db803a0144226837506f60cec045866b1359028e0ad84c9003a014405180990c4e1edc11f40a382b6172422685dd00a200741c181cf0ebe1ca413880a309924a3406d94052b4e14fa06dc325027605340bb83a1027e43bc06d843a82b71d7c394844d039e007402885dd0b9216942c78563034a3ed4170931b054e0264b30837514de1a9a051c4390146132423640a38b9208ac00e96a709ba11342ee81cf02760e0c02881670116260c1be86f10cd206dc14181a4803b0e0c0ad85c901461ad404c801d03be065412492d30a7d06560ad80a3013200740ef83570d6a1d7c38885c9032a0b462988ae483bf026435a85c922a614fa00ec44d01160dbc00e4195889a073c0ad84c90ada17742e48223032a077c6718df7044f2f2c2c28c3c83bf0b240ef8afd174a2f8c5c684e31759077e62d8cf91a76138c72b41959c022fc44f88e6a82ff1134045858313a64d743da85ec8147056c26480510b92073c051862d0d5e0df4334866b0dea05fc113826f20da06541ab80510146056c264844d039e1abc1be86f502fe01ec0d286f10ada17740ef871b19ca2292137c5370bb60de4b8241df839e0e7a0bfc75f0a7e08fc087d71b2891028e02886d5013e11340e7815b09921f0c045837902fe1c94394875506020b4405185db0716043c3b381df0ca204141388a1483bf13242338101020611342e4929906f20d8c0b381cf00a2177439f853303be088c0d241df8df63ba413740a382fe1c94394830105a201440518755089a1724045929906f20d8c0ad84c902ce1b5404f81cf0bba1cfc3f0812903be0f04386827107b6297c11f810108ce3ba4299826f927a143211fc6510209077e22683332baa4e3a0bfc44d01160de40e7815b00a217742e485ed25d61d7c1ca838b0d5211ac05192d128320c4414e890b0209056e028815b02fe1fa452e87290eaa3ed20bfc44d00a2056c37a808b07821ba417e826f0b4a06942c785dd0b921cfc0bf92d11436)) (q (ReplayFast.packedGroup 6 0x19b466787d30c1211fc2e0820b04ea5ac4760837d0e6e29da105c66b218104460e6811083f3073434486670602044623e928912161492038c22d00e218542d9855a819713fc8e8407180ce119c264889080cf08b410582470002069c9c981cd0042019c64f81dd0a3e150c31e823703320de40fc82f306060e0c4498aa5073201c42a4884f020a0994065894b02220bc2105c1a704160084003d00d193e08b40059393039a24f41ab837903f20e0c11581cf07320e6c1f4854908fa001c07dc22d0ebe0714178966f02b617942cf4071863201c407d422b87ca07e2105c22d03db00840eec00b0b25069e344831928f24bec21a9393045a0084082800b27464e0c64f872b0cc6199c51681e3034e0dc20e1c61705e1065e0cb80c1015d06ae08182e0812f025c06441a992261602022ce8f01f1005e0d481ab003a005c01081cf070601140e181dd00aa058c79e92e503661d720b1c055003a0ab498d844d039e00843aa8725152628bc50d84ef072a0e5c1cc87710e1e29e40ef856b04e2058c9928a810209077ea538c192861077600e931b06f20d8c14886890a9a1af42f685db0cc6199ca1889c72e36030a0e1c1ab0352007402282ad2636073c0d28383002e00840e1875d0e521c9421a81d106f20d8c00a86bd2bfe58c420e81f283a34c6c226805504b2095c5498a2f143613bc1ca838b0ad61dc4699830f0e1d070e36a84b50cc6027c79e81b39a2615143648271193901160d5844d034a06a41c18017003a00842e480610016009c02a92eb157e17b43ae838b072e059c29d962f0e1a01140348103041501164968ac3053e34c200bc1a90356007401080170bb6327c0214017889a06940d983830ec21b5404f875f251a0074010839707d21f840e180450dde150c00b827109063272022c021008a15ac29f85b900de128a0e1c5f50a7609aa0d9c44d0f8600740108761251a019c0d98383201a059c29f95b704e227d20d9c44d011614dc335936a835339345308de0830f18e496b416ba3c614bc8a24169889a0bc20adc15b0e961d4c908415ba3fa1d1c900414d9506326a09ac6c107da17b2098c6312c6d007e005801d089a1f0c08181310a8e044c31e400f825e002c15680270d56003c4bc875c801f0e4409788f30f82090428c800b090e060c355875d10621f3c08985c32abe003c00f8f28825f52ec37b83910eba060c3b040f99bde03e41c18c5481f303e473485c91a6e0f4c00e8b63025e395c143814d1b720b540a489f1026905365b1931b0a6e070c72e412f839e2d8c1568e5d2e264a4c44a8853107a214442285ff029603e4734844d090e0bf4005856d0b9234dc1e98be3057e35e407888f31cce5cac47c8117015a053471e8ecd19ee0f1c0978f3f154d053607c8e69089a121c17e800b01e2172469b8b630ae2151c16a877d08122a9c67b40f996c60f5c3f88e67092a33dc1d7849d18aa18140a68e57055a23cc07c8e5d1af22f8c0a5971306ce5ca408f8f1d10a218cc2eb856d108a16842ee414d8fe2399c24a8cf707ae2d8c0e78be30ba605347e280b51af255c471e414d8fe2399c24e8c5507ae2d8c1ef95db030a240c1ab836b05aa210c72e8d79196a4a4c18582192c761eb4a834135839e2f8a094c129026a439422190e8826b112422a90e282533f7c7ee843d1fb5044e27784eb0b2502ae21f8c3c80df13c435b40618b260082013c1a5070601bc28c800b004e018412c80ab06de5c941118068815701bc0058055048201841ba808b04b2009c28c8383034a011c0558069028a052c066c44102b902ae03785192e49018603785192e4a02ac013806f0016090402384b50e22018402a809312e2094408180cd01870a4c06140cd839e0e0c0d28a6f026a022c1a8814500ee1e440ae84c7022502ae013806f001601541208519034a011c25a91a3019a460404782570206040400180ab15ba022c0948cf1067e0dda094c1d113c90336037800b0a32073c030892d294e24aca868c188157002c120808f04a2095c0818101026202bc066848d062a02ac3be86cd1525033624385170a3a09ccb8293a903b9009e037800b00aa090428c81cf0706011c25a937f05d2059c0458027019a0b7431a8e1d26c614744868c18819b011c25a806f0a32002c9bf805504820e0c0b3808b004e1a14066804f01a30b348d681a907d5033602384b500de1464005937f00aa09041c181670116009c24381a5009e023c8d682510206061c0ef829305a61eac094834d0ee60f940e7838303560ddc03b85fb02260dfc5e5407786ce28d2013c38302ce073c0d2836f04b2095412782dd0076009c2fd80cd07920a3a013c1450356073c13b802700ee033470a815d1796175447497291ac9033651a811f0add01de147848f21fa3f9c88080cd224901be03b806f01a20c1c2c64073890e0d24290406f8ac6183403b806f2346121c17e85b300421ad400e81a50d0a01cc1b182cd056a056c0fe839727ea0d3a039c06f00ee008435a801d090e0bf4023913d028a01cc234817903fa0c340f1407389124e842c6406f80ee121c17e85f10b6e16d401086b5003a073c1c181a5008e12d40a082e902ce3a8416680d1022e18d470e9363020a01ccb8d83c100de03b4a4a83cf029a0cb489e903d23a612c4864414da27a073c1c1836b187a2f2cb958e1481a3) (q (ReplayFast.packedGroup 6 0x4c411b837906f600a438f822d000204c431f86390e660fbc29f402980021d943d1847705e1006611680010c620aba000c029001a000405e400d80520004006853e802339cc3ca89f11c1d0036116800d009200a4000804e801b0044116800b0ada00a400084850d7e1324006837b06ae0de407581c500761924516803f01ee0f6436a866327c64c3c040870109160f9c17880050c0e4f5c03e8e730f2a006409081cb222502069a28241039a170c31e81c1151d00ee11686bf001a0dec1bc8029067603cc676833528b2252c939803b0a6e0a6201dc7eb05e10046064822d00221afc08d867900761c0c05f800c807708b4485866700221afc1dc811b0cf208040148105070600fc11240118236199c0f0869b045a002c2b68029000203e4024803b03ba112c35d94350d7a03bc48586fb0dee14ac28f8f3d01fa19bc07987630a4a07fc10093890b7211fc2e680110ad605040c08081020a019c1c180cf2be60a6c18d8a590f3e0d5c4948189031a21b441c883f252621bc121820f01ba02aa08dc6d5019308b417540bf850a25dc178408d91862dd203ec73f017a14fc08d822d0d7e032403e808d1d96228c998869528b219bc05f90130412402205fc231236602fc771411b845a516c99b901b2376199c118811a81ef49cc00080290a7e03ac01f83d9045a00341bd8379157e070a075c5c103d6182201fc22d001a0de41f28029000202f429f864906f60b3413e8485253603ac25292e7145a073c2d880c501fe0aec305826d0b7a08e414c86650c32188c2f4833d02723fcc08380c903a60234765803f1146229c40088d101ae134a075c22d001a0dec1bc83e500521924166929b000202f4264853f06ae09f4331945b27c60d540a0856d045a07142d882e920fe28b400c874b00fb282406440199ce61e544bf8d06801b065c07b80290002121400681c70032087c29f83b9005a03ac11d8b7500fa06aa0e3c0290002121429f822d03de20b41dc802d1fb208ec8ea91d323a219140e340eb845a0ee4a2c8a91005a08ecb1e91d480330f9411b81e314b20ae4333868701d50036014800d207a07dc0cb8001090a00641058235017d00668e980570355003607b8029000209f411681c919da198cac88019001a080c19291d506e202f20d5d1d303564752101c2cd2c625bc41e1813883ef00a4000822d277e4cdc29f41978052000411681f70406082c1158197277e4cdcb214197845a07dc1928029000203dc105822b03de20b468a83e505560b3410e819707520f14348847128b64be40e2836b2b763852115d01d202a12bc809420b96c60dac6f7420394a22dd20fbc029201d07be1168237292e078a07bc22d06c600a400081ef23ba403c8e980f723a907be014800104fa08b423781c928b64cdc01e973f0cca199c9df97052c624ea40f19641056658620e4c029000214fa0d5c3dd23b903de02b848507b900a61c18029045a12140d581ed03de1cfc02481010ebe0df410381c929724ce407b800282fb55c42ca86f702f907be11681ab03da00040f781f708d907e61df8e1083ef07e4014822d038a07bc03d81030a4a5a240fb41f9805208b40e281ab03de01ec000804d0a6e1ce40fbc15b001615b47398795111a22941d88e0e83df08b400486be835706ac22f40498d521abc02441ab835608b4235800b0d7e3d2c601844b01f200a40e780152bfe15b428f807b0002040c80c84a50a4a43cc03386630dce16e46899435030215ac0a081ef06ae0c5419241ef831220e494981ef18b6191c22d8b8e83df23a44b641ab8002117c2648042831b39e44528bf8822b07340fd40bfa36612bc8de4063984219ca026c1c506c60de40b380be805308b4031800100520134236836306f213242d881671102071405fc103020208540fa853280c708b40268091032e02fc063809507ca0b4c031820d2e6d019e1de8ba71c29018e18d804d000200a423684c9053612140339339016603dc0388ecb11461cec3a991f500c646e2033c103043e0f9405f804d000200a425285250f5e2a342dc8a6300ce0a2c2ed92e880cf071406382d30b6211b4264822d001650ac971811505424ea403382b3000606344e6836b047a38045548c3c831b08b4446805080cf0f94acb404d8002010c014c04d0052040415d89590d160f9415e4029929a263c14c4001845a019c014818d0356000429285b303de156c34b846729e907be0338029088a119c264839c83571a24a2c84a4831b00a4033818d08ca11120c6c067005212943d78429047e14942d984670ab5044697880f78c9e01c68f48233236100a603380010052040c03884c9280a53d2038c029035501260e680488053019c34481cd045a00a4024c30125121b9c35c402988ca198c2c44001845a019c0fc8071000208b4316842d00921a9434780291d8e5ac43af8477068500a6116890b0a4a11fc2dc86d50cf20dec1bc81f7214a0cdc9c6802880931a9425286091aee01240c6847f0406080401482f31ec2045419b8378800308b4033811103f201c400083010cd612943048ccf0b8206ac26492d7041603dc12e878e81ef19ac2528049003249cc0f780f70cda08b466787d30c360d5c264856d06fa071431181e50f2a39cc67281212e8a1c1c0a589b7115d082e033822d03f201c408883010cd6129493981ab0992) (ReplayFast.packedGroup 6 0x714178862f039e076404683830102188a046ce01136e3a12040c907029617fc70a896f077e0f3c09987910bb501160e2800d0f9200140228081078a11dc3b981cf0706029c2f1833f016a37dc0468e00816b30b41b08dc3177a16146de40a786ae115c19080bb014e0fd405a87951d32061473940b58fea22fc0678e7a810300343e481c5110e02046fb8e01011a385c23a8457030a2a2a046c00519c6073c1c182268103221c00289d906ce1fd46be8cd11b1a073c1c185290b0a307a022c005038a0d8c192888d0c2e0f1423b85e30f021dec0a680010e1212a4363815a801b147c0758045038a0204560800505fa07ec0468325111a11dc0a685770ef60dac0068558811b0d5c0e780eb008a0714040800515820e0c22b80bb03f602d40538367011a2fec73d8d8d1d32048423b8781157a013c4c0874f05bd023602281c506ae147c0e780eb01020014560838308ae02ec0538367016a07ec17e87f517ea02347398d892bb611dc421878125262af4027963b1302153c3a78175058d029e70b8bcb1bee338c05383bb2b9e034cb2f40bb867e1a641b081491c2e2f2c6fb832f2c7502d608083570706115c00281cf014e28ec1c18457000a02d474c8d4d1a0e006c73140b58a261fd468596071cd1029e70b8bcb1bee383c6718a9b10864a4cb1d81412c1e183c6924081808a03ac178404581d6020407e84c9008a03740d284950e7e073c07c80a70616185c36a80bb179637dc6f08089024211ec4d080b5033d02ee07c835706d602ec5ce8cb9195631e41b9812108f6101c0cf40bb8c6e18b431c86ab0176023c3778042814f03e4075808101fa132402280dd034a125439f81cf0216047c1b38d7d1ae6101c053411f82762f2c6fb8de10112142420380b520d1042eb8d81030da64bec02740ddaae24064a5d86f7064a520c06e404581fa1324040838301d6073c29583570302042c022807707e60dac3b482cd227a110407c811f10a22114aed856e823f3a3c3019577074501161c1851f039e385c5e58df7187a38541f1860502422c04b9588430282011427787a5070101169498001227a103402280aa8217073c075818101fa13242b68017021644f41b58bcb1bee38544d085d302422c04424884711822364285850f0b461f2c24b811b898203e2085c01706ae02040e780eb030203f4264856d02162f2c6fb8e151342174c0908b01108e2364285850f0b461dcc53287cb059a067c48d80b519c5042e00b80eb01fa13242958769080e0f248f240fd870603ac28f80210ab6076c01f81a501fa0dac07b913c81fb064428f855b03b6005c0e78e17179637dc5118e1507c618140908b0106125cac421884d0282051c0a192931276157498c80f90f22035c6ef87df09c21c7438c84b302b24932040c3630102132407bc09911c102061c18a6f01d6029407e83630a3e073c07b87c115820c2c31b86ab0ebe1b4c4fa868f2bfe56dc04081b481ef03ac0e780f681fb29bc07581cf070655c407bc0f31c2e2f2c6ce8df7187a1b1470a40f394da0d8432b40eba636147c0e780eb0042156c2c7801d034a18ec1c180f681d74c6c1ab8a6f06c6147c26480eb0fc60f2ca5580f3026a03f430b82ed215e288402140fd838a4c6c0e7863b01ef0d8407782d481e7147c3f1871129560f2c98d8a6f039e12f407c80ef07ea03cc0d28f4b05a103ce61683611a322ef40928dbc81df2f2c6ce8b431bee30f44da8e1481d7132498d835714de0d8c28f81cf0f4e1e842a6838301de172425e80f300aa2a4c7b780eb0e4a0f1c3b784d125d60a740828c032e0903ce2e4931b251a1d848578a1a81df04d402140eb8f42286c392812c81bb1294076821101fe09b2067c8e31451032600e858f0b2623cc1d38a6e817f1ad4354830b064902ae1d18d24814b0694154892f16e902060b8826a80d3105c027803b8202105c02180610042040c005825100d200ec07c40698eaa1294013403b88320aec01d89ff1a8500ee21e84af0962439a00fc03f0e7e00ec226801d03ba0184078808101b217d4045816715ca30b411180690202040c00f82210a6501a601d801d0102113401f81dd01b2022c572822302ce17d40344081807e00ec1d88081003a510403e87550085020603e86d5013e069400e81dd01e209c4030844d033615b43af85ed157e4bac02a962f0f6a0f6c1ca838b072e0ca408985830eca11e400b85270bae045c0d08849108e230441e80812546246c0568357033e126c22a818a8103045c1ba8a6f052e062c21b807b052101f600e80610eba009c3b0403b98de10fc01d8c6c807f008400e8c3d18de1fc463681cf171a00ee0e78383092a00ec5728c0f18b60ab44798c1f06ce047c01f856d0a3204bc62885d71faa17ac60b807b001e254c052810a807f2b944798c1f06ce0ab424a8c0f0be600842d9803f18a2055c7ea8c09182e1ad40958fb4807f1bdc9f3403b87062b940c787bf0ba60484aed8843108e236401d81db18c203e4573955b08f61dcc80c8c5080770e0c57295db108e2364090856d0076307cab8847718a21dcc514850f18c21844203403b95ca576c422889707ae179a014d6dd1c2e22d461e4019845a00040988631003214fc14482ae803308b40008131046e0dec1bc801927da00a4178877b08ed00a6226897a80330064264822d0002)))) (q (q (ReplayFast.packedGroup 6 0xbfc05a801d1f8e0de453f816080e71d7c0654059a10a130c845906700b2135484a40378042026408181010006016c05d80410ea611a40e7838300e600b401b875f0576032c05f905d210208cc50e40cb857646c48658d3523d900de01080990206000c02d80bb039e01cc016865500821d4c234804505fe07ec1568ac102764f5400b82db0196124401b91b100e24bfc33b81a88197421484590810546424a01bc491006e01c40f440bba87602ea02dc0410ea6040c00680cb2105010600691d50006010405d805b236901ce5b8830303fa04ea02dc0410042000c23480a70206073c04c867700b647948fd908900724f540fe9203027615a4181933880b745248fd81732215010601080030202040c0e78383012a04f402090cf236a075402d91e523f642248858653114200e404e850311461184400852b020e0ac202cc55f27b1000e010800308d900d63a98920801305a417e40038202008404a80990012033c01a80590922005c56091b7000a011c0fd82010006193c765874b114e47e486b88d10962134a02cc035019e008400481010206073c1c18099001a01cc02c80c9210501ce039905f095e418c0238017096a123c8304073896212cc8568047002e12d424790aa80b3069400680f900b21d2c4f690910cc6011ca17405981f237b45f08c530806396a01ac10323ce016401a908480b300348e840358042026406480cf001204040e78383012a02442b1803528f604f40018073020e432c02c80d080e704e4039813680b3017402c916481a3027401b81d3101e22e48f1816b0962108201ac0c9034a0e0c01a910702e6451201ac16502ce4c4c19e8107219602748f19107236247bc02e84b1006a0754296894904a5033e8f280cf02064222067c101219e008404c80950072034406791f081a3073c2b18021001a14ac0fd82ad0b760e940648ac1263e48bc7b7911b246e140c32e8460819f00348ea802101320de401080990122040c080800901a2027401c8ce9019e037475f959128560cd4001810d0a6e074c06f80470289037e02e8281018e041c401882f1162039c21284b70cfe4a0206ec09d007206948da805d0d0602a48a440d1853656444ff80471ad65b3400b40cf8636017408081cf0706008404a8091027a05949898337067a041c2ed80d11162035421180cf053627fc070803f0e710356341867f23990346963880303aa18a48e391030a06104a067c8671162083c21291c70a5a4732064c02103f605541bc40bf82b613fa05dd42b0aba501205ac68f25ae4b7425340a7838a0694022875e8117061c00040899e06372a03bc22d000218c435e4069896603e2009c05d0025011608a82e105fe11b2013c5190ac64b62009c4b10e8100361ab800d090e0ab40098027089a0bf40058519026a010c4968261011e1be2013c013038a00340e78383055a115c17888f3000a221c1908027008a0d9c47d40458aa217fc0a581cf0706385c5e5835f1aca0f8c4299729102616642298538804f121c28c82fd12220d9c5e5835f00520edc42888452395004e00681cf090e0e0c1568027064a002c47980210ac60bf401f801d0b6a16dc2f880f90302051489e814b06d6385470b8bcb06be0f8c1df85d92e56214408b884512664b6429188f9002e00a43b9847b00261f340558493037d009e0068383055a011403480210ada022403b802703020514079822305b2137c1af40278b9203c4006835700ee29bc1c182ad02ce011403485110086022c38880270d9e0b44111914681170ab401082410bda4bac3da839507161df4188891b1806013a03bc00d008a008412082ad00ee022c2fa8055008501de18d8089001a0114010856d055a01a40e783830302051406f80a7016a01dc1fa83f306ce110436781910bfe052cb89885110a6215c42288130a7a14e43c8859909ca139c52496e1015602ec6858bfb2e3e099c05683890a8e075c33789250f3902ee3f887dd1a123c2407c40b581be0c6c1168e151c2e30f45e5835f0bb217f40c8814b07c60efc42988572e565ca44098117023235941b6853d148622243c8879319c6075c524838904ce02aa053c00d055a02240a28181008a073c1c18017014e02ac05a8e151c2e30f45e580290baa17f41f0814b1e9a5cac17a8d64816b0034156808906ae05140c08045004215b403483830882052cb898853102614f43c880b5072624b4130937f06a102d61ab8089030200341568145070611040a58077008a0084021827b009e1aac70e80d0805330f40a58028814f005c034895301f213048f8408986ae003402280210e7e073c1c182ad09ee125447980c914de04bc0d280a7016a181c0d68089071e0e440af818313c502d6022802111e612540e7800f070d02261ab8607035a0e2c36a8088814f0d5c0228021025e0ab406488f3092a1cfc0e7838309ee086410880a70ebe1d7438286d50dca09fc1a3808981120d9c2948d73080a4aec68740899446385c0448c3d1bc22f2c69280d51ac9029e15680271f8d011628c80f6801b0d5c006804500c2029c05f875f016a189c04c84dd047e1a44185813e816b0d5c03080bf0ebe127424a8363064a0b340e7830b078a1a3434882ef0d420d42053c045001a018400e835703020514093913d06d637dc70a801d1c2e0e0c0e78c3d07fa2f2a022c00d008a) (q (ReplayFast.packedGroup 6 0x15ec7b240238006013a00ac0ff001f00840018241070604140068015157e17b464f800f004601840b38079052208840604023804217b464f8003048209c47c885450f4225cc09683fb0a7d003e01085ed0006327c97287c3048209c400785450b8614fc547875d0269003e01085ed0006073c64f8241157e0184b17906d0a7e04d40078a3c802b005407c8e691bde1fd4731401b829a330200ac01507060aec0118457007205346618c81003631da01cc2bb00460bc4001838308ae00ec5038021048209c408280390daa297c37586fd013e170c089806f06020304027842f0e9e10cc12f88f30f6d00e60018105057600ec0628617035a555412f874f007100ee00180350e9e29ac01cc6d1025203846a640358042053c3694023802a0084001824104e2073c1c181050ebe1d7436a866314be027c01186ab0836170c08987af10625c6c24c804e804744f437b8040802b000c00a875f034e013a00ac021045a002c0068003039e0e0c15d82f10d7e03ec369400380f60034001856d002600d4011869b00722b04002849d236e300c01d81ed0016005435e866f0c721a143458f91039e040c0808279057657fc37b80f9034a01040218cf1008a0b243909333110a0fdc44a889b11324a4c437883d048a06240c5805f04c6180c27181bd01ae02a2022cddb0b2e2f02021c003002600e40028035093a00ec0118ac1236e1af4342868b03da3e440e781010c72002c13c86f701f201040d282bb020650d400684c113fe010c6648d1f0b2e2ea2021c2c9008614d44fe40439a7a191c5d74041857606ec26089ff190500ee0118039000a300c01a800d04b2040c08080410eaa010a01cc023001a00ec081803904b2095c020c4a5018500e6011803500761d743428039002644f403b80170236004c01a802300761d743428003007244f403b801702061af493f86670016073c00a95ff03da14ac02089e5049a2e94090876919b500ee01a80230eaa00ec0e782ad0cc61b5401c804100260404022913d0d7a18e434580f900020aec00b84c113fe0e8c5d48e150e4e347a022c101006a008c3aa800d04b2010e21a80f9008648940ca9234808707c40db922a8077008c01a8013000600340ee9181007609648e94039804600d4009844d0086198c3aa803925d617b41c58397286a095c02281af02fd011601180430cc6000c01a87550bda1b5404f81b2808700d41c181cf0082008c009800d0eba1a14392843501f25cdc00b807d09820ab498d81d1002a0de49c186bd2bfe48dc0f992332c6205b2020c1a50302040c2528039804600d408084350026000c00686630eaa1b9c68981dd00760964915922500d24362011c0130086004c0118034806f01340a58144806b004c01a822d03da073c00186bf00160714006807b006e0bc4020931b042900de0098003140e00d411686bf03da147c5608103006e01ac1238543013602bc0038640806f00d411680130d7e010a01ac1c50026000c2b6800d00f600e401a813505e2001401b81cf008900de0098003006a04d4178838308ae00e42b6800d055a23cc0e785ca806b00d4047803700720714001856d001a01ec0e78041000a01160228e72808315b43768e7300822292022c045059222945fa404597923d546704041876207e201cc013006a00e40ad9433008500de00980368073023c049800d20ee0fb41f891d4806f1be40214035802607b435f8cc1042a4c6c0a640138206004c00184670a32132423580950122026400680af006e1cfc00e8761020200d4292817d040e11fc89e81812a6a031c00082d700a6014201ac383000611ac01b87610ebe007439f80350992025404c8017000a54d402080b306161a440958111037500de001803502020e0c0e2801308ce1464264856d001a01ec01b875323ca422486791f10ca600e404e867500ba104445188a7266220ac21280b9016e0eec4528c5b137237da020c1a50a3202642b6807b06f6028c6c48e730246079a01ac099001a243c1bd82db000611ac022928d0ebe007439f800d121e010424281a5012202bc00984670992025404c810106f20b3402987c1000a11dc1e28481045254d4183866f005a00d432a93330829014e1bc913d028a01340a5805306720cdc106803480a711cc8a4404d8706033201ac02d21864ce41198035236501160068003121e01042428091015e004c23384c908d602643dc8053008a0dec1c18101009a016438582f12276524c4bb8285005a4ce41a9807080b3000c04c837b039e014c0d2851908d6003400283c509021b2c363833102b6179470740458026000c2339087211200d4080905c8083004c001846b03ca5b340209085091e423a020c4ff092647aa01bc0111ce61e5410d88ae8027000c23591fd000611ac0818467211a47a48fa80410072004c08090d2802712c400984d30c4a1a8a001c00d0042026404a81030202000c2348037008a273484f9231243a437c24880390c9e136c8ce88cf258e20a420894892b49011601b8021000611a4048810102060e0c04c80bb21a60104022875f02b60aec7268a1d022a022a022c469008a0bfc3088016808347f4846849123d100de01080990122025408181010006016c05d80410ea60e0c23480a7006e016427f8073008a479c8838173228a3a8417e8ac1002e124c8f585ab0d1e) (ReplayFast.packedGroup 6 0x2639f81cd000200b428c8008805b1cfc283401980321fec000873f039a07ec01688f31cd500b60e6800103f6000c00a8e6d0a3207f4013827d14620b843be830d060e5014015c51504b6588200cc0190047000428c81cd039e000c0fd8027052e55a200cc1cd000207ec7354015800216242648519006239ac00085890a320e0c0188c5b002a008c264803d0c2e00ac016802f00361fec0188001004616240018019007a185c28c8cfb0b1632ea018c0150046162400084c90a3200f430b802b005a00bc1d883832b9e210c94980312e26188a018c7fb1d0900be1d8838318ce39ccae7884325265c4c223402d8b12000401e8617005614642648023002a0e0c86082f10c4602346fb858519c500ae0e78bcb004616240e78001007a185c2ba40259c0a0b9457e4023839e00040118519094a5cdc30d802505c21ad4024877d0eca259414b83f92ad1008e0009273004655c401e85f2804700042528103015a03e4860801d0e7e005424281cf00ce00842c4875d0ec20df4a928685056e4e8c006804d028a00dc89e859b15fa008c76b8851108a23e473c40238002001c26d88cf258e12c40119043200e020c8174023800201fc20791e28043045400040158b1200040e2801d014a00f2008c08903ea0042007c57323f60e0c0e7800f002a4434090801b170e13145c4401b875e00344dc4015801e073c1c1857309ee14acb2093632296052c00684f7039e09dc26883830e7e475ca5289c10e16163c22b400f839e0e0c2b984f70e7e0ebc2958001001e059c174931f221a04840918003202e40c40bd89b917020dbc00c8c08801f000400780130339003e0008013039e13dcb20852b2ad20002003c00700064052003c07b017a0e0c00d8015001e001c8f88021005600b48a4837906360dec03d93db066e14dc0188033004628b47b4802e8047015c0118000806721e40198f93005d00c61bd80011e9200bc516814d227a3304354830a805f3d84973402d804200042648057045a095443c8087103a1cec998914927b6059c29b80d506360dbc9d7803d05ee03fc22e402b800e003c015801a80430084015d3132291008600084c9005601ec0828021003a1ad435486af06f60c2c166913d1ed228b4182914927b60ba403683371562102c83f40218002132401585190ada0d5c01080108057059c8a44021a29201ec138800109924f6c174853705e200148db802b029a008412a8878805708b41008a2c80430c6c02b8001010e207439d93af2369006e03d853e802b003c03d853f0002071400e86b5014a0dea007c00d23a9001e007800702ea4752003c0070002071400e81a5002a1bdc0c040158002071400e807b014a00ba007c07b0002005401081c5034a007400d802d001e2bdc1be9329014a081200dd1f100ae00840d28485000200c400d80848043050403d802b000100560a091f100ae01ec000801523160084015ca0b264e132428c8383039e43c409d83070c0e00dc00e862302960232011d49b275d00860158001034a0214242801b903e036c8f240158002012c29f932704aa0714050801d0149003e11681c5034a14fc7a5907e800f01ec05e40018006073c011800100420e0c00a800700361d3c01a800f0a9a058c79e40358046006c34484310042146c011801b26fe00540038017034a4bec196964109824c9a00dc007034a005401082710046006c178804d03261d7c3b081050d1e1b54b88809f01ca052c0a2851b12a2008c010971101ca06943e281091d6a2554268816e8037008400685a7000e008c007854d1e7a4c6c1e592d30492077a007c0210bea008a003c0150042008c003801b0bea003a00dd7250045003e011807505e1001e00a802104e2008c01d800d000e169c00782f103261d7c3b081050d1e1b5424f809f0c01003e01080230a9a150c1388001007617b429b85db0d1e0dd41cc87312b020c1407a40078042008c28d801504e20e0c00080550e9e1a247a5831901f24e4c00787110eaa4a2400385c9263628bc1e782d100ce0034077801b18b60f7c5c6401b803633647848d188037180c74a9293112a59aa003c0f90042008c2a7854d0a3614ac1c18001030203b40268a390c0603bc3b480071d3a15fc4d58dd0800f15b43f88007054a2fe200ac02104e2008c000801500364064ab886f701b252ec6bb812f0f1a1d843ae92fb2e4a0ffca78854a803700543e0802104e2000401d801b0d56011c3ae86d50dca20c404f81130b865a0c0108015003600043558105008e1d7436a809f0f8200ec13888310226285200dc1930069005600a802100461d3c000900d2726327c529825f00361edc1ba800b09163b7c18c86070a3655aa00dc30508ed005601080230e9e001400d85930da6153425281512726068c00a401b8042008c3a780050a361b6449684a528820052005c0030209001e3f88dce8003000c02780070042000435f8689294e2b249d140078042000c13880010d7e0774005810500464dfc344854d27464e0c3318667236e001c89e85c9263609bc969837916960d2a003c1a7000300840ee803b04e2000c0cc853f001a150c2d38379263600040c9875f0ec2041434786d512160c2c04f913d012e001caac40018042000c0cc81dd001a169c1bc931b0a7e153400582f10da60bb4000801a8077090401040398ed2))) (q (ReplayFast.packedGroup 6 0xf940958a4f01a61e9426586af05c1002e0008007003a003c00481a5039e0e0c545800d001613240ed82ad03f6385400b85ad0b5e03e423d8011002a227c00988431f024a4c49d81411d1e293c3c88e1701de02ac1f19319253a42f467184b305c5005600582ad1516002414681a48027004400480070002002c26481db002e03e423d800f0c062a2c70a83bf0f7a07ec2e285af0b5a0ab4001800d003a06440e7889f10862134462888f1272005430987cd19c61b54315875d0ec25494009846f0e221aa4357913d263e590420b9493149e12e4968848f1f9e5294910401580160ab427c8df6802700348828001000e002c26481db2a4a1d743888a8b1c2a227c42188c50012005c07c847b001e180c00180c906f2105c2158aa5097e034c082864b19c61b8c88840119516001c000800b0992076c70a83bf03f61714156800d001206940e7813b0e1e0d1453291230a0a33f41bd400b8016385470080050002001c00e8009034a073c1c180288017000c0068a8b0002001c00e800f032200240d287c90bb20efc00b8145006e17fc57e800b07c6291cb958a231bee214442c81170232047428c88451266158c07c88f90a4611ec6ef80ad01621dcc27281050f9a034c36f86d709260d0432f400b8002001c00e8e16800f001c0e78bcb000e073c00888bf0022001c0e78013001615d2009c007039e0004264858f0ae900463ca80078022383c00480111bc2004400a80131bde00240d2800f029614ac0e7895f08f613140038417280a197c069801902a6349c13482bb05ce1c441e78176803313140038417001e0f8c3898176802700542958011089a006c0058e150026007c00c8de6803f0efc00481a5001e052c0068afc8027004400a852b0036002c70a85d9001e17fc00481a50026007c480802119b615cc074401b8022383a00ac011001e00240d28001002a008c00d8ded1bfe180c264858f1c2a00946fa89ab2636366a012c0130029008e00a8011001200046ee84c90b1e005a00dc0150022006c4808ce300431314003841708f6003c4af8603089a001470a80190006008444f88431092231446084bb1efe13d2010c009034a073c0908d1f00ca142200dc0111bdd00560088e0f0012000400d81fb055a17145608e15002a005c00481a5077e573c42689391092230400781910fda1b6cb028df1163a180c27d8dde803700246ee8de91c0a24043f6844f19b900563f68dfa802300443fd800100361324295800f0012069400a858f263617dc31d95db10864a4c9f58e66802b005400d401f8012005a00dc01f00221fd40078009034a0bc474380050036342a00fc011001e00240d281cf089a002c00c80310a0d002e22680090706000456080050b1e1464280800b02ce007c30b84810d8e128200fc003001206940e7813b06ea29bc7c489cd008e0fc2005c003000a113400481cf157e011c29f8295021e002a008c00f07aa00240d28e4d0bae007c0088d892e5239fa00fc00f0012069400a931b0362372a00ac00103f62b041784011801a005400483b1001e06940088e8302962bf43978e76802300240d28383089a0064017858f078a15b42f180108033177400040158fb6003c00481a500020bc4560800503f60c841608216801f003c0ae80150706000401f84c9003d003e00783830c45003e007838318ce057400a83830002184400f400f80120e0c00c8c310e7e0054007862280331cfc00a8009070600344a38c51000a303c36e8384802b073c1c18b8c8027000428c84870bc1003e002835c801300241c18c3d0042003c00480131c2a00640168015004a1f6c3f682f907fa37d200ac013002a073400085190006009c01181fd05fa09f451882e1061a0c1c3be81790055009601680190042003c00480131c2a0efc1c1800d0066009400c80210026003c00481cf01023802019c0091bed00b60048001003a385c000801d003200840078009002638541df85d9002a1b540e7838307c638044b7835f1bee21441ac802c803300245a14013800204540048e0100120e0c61e8019002600246fb80150dee07140a5858f000a1f240078009030a15cc67383bb001a5d1200cc0150dee071400987c9001e00241c180191bee380461e81851c2d006600a86f7038a1bac37e8009070600642fc816700c60004006873d08ca001c3a5914322a20dd43428480801f073c5e58009801200040e780150dee0074007856e805b07f40004009801e00243ca400f8012003c00a86f70026000408a81c50706319c73995db10864a4cb898e7e8033005437b81c500261bf41c18001089a163c2b684c909560042007c00f0302003c0e6800103f600341d8804d028a00dcb898afd10a22114109851908b1003e0e6800103f60024226801d0ab6071428c802e801307340e7838300021cfc0dc8009001e0064016862303f600c6040808c805b003c39f81cf0ae9006600781cf0032003c004800103721cfc0e683832bb6210c94987fb0fea0b0c0fd84ac80331fec4f4400f801207340078001001a07ec00081b9039e0e0c6308bf107aa0f7a007c0150dfa0014004800103721cfc0e783830ae6003400c800f0036090422b8b8d095613f44f840198ae6073c1c18ba5106a303a004c00103720e0c00c8009000a004c62d801b19f1004e00a80010a320b3c54680131461) (q (ReplayFast.packedGroup 3 0x2fec5f88567000a0b244dc40038022003c00583d507623d4c00184870002146417e85f10ac6002c003801d001e00240d292932e263a5474380e31366370c00288f3081a174467f8d8106f61dfc65e4011855a000e007800b000200240d281cf001a000c0088bf9000a184416489b917e100460058003001a003c1ea8009034a00441ef8e788023003c006800b07aa000400481a5000a1844008884325265c4c7238b4919fd00460058009034a576c67c8ecd1c89000e001800f00160f540008007003a00240d281cf0f920ecc2bf87f1058a576c4938145108613240fd929301f24fac747896d0c0637441d181410072) (ReplayFast.packedGroup 0 0x680010016001c00e800f001206940e780110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37731 : (runProg 6 (evenMask 217) (s37731,get4 s37731 0) p37731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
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
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h24 h60 h64 h72 h76 h80 h88 h96 h98 h103 h104 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37731 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,Z6773,(R u1 Z3 1)⟩,⟨Z932,(R (R Z4458 u60 60) u124 124),(R (R (R Z7663 u24 24) u88 88) u104 104),Z932⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5197 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2396 45),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z161,Z3572,(R (R Z6959 u24 24) u88 88),Z161⟩,⟨(R Z1119 u24 24),(R Z4647 u103 103),(R Z7813 u104 104),(R Z1119 u24 24)⟩,⟨(R u109 Z1917 109),Z5336,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2590 49),Z5858,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3760,(R Z7217 u98 98),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1346,(R Z4957 u76 76),Z1346,Z1346⟩,⟨Z2150,Z5499,Z2150,Z2150⟩,⟨Z2779,(R (R Z6186 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z585,Z4126,(R Z7491 u98 98),Z585⟩,⟨(R u29 Z1472 29),Z5060,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2263 u60 60),(R (R Z5640 u60 60) u124 124),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2990,(R (R Z6486 u24 24) u88 88),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3353,(R Z6829 u98 98),(R u65 Z29 65)⟩,⟨Z981,(R Z4540 u96 96),(R Z7694 u98 98),Z981⟩,⟨Z1787,(R Z5247 u96 96),Z1787,Z1787⟩,⟨(R u80 Z2474 80),(R (R Z5758 u60 60) u124 124),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3620,Z6987,(R u65 Z221 65)⟩,⟨(R Z1169 u24 24),(R (R Z4684 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5376,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2651,(R (R Z5907 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨Z472,Z3848,Z7244,Z472⟩,⟨Z1369,(R (R Z4983 u76 76) u103 103),Z1369,Z1369⟩,⟨(R Z2184 u98 98),(R Z5537 u96 96),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2807,Z6251,Z2807,Z2807⟩⟩,⟨⟨(R Z694 u16 16),Z4183,(R Z7524 u98 98),(R Z694 u16 16)⟩,⟨(R u93 Z1495 93),Z5093,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2304 45),(R Z5664 u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3037,(R Z6552 u98 98),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3437,Z6850,(R u65 Z62 65)⟩,⟨Z1009,Z4567,(R (R Z7733 u98 98) u104 104),Z1009⟩,⟨Z1821,(R Z5267 u96 96),Z1821,Z1821⟩,⟨(R u113 Z2516 113),Z5797,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3675,(R Z7085 u98 98),(R u72 Z284 72)⟩,⟨Z1200,Z4731,Z1200,Z1200⟩,⟨Z2031,(R (R Z5412 u60 60) u124 124),Z2031,Z2031⟩,⟨(R Z2680 u124 124),Z6024,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z512,Z3885,Z7323,Z512⟩,⟨Z1401,(R (R Z5008 u76 76) u96 96),Z1401,Z1401⟩,⟨Z2215,Z5573,Z2215,Z2215⟩,⟨Z2841,Z6408,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z755 80),Z4247,(R (R Z7576 u24 24) u88 88),(R u80 Z755 80)⟩,⟨(R u93 Z1531 93),(R Z5139 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2326 109),Z5694,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6608 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,Z6896,(R u1 Z103 1)⟩,⟨(R Z1040 u88 88),Z4608,(R Z7760 u98 98),(R Z1040 u88 88)⟩,⟨Z1837,(R (R Z5300 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z320,Z3719,Z7124,Z320⟩,⟨Z1315,(R (R Z4926 u76 76) u96 96),Z1315,Z1315⟩,⟨(R u45 Z2089 45),(R Z5460 u96 96),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2753,Z6084,Z2753,Z2753⟩⟩,⟨⟨Z558,(R Z4088 u76 76),Z7350,Z558⟩,⟨Z1419,(R (R Z5032 u76 76) u103 103),Z1419,Z1419⟩,⟨Z2236,(R Z5603 u96 96),Z2236,Z2236⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z6454 u24 24) u88 88) u98 98),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z883,Z4363,(R (R Z7641 u24 24) u88 88),Z883⟩,⟨(R u29 Z1568 29),(R Z5168 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2359 109),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3255,Z6748,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3324,(R (R Z6806 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z941,(R Z4470 u96 96),(R (R Z7668 u24 24) u88 88),Z941⟩,⟨Z1729,(R (R Z5205 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u109 Z2411 109),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z165,Z3582,(R (R (R Z6974 u24 24) u88 88) u104 104),Z165⟩,⟨Z1138,Z4659,Z1138,Z1138⟩,⟨Z1928,Z5347,Z1928,Z1928⟩,⟨(R u113 Z2604 113),Z5862,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3764,(R (R Z7229 u24 24) u88 88),(R u1 Z408 1)⟩,⟨Z1350,(R Z4964 u76 76),Z1350,Z1350⟩,⟨Z2157,(R (R Z5506 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2783,(R Z6196 u98 98),Z2783,Z2783⟩⟩,⟨⟨(R Z590 u16 16),(R Z4148 u96 96),(R (R Z7503 u24 24) u88 88),(R Z590 u16 16)⟩,⟨(R u29 Z1483 29),(R Z5065 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2269,(R (R Z5647 u60 60) u124 124),Z2269,Z2269⟩,⟨(R Z2994 u124 124),(R Z6504 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3373,Z6833,(R u65 Z34 65)⟩,⟨Z986,(R (R (R Z4544 u60 60) u96 96) u124 124),Z7699,Z986⟩,⟨Z1799,Z5253,Z1799,Z1799⟩,⟨(R u49 Z2494 49),(R (R Z5771 u60 60) u124 124),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3637,Z7003,(R u65 Z233 65)⟩,⟨Z1186,(R (R Z4698 u60 60) u124 124),Z1186,Z1186⟩,⟨(R Z1975 u98 98),Z5383,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2660,(R (R Z5982 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨Z491,Z3857,(R Z7251 u98 98),Z491⟩,⟨Z1381,(R Z4989 u76 76),Z1381,Z1381⟩,⟨(R Z2188 u98 98),Z5546,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2818,(R Z6264 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u80 Z709 80),Z4198,Z7532,(R u80 Z709 80)⟩,⟨(R u93 Z1499 93),(R Z5104 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2314 109),Z5670,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,(R Z6571 u104 104),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3455,(R Z6856 u104 104),(R u65 Z67 65)⟩,⟨Z1018,(R (R Z4578 u60 60) u124 124),(R Z7738 u98 98),Z1018⟩,⟨Z1825,Z5275,Z1825,Z1825⟩,⟨(R u113 Z2520 113),(R (R Z5808 u60 60) u124 124),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3684,(R (R Z7107 u24 24) u88 88),(R u72 Z288 72)⟩,⟨(R u29 Z1261 29),(R Z4907 u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2036,(R Z5420 u96 96),Z2036,Z2036⟩,⟨(R u113 Z2713 113),Z6046,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z518,(R Z4063 u76 76),(R (R (R Z7335 u24 24) u88 88) u104 104),Z518⟩,⟨Z1406,(R Z5012 u76 76),Z1406,Z1406⟩,⟨Z2220,(R (R Z5578 u60 60) u124 124),Z2220,Z2220⟩,⟨Z2846,(R Z6418 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4274,(R Z7607 u104 104),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1535 93),(R Z5144 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2331 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3158,Z6632,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,(R Z6907 u98 98),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),Z4615,(R Z7772 u104 104),(R u93 Z1070 93)⟩,⟨Z1854,Z5308,Z1854,Z1854⟩,⟨(R u113 Z2553 113),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3729,(R Z7137 u104 104),(R Z324 u8 8)⟩,⟨Z1324,(R Z4936 u76 76),Z1324,Z1324⟩,⟨(R u109 Z2110 109),Z5464,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2764,(R (R Z6122 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R Z562 u76 76),(R Z4095 u76 76),(R Z7355 u98 98),(R Z562 u76 76)⟩,⟨Z1427,(R (R (R Z5039 u60 60) u76 76) u124 124),Z1427,Z1427⟩,⟨Z2240,(R Z5607 u96 96),Z2240,Z2240⟩,⟨(R u113 Z2928 113),(R (R (R Z6462 u24 24) u88 88) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z907,Z4386,(R (R (R Z7646 u24 24) u88 88) u98 98),Z907⟩,⟨(R u93 Z1592 93),Z5174,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2363 109),(R (R Z5726 u96 96) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3261 u128 128),Z6755,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R (R (R Z6819 u24 24) u88 88) u98 98),(R u65 Z21 65)⟩,⟨Z967,(R (R Z4503 u60 60) u124 124),(R (R Z7674 u24 24) u88 88),Z967⟩,⟨Z1735,(R Z5227 u103 103),Z1735,Z1735⟩,⟨(R u109 Z2424 109),(R Z5748 u96 96),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u72 Z174 72),Z3595,(R (R Z6978 u24 24) u88 88),(R u72 Z174 72)⟩,⟨(R Z1143 u88 88),(R (R Z4664 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1937,Z5359,Z1937,Z1937⟩,⟨(R u113 Z2614 113),(R (R Z5866 u60 60) u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3793,(R (R Z7233 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1355,(R (R Z4971 u76 76) u103 103),Z1355,Z1355⟩,⟨Z2161,(R Z5521 u96 96),Z2161,Z2161⟩,⟨Z2787,(R Z6204 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4162,(R (R Z7507 u24 24) u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),Z5072,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5654 u96 96),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2999,(R Z6536 u98 98),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3385,(R (R Z6840 u98 98) u104 104),(R u1 Z38 1)⟩,⟨Z992,(R Z4551 u96 96),(R Z7706 u104 104),Z992⟩,⟨(R Z1812 u103 103),(R Z5259 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2508 113),Z5782,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z256,Z3644,(R Z7012 u104 104),Z256⟩,⟨Z1192,(R (R Z4711 u60 60) u124 124),Z1192,Z1192⟩,⟨Z1984,(R Z5391 u103 103),Z1984,Z1984⟩,⟨Z2667,Z5996,Z2667,Z2667⟩⟩,⟨⟨Z503,Z3873,(R Z7266 u104 104),Z503⟩,⟨Z1388,(R (R Z4994 u76 76) u103 103),Z1388,Z1388⟩,⟨Z2199,(R (R Z5556 u60 60) u124 124),Z2199,Z2199⟩,⟨Z2831,Z6272,Z2831,Z2831⟩⟩,⟨⟨Z724,Z4220,(R (R (R Z7568 u24 24) u88 88) u98 98),Z724⟩,⟨(R u29 Z1503 29),(R Z5116 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2318 109),Z5675,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3047 u124 124),Z6578,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3462,(R Z6861 u104 104),(R u1 Z89 1)⟩,⟨Z1025,Z4587,(R (R Z7743 u98 98) u104 104),Z1025⟩,⟨Z1829,(R (R Z5282 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u49 Z2524 49),(R (R Z5814 u60 60) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z298,Z3691,(R (R Z7111 u24 24) u88 88),Z298⟩,⟨(R u93 Z1287 93),(R Z4911 u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2044,(R (R Z5440 u60 60) u124 124),Z2044,Z2044⟩,⟨(R u113 Z2726 113),Z6058,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z531,(R Z4075 u76 76),(R (R Z7339 u24 24) u88 88),Z531⟩,⟨Z1410,(R Z5016 u76 76),Z1410,Z1410⟩,⟨Z2225,(R (R Z5584 u60 60) u124 124),Z2225,Z2225⟩,⟨(R u64 Z2854 64),Z6432,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R Z4327 u96 96),(R (R (R Z7633 u24 24) u88 88) u98 98),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u29 Z1554 29),Z5148,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2335 45),(R (R Z5706 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3205 u128 128),Z6666,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,Z6921,(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),(R Z4624 u103 103),(R Z7797 u104 104),(R u93 Z1083 93)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5312,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u49 Z2576 49),Z5845,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3735,(R Z7180 u104 104),(R u72 Z331 72)⟩,⟨Z1333,(R Z4943 u76 76),Z1333,Z1333⟩,⟨(R u109 Z2122 109),(R (R Z5478 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2771,Z6136,Z2771,Z2771⟩⟩,⟨⟨Z568,(R Z4108 u76 76),Z7363,Z568⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5047 u76 76),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨Z2244,Z5620,Z2244,Z2244⟩,⟨Z2942,(R (R Z6470 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z922,(R (R Z4412 u60 60) u124 124),(R (R (R Z7652 u24 24) u88 88) u104 104),Z922⟩,⟨(R Z1604 u96 96),(R (R Z5180 u60 60) u124 124),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2382,(R (R Z5731 u96 96) u103 103),Z2382,Z2382⟩,⟨(R u64 Z3268 64),Z6759,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R (R Z6823 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z971,(R Z4527 u96 96),(R (R Z7689 u98 98) u104 104),Z971⟩,⟨Z1770,Z5234,Z1770,Z1770⟩,⟨(R u64 Z2449 64),(R Z5752 u96 96),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R u72 Z186 72),Z3616,Z6983,(R u72 Z186 72)⟩,⟨(R Z1147 u88 88),Z4679,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1946,(R Z5369 u96 96),Z1946,Z1946⟩,⟨Z2626,(R (R Z5870 u60 60) u124 124),Z2626,Z2626⟩⟩,⟨⟨Z460,Z3800,Z7239,Z460⟩,⟨Z1359,(R Z4977 u76 76),Z1359,Z1359⟩,⟨Z2174,(R (R Z5529 u60 60) u124 124),Z2174,Z2174⟩,⟨Z2801,Z6220,Z2801,Z2801⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4176,(R Z7512 u98 98),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),Z5079,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2298 45),(R Z5658 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3018,(R Z6543 u98 98),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3432,(R Z6845 u98 98),(R u1 Z42 1)⟩,⟨Z999,(R Z4557 u103 103),(R Z7710 u104 104),Z999⟩,⟨(R Z1817 u103 103),(R Z5263 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2512 113),(R Z5791 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3651,(R (R Z7056 u24 24) u88 88),(R Z270 u8 8)⟩,⟨(R Z1196 u88 88),(R (R Z4724 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1998,(R (R Z5400 u60 60) u124 124),Z1998,Z1998⟩,⟨(R Z2676 u124 124),Z6008,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z507 u76 76),Z3879,(R (R Z7308 u24 24) u88 88),(R Z507 u76 76)⟩,⟨Z1394,(R (R (R Z5004 u76 76) u96 96) u103 103),Z1394,Z1394⟩,⟨Z2211,Z5568,Z2211,Z2211⟩,⟨(R Z2837 u103 103),(R (R Z6356 u24 24) u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z746 u16 16),Z4240,(R (R Z7572 u24 24) u88 88),(R Z746 u16 16)⟩,⟨(R u29 Z1507 29),Z5125,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2322 109),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3051,Z6594,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3467,Z6869,(R u1 Z99 1)⟩,⟨Z1035,Z4594,(R Z7748 u98 98),Z1035⟩,⟨Z1833,Z5294,Z1833,Z1833⟩,⟨(R u49 Z2528 49),(R Z5823 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z316,Z3710,Z7119,Z316⟩,⟨Z1304,(R Z4919 u76 76),Z1304,Z1304⟩,⟨(R Z2055 u8 8),(R (R Z5451 u60 60) u124 124),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2744,Z6068,Z2744,Z2744⟩⟩,⟨⟨Z554,(R (R Z4080 u76 76) u96 96),(R Z7345 u104 104),Z554⟩,⟨Z1414,(R Z5022 u76 76),Z1414,Z1414⟩,⟨Z2232,(R (R Z5595 u60 60) u124 124),Z2232,Z2232⟩,⟨(R (R Z2888 u88 88) u128 128),Z6444,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4347,(R (R Z7637 u24 24) u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z5156,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2339 45),(R (R Z5717 u96 96) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3209,(R (R Z6736 u24 24) u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z139,Z3542,(R Z6949 u98 98),Z139⟩,⟨Z1101,(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z7801 u104 104),Z1101⟩,⟨Z1871,(R (R Z5324 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2586 49),(R (R Z5850 u60 60) u124 124),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z343,Z3741,(R (R Z7203 u24 24) u88 88),Z343⟩,⟨Z1342,(R Z4952 u76 76),Z1342,Z1342⟩,⟨Z2139,(R (R Z5491 u60 60) u124 124),Z2139,Z2139⟩,⟨Z2775,Z6154,Z2775,Z2775⟩⟩,⟨⟨Z575,(R Z4115 u76 76),(R Z7372 u104 104),Z575⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z5054 u60 60) u76 76) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨Z2253,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2253,Z2253⟩,⟨Z2978,(R (R Z6478 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z927,Z4422,(R (R Z7656 u24 24) u88 88),Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5190 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2386 45),(R Z5736 u96 96),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3278 64),(R Z6769 u98 98),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,Z6774,(R u1 Z4 1)⟩,⟨Z933,(R (R Z4459 u60 60) u124 124),(R (R (R Z7664 u24 24) u88 88) u104 104),Z933⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5198,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2397 45),(R Z5741 u96 96),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z162 u8 8),Z3574,(R (R Z6971 u24 24) u88 88),(R Z162 u8 8)⟩,⟨Z1127,(R Z4648 u103 103),Z7824,Z1127⟩,⟨(R Z1920 u103 103),(R (R Z5337 u60 60) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2591 49),Z5859,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3761,(R Z7219 u104 104),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1347,(R Z4960 u76 76),Z1347,Z1347⟩,⟨Z2151,(R (R Z5500 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2780,(R (R Z6188 u24 24) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R Z586 u16 16),Z4138,Z7495,(R Z586 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5062 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2266 u60 60),Z5643,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z2991,(R (R Z6488 u24 24) u88 88),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3355,Z6830,(R u65 Z30 65)⟩,⟨Z983,(R (R (R Z4541 u60 60) u96 96) u124 124),(R Z7695 u98 98),Z983⟩,⟨Z1788,Z5248,Z1788,Z1788⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z5762 u103 103),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3632,Z6990,(R u65 Z226 65)⟩,⟨(R Z1170 u24 24),Z4687,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5377,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R Z2652 u60 60),Z5960,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z475,Z3850,Z7245,Z475⟩,⟨Z1370,(R Z4984 u76 76),Z1370,Z1370⟩,⟨Z2185,(R Z5538 u96 96),Z2185,Z2185⟩,⟨Z2808,Z6252,Z2808,Z2808⟩⟩,⟨⟨(R Z695 u16 16),Z4187,(R Z7525 u98 98),(R Z695 u16 16)⟩,⟨(R u93 Z1496 93),Z5097,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2306 45),Z5665,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3038,(R Z6556 u98 98),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,Z6851,(R u65 Z63 65)⟩,⟨Z1013,Z4568,(R Z7734 u98 98),Z1013⟩,⟨Z1822,Z5270,Z1822,Z1822⟩,⟨(R u113 Z2517 113),Z5798,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3679,(R (R Z7095 u24 24) u88 88),(R u72 Z285 72)⟩,⟨Z1254,Z4732,Z1254,Z1254⟩,⟨Z2032,Z5414,Z2032,Z2032⟩,⟨Z2681,Z6032,Z2681,Z2681⟩⟩,⟨⟨Z513,(R Z4050 u76 76),(R (R Z7332 u24 24) u88 88),Z513⟩,⟨Z1402,(R (R (R (R Z5009 u60 60) u76 76) u96 96) u124 124),Z1402,Z1402⟩,⟨Z2217,(R (R Z5574 u60 60) u124 124),Z2217,Z2217⟩,⟨(R u64 Z2842 64),(R Z6412 u98 98),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u80 Z756 80),Z4250,(R Z7592 u98 98),(R u80 Z756 80)⟩,⟨(R u93 Z1532 93),(R (R Z5140 u96 96) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2328 109),(R (R Z5695 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6612 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,Z6897,(R u1 Z104 1)⟩,⟨(R Z1041 u88 88),(R (R Z4610 u60 60) u124 124),(R Z7769 u104 104),(R Z1041 u88 88)⟩,⟨Z1838,(R (R Z5304 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2549 113),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3724,(R Z7128 u98 98),(R Z321 u8 8)⟩,⟨Z1316,(R Z4927 u76 76),Z1316,Z1316⟩,⟨(R u45 Z2090 45),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2754,Z6094,Z2754,Z2754⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4091 u76 76) u103 103),Z7351,(R Z559 u76 76)⟩,⟨Z1421,(R (R (R (R Z5033 u60 60) u76 76) u103 103) u124 124),Z1421,Z1421⟩,⟨Z2237,(R Z5604 u96 96),Z2237,Z2237⟩,⟨(R u49 Z2895 49),(R (R (R Z6456 u24 24) u88 88) u98 98),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z894,Z4367,(R (R (R Z7643 u24 24) u88 88) u98 98),Z894⟩,⟨(R u29 Z1569 29),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2360 109),(R Z5723 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3258 u128 128),(R (R Z6752 u24 24) u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,Z6807,(R u1 Z18 1)⟩,⟨Z959,Z4474,(R (R Z7669 u24 24) u88 88),Z959⟩,⟨Z1730,(R Z5211 u96 96),Z1730,Z1730⟩,⟨(R u109 Z2412 109),(R Z5745 u96 96),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z166 u8 8),Z3589,(R (R Z6975 u24 24) u88 88),(R Z166 u8 8)⟩,⟨Z1139,Z4660,Z1139,Z1139⟩,⟨Z1931,(R (R Z5349 u60 60) u124 124),Z1931,Z1931⟩,⟨(R u113 Z2605 113),(R (R Z5863 u60 60) u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3767,(R (R (R Z7230 u24 24) u88 88) u104 104),(R u65 Z434 65)⟩,⟨Z1352,(R Z4967 u76 76),Z1352,Z1352⟩,⟨Z2158,(R (R Z5507 u60 60) u124 124),Z2158,Z2158⟩,⟨Z2784,Z6198,Z2784,Z2784⟩⟩,⟨⟨(R Z591 u16 16),Z4151,(R (R (R Z7504 u24 24) u88 88) u104 104),(R Z591 u16 16)⟩,⟨(R u93 Z1484 93),Z5069,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2270,(R (R Z5650 u60 60) u124 124),Z2270,Z2270⟩,⟨(R Z2995 u124 124),Z6512,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3375,Z6834,Z35⟩,⟨Z988,(R Z4547 u96 96),Z7701,Z988⟩,⟨Z1800,Z5254,Z1800,Z1800⟩,⟨(R u49 Z2505 49),(R (R Z5776 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z244,Z3639,Z7004,Z244⟩,⟨Z1187,(R (R Z4699 u60 60) u124 124),Z1187,Z1187⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z5387 u60 60) u124 124),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2661,(R (R Z5984 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨Z492,Z3861,(R Z7252 u98 98),Z492⟩,⟨Z1383,(R (R Z4991 u76 76) u96 96),Z1383,Z1383⟩,⟨Z2189,(R (R Z5548 u60 60) u124 124),Z2189,Z2189⟩,⟨Z2820,Z6265,Z2820,Z2820⟩⟩,⟨⟨(R u80 Z710 80),Z4199,Z7533,(R u80 Z710 80)⟩,⟨Z1500,Z5111,Z1500,Z1500⟩,⟨(R u109 Z2315 109),Z5671,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3044,(R Z6572 u104 104),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,(R Z6857 u104 104),(R u65 Z69 65)⟩,⟨Z1019,(R (R Z4579 u60 60) u124 124),(R Z7739 u98 98),Z1019⟩,⟨Z1826,Z5279,Z1826,Z1826⟩,⟨(R u113 Z2521 113),Z5809,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3688,(R (R (R Z7108 u24 24) u88 88) u98 98),(R u72 Z289 72)⟩,⟨Z1278,(R Z4908 u76 76),Z1278,Z1278⟩,⟨Z2038,(R (R Z5428 u60 60) u124 124),Z2038,Z2038⟩,⟨(R u113 Z2714 113),Z6050,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z519,(R Z4067 u76 76),(R (R Z7336 u24 24) u88 88),Z519⟩,⟨Z1407,(R (R Z5013 u76 76) u103 103),Z1407,Z1407⟩,⟨Z2222,Z5579,Z2222,Z2222⟩,⟨(R u64 Z2848 64),(R Z6420 u104 104),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4284 u103 103),(R Z7608 u104 104),(R u80 Z807 80)⟩,⟨(R u93 Z1536 93),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2332 45),(R (R Z5702 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3169 64),Z6636,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,(R Z6909 u104 104),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),Z4618,(R Z7773 u104 104),(R u93 Z1076 93)⟩,⟨Z1864,Z5309,Z1864,Z1864⟩,⟨(R u113 Z2555 113),(R (R Z5840 u60 60) u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3730,Z7139,(R Z325 u8 8)⟩,⟨Z1327,(R Z4939 u76 76),Z1327,Z1327⟩,⟨(R u109 Z2115 109),(R (R Z5470 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2768,(R (R Z6124 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R Z563 u76 76),(R Z4096 u76 76),(R Z7356 u98 98),(R Z563 u76 76)⟩,⟨Z1430,(R Z5040 u76 76),Z1430,Z1430⟩,⟨Z2241,Z5608,Z2241,Z2241⟩,⟨(R u113 Z2933 113),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z908,Z4395,(R (R (R Z7647 u24 24) u88 88) u98 98),Z908⟩,⟨(R u93 Z1593 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2364 109),(R (R Z5727 u96 96) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3263,(R Z6756 u104 104),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,(R (R Z6820 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z968,(R (R Z4504 u60 60) u124 124),(R (R Z7679 u24 24) u88 88),Z968⟩,⟨Z1736,Z5230,Z1736,Z1736⟩,⟨(R Z2433 u103 103),(R Z5749 u96 96),(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R u72 Z179 72),Z3613,(R (R Z6979 u24 24) u88 88),(R u72 Z179 72)⟩,⟨(R Z1144 u88 88),Z4667,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1940,(R (R Z5360 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u113 Z2615 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3794,(R (R Z7234 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1356,(R Z4972 u76 76),Z1356,Z1356⟩,⟨Z2162,(R Z5524 u103 103),Z2162,Z2162⟩,⟨Z2795,Z6207,Z2795,Z2795⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4163,(R (R Z7508 u24 24) u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1488 93),Z5075,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z5655 u96 96) u103 103),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3011,(R (R Z6538 u98 98) u104 104),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R Z6841 u98 98),(R u1 Z39 1)⟩,⟨Z993,(R Z4552 u96 96),(R Z7707 u104 104),Z993⟩,⟨(R Z1813 u103 103),(R (R Z5260 u96 96) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2509 113),(R (R Z5783 u60 60) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z265,Z3645,(R Z7014 u104 104),Z265⟩,⟨Z1193,(R (R Z4712 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1987,(R Z5393 u103 103),Z1987,Z1987⟩,⟨Z2670,(R Z5998 u104 104),Z2670,Z2670⟩⟩,⟨⟨Z504,Z3874,(R Z7267 u104 104),Z504⟩,⟨Z1389,(R Z4995 u76 76),Z1389,Z1389⟩,⟨Z2205,(R Z5560 u103 103),Z2205,Z2205⟩,⟨(R Z2834 u103 103),Z6278,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z741,(R Z4223 u103 103),(R (R Z7569 u24 24) u88 88),Z741⟩,⟨(R u29 Z1504 29),Z5118,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2319 109),(R (R Z5677 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3048 u124 124),Z6580,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3463,Z6863,(R u1 Z90 1)⟩,⟨Z1029,Z4588,(R (R Z7744 u98 98) u104 104),Z1029⟩,⟨Z1830,(R Z5288 u103 103),Z1830,Z1830⟩,⟨(R u49 Z2525 49),(R (R Z5815 u60 60) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z300,Z3694,(R (R Z7112 u24 24) u88 88),Z300⟩,⟨(R u93 Z1292 93),(R Z4912 u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2052 u8 8),Z5442,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2731,(R Z6062 u98 98),Z2731,Z2731⟩⟩,⟨⟨Z536,(R (R Z4077 u76 76) u96 96),(R (R Z7341 u24 24) u88 88),Z536⟩,⟨Z1411,(R (R (R Z5018 u60 60) u76 76) u124 124),Z1411,Z1411⟩,⟨Z2229,(R (R Z5585 u60 60) u124 124),Z2229,Z2229⟩,⟨(R u64 Z2857 64),Z6434,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4334,(R (R Z7634 u24 24) u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),(R Z5149 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2336 45),(R (R Z5709 u96 96) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3206 u128 128),Z6676,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,Z6946,(R u65 Z128 65)⟩,⟨(R u93 Z1088 93),(R Z4627 u103 103),(R Z7798 u104 104),(R u93 Z1088 93)⟩,⟨(R Z1868 u98 98),Z5318,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u49 Z2577 49),(R (R Z5847 u60 60) u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3737,Z7181,(R u72 Z332 72)⟩,⟨Z1335,(R Z4946 u76 76),Z1335,Z1335⟩,⟨(R u109 Z2128 109),Z5479,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2772,(R Z6138 u104 104),Z2772,Z2772⟩⟩,⟨⟨Z569,(R (R (R Z4110 u60 60) u76 76) u124 124),Z7364,Z569⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R (R Z5048 u60 60) u76 76) u124 124),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨Z2246,(R (R Z5622 u60 60) u124 124),Z2246,Z2246⟩,⟨Z2946,(R (R Z6472 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z923,Z4415,(R (R Z7653 u24 24) u88 88),Z923⟩,⟨(R u64 Z1613 64),(R (R Z5184 u60 60) u124 124),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u45 Z2383 45),(R Z5733 u96 96),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3272 64),Z6766,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,(R (R Z6824 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z972,(R Z4528 u96 96),(R Z7690 u98 98),Z972⟩,⟨Z1782,(R Z5236 u96 96),Z1782,Z1782⟩,⟨(R u64 Z2452 64),(R Z5753 u103 103),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R Z191 u76 76),Z3617,(R Z6984 u104 104),(R Z191 u76 76)⟩,⟨Z1148,Z4680,Z1148,Z1148⟩,⟨Z1948,(R (R (R Z5370 u60 60) u96 96) u124 124),Z1948,Z1948⟩,⟨Z2628,Z5871,Z2628,Z2628⟩⟩,⟨⟨Z469,Z3823,(R Z7240 u104 104),Z469⟩,⟨Z1360,(R Z4978 u76 76),Z1360,Z1360⟩,⟨Z2175,Z5531,Z2175,Z2175⟩,⟨Z2802,Z6244,Z2802,Z2802⟩⟩,⟨⟨Z671,(R (R Z4178 u60 60) u124 124),Z7513,Z671⟩,⟨(R u93 Z1492 93),Z5081,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2299 45),(R Z5659 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3020 u60 60),(R Z6544 u98 98),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3433,(R Z6846 u98 98),(R u1 Z43 1)⟩,⟨Z1003,(R Z4559 u103 103),Z7713,Z1003⟩,⟨Z1818,(R Z5264 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2513 113),(R Z5792 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3671,Z7057,(R u72 Z275 72)⟩,⟨(R Z1197 u88 88),(R (R Z4726 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1999,Z5401,Z1999,Z1999⟩,⟨Z2677,Z6012,Z2677,Z2677⟩⟩,⟨⟨(R Z508 u76 76),Z3880,(R Z7310 u98 98),(R Z508 u76 76)⟩,⟨Z1395,(R (R Z5005 u76 76) u96 96),Z1395,Z1395⟩,⟨Z2212,(R (R Z5569 u60 60) u124 124),Z2212,Z2212⟩,⟨(R Z2838 u103 103),(R Z6362 u98 98),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4242 u60 60) u124 124),(R (R Z7573 u24 24) u88 88),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),Z5128,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2323 109),(R Z5685 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,Z6596,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3488,Z6887,(R u1 Z100 1)⟩,⟨(R Z1036 u88 88),Z4596,(R Z7749 u98 98),(R Z1036 u88 88)⟩,⟨Z1834,(R (R Z5295 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u49 Z2529 49),(R Z5824 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z317,Z3715,(R Z7120 u104 104),Z317⟩,⟨Z1307,(R Z4921 u76 76),Z1307,Z1307⟩,⟨(R Z2056 u8 8),(R Z5457 u96 96),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2748,(R Z6072 u104 104),Z2748,Z2748⟩⟩,⟨⟨Z555,(R Z4081 u76 76),Z7346,Z555⟩,⟨Z1415,(R Z5023 u76 76),Z1415,Z1415⟩,⟨Z2233,(R (R Z5600 u96 96) u103 103),Z2233,Z2233⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6450 u24 24) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4358 u60 60) u124 124),(R (R Z7638 u24 24) u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),Z5158,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2356 109),(R Z5718 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3211,(R Z6738 u98 98),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3555,Z6952,Z141⟩,⟨Z1114,(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z7803 u104 104),Z1114⟩,⟨(R u45 Z1873 45),Z5330,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2587 49),(R (R Z5851 u60 60) u124 124),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3756,Z7204,(R Z352 u103 103)⟩,⟨Z1343,(R Z4953 u76 76),Z1343,Z1343⟩,⟨Z2144,Z5492,Z2144,Z2144⟩,⟨Z2776,Z6156,Z2776,Z2776⟩⟩,⟨⟨Z579,(R Z4119 u76 76),(R Z7373 u104 104),Z579⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z5055 u60 60) u76 76) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨Z2255,Z5632,Z2255,Z2255⟩,⟨Z2979,(R (R Z6480 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z929,(R Z4426 u96 96),(R (R (R Z7660 u24 24) u88 88) u104 104),Z929⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5191 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2393 45),(R Z5737 u96 96),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3279 64),Z6770,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3320,(R (R Z6794 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z934,Z4463,(R (R (R Z7665 u24 24) u88 88) u104 104),Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5199,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2398 45),(R Z5742 u96 96),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z163 u8 8),Z3575,(R (R (R Z6972 u24 24) u88 88) u98 98),(R Z163 u8 8)⟩,⟨Z1128,Z4651,Z7838,Z1128⟩,⟨Z1924,Z5343,Z1924,Z1924⟩,⟨(R u113 Z2602 113),(R (R Z5860 u60 60) u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3762,(R (R Z7227 u24 24) u88 88),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1348,(R Z4961 u76 76),Z1348,Z1348⟩,⟨Z2152,Z5501,Z2152,Z2152⟩,⟨Z2781,Z6191,Z2781,Z2781⟩⟩,⟨⟨(R Z587 u16 16),(R Z4146 u96 96),(R (R Z7501 u24 24) u88 88),(R Z587 u16 16)⟩,⟨(R u29 Z1474 29),Z5063,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2267 u60 60),(R (R Z5644 u60 60) u124 124),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z2992,(R Z6496 u98 98),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3357,(R Z6831 u104 104),(R u65 Z31 65)⟩,⟨Z984,(R (R (R Z4542 u60 60) u96 96) u124 124),(R Z7697 u104 104),Z984⟩,⟨Z1789,Z5249,Z1789,Z1789⟩,⟨(R u49 Z2490 49),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3633,(R Z6994 u98 98),(R u65 Z227 65)⟩,⟨(R Z1172 u24 24),Z4691,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5379 u60 60) u124 124),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R Z2653 u60 60),Z5968,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z478,Z3852,(R Z7248 u98 98),Z478⟩,⟨Z1374,(R Z4986 u76 76),Z1374,Z1374⟩,⟨(R Z2186 u98 98),(R (R (R Z5539 u60 60) u96 96) u124 124),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2815,(R Z6256 u98 98),Z2815,Z2815⟩⟩,⟨⟨Z696,Z4188,(R Z7526 u98 98),Z696⟩,⟨(R u93 Z1497 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2312 45),Z5667,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3041,(R Z6564 u98 98),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,Z6853,(R u65 Z64 65)⟩,⟨(R Z1014 u24 24),Z4575,(R Z7735 u98 98),(R Z1014 u24 24)⟩,⟨Z1823,Z5272,Z1823,Z1823⟩,⟨(R u113 Z2518 113),(R (R Z5799 u60 60) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3680,(R Z7099 u104 104),(R u72 Z286 72)⟩,⟨(R u29 Z1255 29),(R Z4904 u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2033,(R (R Z5415 u60 60) u124 124),Z2033,Z2033⟩,⟨(R u49 Z2682 49),Z6034,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z515,(R Z4051 u76 76),(R (R (R Z7333 u24 24) u88 88) u98 98),Z515⟩,⟨Z1403,(R (R Z5010 u76 76) u96 96),Z1403,Z1403⟩,⟨Z2218,Z5576,Z2218,Z2218⟩,⟨Z2843,Z6414,Z2843,Z2843⟩⟩,⟨⟨(R u80 Z757 80),Z4251,(R Z7595 u98 98),(R u80 Z757 80)⟩,⟨(R u93 Z1533 93),(R Z5141 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2329,Z5697,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6614 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,Z6903,(R u65 Z115 65)⟩,⟨Z1042,(R (R Z4611 u60 60) u124 124),(R Z7770 u104 104),Z1042⟩,⟨Z1852,Z5306,Z1852,Z1852⟩,⟨(R u113 Z2550 113),(R Z5833 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3725,(R (R Z7129 u98 98) u104 104),(R Z322 u8 8)⟩,⟨Z1321,(R (R (R Z4934 u60 60) u76 76) u124 124),Z1321,Z1321⟩,⟨(R u45 Z2095 45),(R Z5462 u96 96),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2762,Z6102,Z2762,Z2762⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4092 u76 76) u103 103),(R Z7353 u98 98),(R Z560 u76 76)⟩,⟨Z1424,(R (R Z5034 u76 76) u103 103),Z1424,Z1424⟩,⟨Z2238,(R (R (R Z5605 u60 60) u96 96) u124 124),Z2238,Z2238⟩,⟨(R u113 Z2921 113),(R (R Z6458 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z900,(R Z4378 u96 96),(R (R (R (R Z7644 u24 24) u88 88) u98 98) u104 104),Z900⟩,⟨(R u93 Z1590 93),Z5172,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2361 109),(R Z5724 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3259 u128 128),Z6753,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,Z6809,(R u65 Z19 65)⟩,⟨Z960,Z4476,(R (R Z7670 u24 24) u88 88),Z960⟩,⟨Z1733,Z5213,Z1733,Z1733⟩,⟨(R u109 Z2420 109),(R Z5746 u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z167 u8 8),Z3591,(R (R Z6976 u24 24) u88 88),(R Z167 u8 8)⟩,⟨Z1140,(R (R Z4662 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1935,Z5357,Z1935,Z1935⟩,⟨(R u113 Z2612 113),Z5864,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3773,(R (R Z7231 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1353,(R (R Z4968 u76 76) u96 96),Z1353,Z1353⟩,⟨Z2159,Z5516,Z2159,Z2159⟩,⟨Z2785,Z6200,Z2785,Z2785⟩⟩,⟨⟨Z618,Z4156,(R (R Z7505 u24 24) u88 88),Z618⟩,⟨(R u93 Z1485 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2273,(R (R Z5651 u60 60) u124 124),Z2273,Z2273⟩,⟨(R Z2996 u124 124),Z6528,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3382,Z6835,(R u1 Z36 1)⟩,⟨Z989,(R Z4548 u96 96),Z7703,Z989⟩,⟨Z1801,(R (R Z5255 u60 60) u124 124),Z1801,Z1801⟩,⟨(R u113 Z2506 113),(R (R Z5780 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3641,Z7005,Z247⟩,⟨Z1190,(R (R Z4700 u60 60) u124 124),Z1190,Z1190⟩,⟨Z1978,Z5388,Z1978,Z1978⟩,⟨Z2664,(R Z5990 u98 98),Z2664,Z2664⟩⟩,⟨⟨Z495,Z3866,(R Z7257 u104 104),Z495⟩,⟨Z1384,(R Z4992 u76 76),Z1384,Z1384⟩,⟨Z2197,Z5552,Z2197,Z2197⟩,⟨Z2822,Z6267,Z2822,Z2822⟩⟩,⟨⟨(R u80 Z712 80),(R Z4210 u96 96),Z7550,(R u80 Z712 80)⟩,⟨(R u29 Z1501 29),(R (R Z5112 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2316 109),Z5673,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3045,Z6574,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3458,(R Z6858 u104 104),(R Z87 u98 98)⟩,⟨Z1023,(R (R Z4580 u60 60) u124 124),(R (R Z7741 u98 98) u104 104),Z1023⟩,⟨Z1827,Z5280,Z1827,Z1827⟩,⟨Z2522,(R (R Z5811 u60 60) u124 124),Z2522,Z2522⟩⟩,⟨⟨Z290,Z3689,(R (R Z7109 u24 24) u88 88),Z290⟩,⟨(R u93 Z1281 93),(R Z4909 u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,(R Z5432 u96 96),Z2041,Z2041⟩,⟨(R u113 Z2719 113),(R (R Z6054 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z522,(R Z4070 u76 76),(R (R Z7337 u24 24) u88 88),Z522⟩,⟨Z1408,(R Z5014 u76 76),Z1408,Z1408⟩,⟨Z2223,(R (R Z5581 u60 60) u124 124),Z2223,Z2223⟩,⟨(R u64 Z2851 64),Z6424,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4302 u60 60) u124 124),(R Z7610 u104 104),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1552 u96 96),(R Z5146 u96 96),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2333 45),Z5703,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3183,Z6639,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,Z6918,(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),Z4619,(R Z7774 u104 104),(R u93 Z1077 93)⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z5310 u60 60) u124 124),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u113 Z2557 113),Z5841,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3732,(R (R Z7176 u24 24) u88 88),(R u72 Z328 72)⟩,⟨Z1328,(R Z4940 u76 76),Z1328,Z1328⟩,⟨(R u109 Z2116 109),Z5474,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2769,(R Z6132 u98 98),Z2769,Z2769⟩⟩,⟨⟨Z564,(R Z4099 u76 76),(R Z7357 u98 98),Z564⟩,⟨(R Z1435 u60 60),(R (R (R Z5044 u60 60) u76 76) u124 124),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2242,(R (R Z5614 u60 60) u124 124),Z2242,Z2242⟩,⟨(R u113 Z2934 113),(R (R Z6466 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z920,(R (R Z4410 u60 60) u124 124),(R (R (R Z7648 u24 24) u88 88) u98 98),Z920⟩,⟨(R u93 Z1594 93),Z5176,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2365 109),(R (R Z5728 u96 96) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3266 64),Z6757,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,(R (R (R Z6821 u24 24) u88 88) u104 104),(R u65 Z23 65)⟩,⟨Z969,Z4507,(R (R Z7680 u24 24) u88 88),Z969⟩,⟨Z1737,Z5231,Z1737,Z1737⟩,⟨Z2435,(R (R (R Z5750 u60 60) u96 96) u124 124),Z2435,Z2435⟩⟩,⟨⟨(R u72 Z180 72),Z3614,(R (R Z6980 u24 24) u88 88),(R u72 Z180 72)⟩,⟨(R Z1145 u88 88),Z4671,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1943,(R Z5367 u96 96),Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z5868,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z455,Z3795,(R (R Z7235 u24 24) u88 88),Z455⟩,⟨Z1357,(R Z4975 u76 76),Z1357,Z1357⟩,⟨Z2165,Z5526,Z2165,Z2165⟩,⟨Z2796,Z6212,Z2796,Z2796⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4167,(R (R Z7509 u24 24) u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5077 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5656 u96 96),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3016,(R (R Z6540 u98 98) u104 104),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3422,(R Z6842 u98 98),(R u1 Z40 1)⟩,⟨Z997,Z4553,(R Z7708 u104 104),Z997⟩,⟨(R Z1814 u103 103),(R Z5261 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2510 113),(R (R Z5786 u60 60) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z267,Z3647,Z7017,Z267⟩,⟨Z1194,(R (R Z4722 u60 60) u124 124),Z1194,Z1194⟩,⟨Z1990,(R (R (R Z5394 u60 60) u103 103) u124 124),Z1990,Z1990⟩,⟨Z2673,(R Z6000 u104 104),Z2673,Z2673⟩⟩,⟨⟨Z505,Z3875,Z7273,Z505⟩,⟨Z1391,(R (R (R Z4999 u60 60) u76 76) u124 124),Z1391,Z1391⟩,⟨Z2209,(R Z5562 u103 103),Z2209,Z2209⟩,⟨Z2835,Z6288,Z2835,Z2835⟩⟩,⟨⟨Z742,Z4227,(R (R (R Z7570 u24 24) u88 88) u104 104),Z742⟩,⟨(R u29 Z1505 29),Z5121,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2320 109),Z5678,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3049 u124 124),Z6586,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3464,Z6864,(R u1 Z91 1)⟩,⟨Z1030,(R Z4590 u103 103),(R (R Z7745 u98 98) u104 104),Z1030⟩,⟨Z1831,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1831,Z1831⟩,⟨(R u49 Z2526 49),(R Z5819 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z314,Z3707,(R (R Z7113 u24 24) u88 88),Z314⟩,⟨(R u93 Z1293 93),(R Z4915 u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2053 u8 8),(R Z5443 u96 96),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2734,(R Z6064 u98 98),Z2734,Z2734⟩⟩,⟨⟨Z550,(R (R Z4078 u76 76) u96 96),(R Z7343 u98 98),Z550⟩,⟨Z1412,(R Z5019 u76 76),Z1412,Z1412⟩,⟨Z2230,Z5589,Z2230,Z2230⟩,⟨Z2867,Z6436,Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4336,(R (R (R Z7635 u24 24) u88 88) u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2337 45),(R Z5712 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3207 u128 128),Z6680,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,(R (R Z6947 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1091,(R Z4636 u103 103),(R Z7799 u104 104),Z1091⟩,⟨(R Z1869 u104 104),Z5322,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2578 49),Z5848,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3738,Z7183,(R u72 Z334 72)⟩,⟨Z1336,(R Z4947 u76 76),Z1336,Z1336⟩,⟨Z2133,(R Z5482 u103 103),Z2133,Z2133⟩,⟨Z2773,(R Z6140 u104 104),Z2773,Z2773⟩⟩,⟨⟨Z573,(R (R (R Z4111 u60 60) u76 76) u124 124),(R Z7370 u104 104),Z573⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z5051 u60 60) u76 76) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨Z2249,Z5623,Z2249,Z2249⟩,⟨Z2965,(R (R Z6474 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z924,Z4418,(R (R Z7654 u24 24) u88 88),Z924⟩,⟨(R u64 Z1619 64),(R (R Z5187 u60 60) u124 124),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u45 Z2384 45),(R Z5734 u96 96),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3273 64),(R (R Z6767 u24 24) u88 88),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R (R Z6825 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z979,(R Z4531 u96 96),(R Z7691 u98 98),Z979⟩,⟨Z1783,Z5242,Z1783,Z1783⟩,⟨(R Z2457 u16 16),Z5754,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3618,Z6985,(R u1 Z195 1)⟩,⟨Z1160,(R (R Z4682 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1949,Z5373,Z1949,Z1949⟩,⟨Z2647,(R (R Z5872 u60 60) u124 124),Z2647,Z2647⟩⟩,⟨⟨Z470,Z3824,Z7241,Z470⟩,⟨Z1362,(R (R Z4980 u76 76) u96 96),Z1362,Z1362⟩,⟨Z2178,(R (R Z5534 u96 96) u103 103),Z2178,Z2178⟩,⟨Z2804,(R (R Z6246 u24 24) u88 88),Z2804,Z2804⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4179 u60 60) u124 124),Z7516,(R Z692 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5085 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2300 45),(R (R (R Z5660 u60 60) u96 96) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3021 u60 60),(R Z6546 u98 98),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,(R Z6848 u104 104),(R u1 Z44 1)⟩,⟨Z1004,(R Z4560 u103 103),Z7716,Z1004⟩,⟨Z1819,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1819,Z1819⟩,⟨(R u113 Z2514 113),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3672,Z7082,(R u72 Z276 72)⟩,⟨(R Z1198 u88 88),(R (R Z4727 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2001,(R (R Z5405 u60 60) u124 124),Z2001,Z2001⟩,⟨(R Z2678 u124 124),Z6016,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),Z3881,Z7311,(R Z509 u76 76)⟩,⟨Z1396,(R (R Z5006 u76 76) u96 96),Z1396,Z1396⟩,⟨Z2213,Z5571,Z2213,Z2213⟩,⟨(R Z2839 u103 103),(R (R Z6402 u24 24) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4243 u60 60) u124 124),(R (R Z7574 u24 24) u88 88),(R Z748 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2324 109),(R (R Z5690 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6602 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3489,(R (R Z6889 u24 24) u88 88),(R u1 Z101 1)⟩,⟨(R Z1037 u88 88),Z4599,(R Z7751 u98 98),(R Z1037 u88 88)⟩,⟨Z1835,Z5297,Z1835,Z1835⟩,⟨(R u49 Z2530 49),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z318,Z3716,Z7121,Z318⟩,⟨Z1309,(R Z4922 u76 76),Z1309,Z1309⟩,⟨Z2083,(R Z5458 u96 96),Z2083,Z2083⟩,⟨Z2750,Z6078,Z2750,Z2750⟩⟩,⟨⟨Z556,(R Z4083 u76 76),Z7348,Z556⟩,⟨Z1416,(R Z5025 u76 76),Z1416,Z1416⟩,⟨Z2234,(R Z5601 u96 96),Z2234,Z2234⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R Z6451 u24 24) u88 88),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4359 u60 60) u124 124),(R (R Z7639 u24 24) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),Z5160,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2357 109),(R Z5719 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3216 64),Z6739,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨Z149,Z3564,Z6956,Z149⟩,⟨(R Z1116 u24 24),(R Z4643 u103 103),(R Z7804 u104 104),(R Z1116 u24 24)⟩,⟨(R u109 Z1905 109),Z5331,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2588 49),(R (R Z5854 u60 60) u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3758,(R Z7205 u98 98),(R u72 Z380 72)⟩,⟨Z1344,(R Z4954 u76 76),Z1344,Z1344⟩,⟨Z2145,Z5493,Z2145,Z2145⟩,⟨Z2777,Z6170,Z2777,Z2777⟩⟩,⟨⟨Z580,(R Z4120 u76 76),(R Z7375 u104 104),Z580⟩,⟨(R u29 Z1469 29),(R Z5056 u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2257,(R (R Z5635 u60 60) u124 124),Z2257,Z2257⟩,⟨Z2982,(R (R Z6482 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z930,(R Z4439 u103 103),(R (R (R Z7661 u24 24) u88 88) u104 104),Z930⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5192,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2394 45),(R Z5738 u96 96),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3280 64),(R Z6771 u104 104),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3321,Z6797,(R u1 Z11 1)⟩,⟨Z936,Z4467,(R (R Z7667 u24 24) u88 88),Z936⟩,⟨Z1723,Z5204,Z1723,Z1723⟩,⟨(R u109 Z2409 109),(R Z5743 u96 96),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z164 u8 8),Z3578,(R (R Z6973 u24 24) u88 88),(R Z164 u8 8)⟩,⟨Z1131,Z4658,Z1131,Z1131⟩,⟨Z1925,Z5345,Z1925,Z1925⟩,⟨(R u113 Z2603 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z406,Z3763,(R (R (R Z7228 u24 24) u88 88) u98 98),Z406⟩,⟨Z1349,(R (R (R Z4963 u60 60) u76 76) u124 124),Z1349,Z1349⟩,⟨Z2156,(R (R Z5503 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2782,(R Z6194 u98 98),Z2782,Z2782⟩⟩,⟨⟨(R Z588 u16 16),(R Z4147 u96 96),(R (R (R Z7502 u24 24) u88 88) u98 98),(R Z588 u16 16)⟩,⟨(R u29 Z1477 29),Z5064,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2268 u60 60),Z5646,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z2993 u124 124),Z6500,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,Z6832,(R u65 Z32 65)⟩,⟨Z985,(R (R (R Z4543 u60 60) u96 96) u124 124),Z7698,Z985⟩,⟨Z1791,(R Z5250 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2492 49),(R Z5767 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3635,(R Z6996 u98 98),(R u65 Z232 65)⟩,⟨Z1174,Z4692,Z1174,Z1174⟩,⟨(R Z1974 u104 104),(R Z5382 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2654 u60 60),Z5980,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z483,Z3854,(R (R Z7249 u98 98) u104 104),Z483⟩,⟨Z1380,(R (R (R Z4988 u60 60) u76 76) u124 124),Z1380,Z1380⟩,⟨(R Z2187 u98 98),(R Z5541 u96 96),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2817,Z6258,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z708 80),Z4195,(R Z7529 u98 98),(R u80 Z708 80)⟩,⟨(R u93 Z1498 93),Z5100,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2313 109),(R (R Z5669 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3042,(R Z6570 u104 104),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3454,Z6854,(R u65 Z66 65)⟩,⟨Z1017,Z4576,(R Z7736 u98 98),Z1017⟩,⟨Z1824,(R (R Z5274 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u113 Z2519 113),(R (R Z5804 u60 60) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3682,Z7103,(R u72 Z287 72)⟩,⟨(R u29 Z1260 29),(R Z4906 u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2035,(R (R Z5416 u60 60) u124 124),Z2035,Z2035⟩,⟨(R u113 Z2708 113),Z6038,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z517,(R Z4055 u76 76),(R (R Z7334 u24 24) u88 88),Z517⟩,⟨Z1404,(R (R Z5011 u76 76) u96 96),Z1404,Z1404⟩,⟨Z2219,Z5577,Z2219,Z2219⟩,⟨(R u64 Z2845 64),Z6416,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z776,Z4254,(R Z7605 u104 104),Z776⟩,⟨(R u93 Z1534 93),(R Z5142 u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2330 45),Z5698,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6616 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R (R Z6905 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),(R (R Z4612 u60 60) u124 124),(R Z7771 u104 104),(R u29 Z1044 29)⟩,⟨Z1853,(R (R Z5307 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2552 113),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3726,(R Z7133 u98 98),(R Z323 u8 8)⟩,⟨Z1322,(R Z4935 u76 76),Z1322,Z1322⟩,⟨(R u45 Z2096 45),(R Z5463 u96 96),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2763,Z6118,Z2763,Z2763⟩⟩,⟨⟨(R Z561 u76 76),(R Z4094 u76 76),(R (R Z7354 u98 98) u104 104),(R Z561 u76 76)⟩,⟨Z1425,(R Z5038 u76 76),Z1425,Z1425⟩,⟨Z2239,(R Z5606 u96 96),Z2239,Z2239⟩,⟨(R u113 Z2927 113),(R (R Z6460 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z906,Z4383,(R (R (R Z7645 u24 24) u88 88) u98 98),Z906⟩,⟨(R u93 Z1591 93),Z5173,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2362 109),(R (R Z5725 u96 96) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3260 u128 128),(R Z6754 u98 98),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,(R (R Z6818 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z962,(R (R Z4502 u60 60) u124 124),(R (R Z7673 u24 24) u88 88),Z962⟩,⟨Z1734,(R (R Z5219 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u109 Z2421 109),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u72 Z173 72),Z3594,(R (R Z6977 u24 24) u88 88),(R u72 Z173 72)⟩,⟨(R Z1142 u88 88),(R (R Z4663 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1936,Z5358,Z1936,Z1936⟩,⟨(R u113 Z2613 113),Z5865,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3774,(R (R Z7232 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1354,(R Z4970 u76 76),Z1354,Z1354⟩,⟨Z2160,(R (R Z5518 u60 60) u124 124),Z2160,Z2160⟩,⟨Z2786,(R Z6202 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4160 u103 103),(R (R Z7506 u24 24) u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),Z5071,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2279,(R Z5653 u96 96),Z2279,Z2279⟩,⟨(R Z2998 u124 124),(R Z6534 u98 98),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3384,(R Z6839 u98 98),(R u1 Z37 1)⟩,⟨Z991,(R Z4550 u96 96),(R Z7705 u104 104),Z991⟩,⟨Z1811,Z5256,Z1811,Z1811⟩,⟨(R u113 Z2507 113),Z5781,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z255,Z3642,(R Z7009 u104 104),Z255⟩,⟨Z1191,(R (R Z4710 u60 60) u124 124),Z1191,Z1191⟩,⟨Z1983,Z5389,Z1983,Z1983⟩,⟨Z2666,(R Z5992 u98 98),Z2666,Z2666⟩⟩,⟨⟨Z502,Z3868,Z7259,Z502⟩,⟨Z1385,(R Z4993 u76 76),Z1385,Z1385⟩,⟨Z2198,Z5555,Z2198,Z2198⟩,⟨Z2828,Z6270,Z2828,Z2828⟩⟩,⟨⟨Z722,Z4215,(R (R Z7567 u24 24) u88 88),Z722⟩,⟨(R u29 Z1502 29),Z5114,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2317 109),Z5674,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3046 u124 124),Z6576,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3460,(R Z6860 u104 104),Z88⟩,⟨Z1024,Z4583,(R (R Z7742 u98 98) u104 104),Z1024⟩,⟨Z1828,Z5281,Z1828,Z1828⟩,⟨(R u49 Z2523 49),Z5813,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z292,Z3690,(R (R (R Z7110 u24 24) u88 88) u104 104),Z292⟩,⟨(R u93 Z1286 93),(R (R Z4910 u76 76) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2042,Z5434,Z2042,Z2042⟩,⟨(R u113 Z2720 113),(R (R Z6056 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z525,(R Z4074 u76 76),(R (R Z7338 u24 24) u88 88),Z525⟩,⟨Z1409,(R Z5015 u76 76),Z1409,Z1409⟩,⟨Z2224,Z5582,Z2224,Z2224⟩,⟨Z2852,Z6426,Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4326 u96 96),Z7612,(R u80 (R u72 Z818 72) 80)⟩,⟨Z1553,(R Z5147 u96 96),Z1553,Z1553⟩,⟨(R u45 Z2334 45),(R (R Z5705 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3202,Z6656,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3512,(R (R Z6920 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),(R Z4623 u103 103),Z7776,(R u93 Z1082 93)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5311 u60 60) u124 124),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2575,(R (R Z5844 u60 60) u124 124),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z329 72),Z3733,Z7177,(R u72 Z329 72)⟩,⟨Z1330,(R Z4942 u76 76),Z1330,Z1330⟩,⟨(R u109 Z2121 109),Z5475,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2770,Z6134,Z2770,Z2770⟩⟩,⟨⟨Z567,(R Z4107 u76 76),(R Z7362 u104 104),Z567⟩,⟨Z1441,(R Z5045 u76 76),Z1441,Z1441⟩,⟨Z2243,Z5618,Z2243,Z2243⟩,⟨(R u113 Z2939 113),(R (R Z6468 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z921,(R (R Z4411 u60 60) u124 124),(R (R (R Z7650 u24 24) u88 88) u98 98),Z921⟩,⟨(R u93 Z1595 93),Z5177,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2381,(R (R (R (R Z5729 u60 60) u96 96) u103 103) u124 124),Z2381,Z2381⟩,⟨(R u64 Z3267 64),Z6758,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R (R Z6822 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z970,(R (R Z4524 u96 96) u103 103),(R Z7688 u98 98),Z970⟩,⟨Z1765,(R (R Z5232 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u64 Z2443 64),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u64 Z2443 64),(R u64 Z2443 64)⟩⟩,⟨⟨Z183,Z3615,(R Z6982 u98 98),Z183⟩,⟨Z1146,Z4672,Z1146,Z1146⟩,⟨Z1945,(R Z5368 u96 96),Z1945,Z1945⟩,⟨(R u113 Z2617 113),(R (R Z5869 u60 60) u124 124),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,Z3799,(R Z7238 u98 98),Z459⟩,⟨Z1358,(R (R (R Z4976 u60 60) u76 76) u124 124),Z1358,Z1358⟩,⟨Z2166,Z5527,Z2166,Z2166⟩,⟨Z2797,Z6218,Z2797,Z2797⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4175,(R (R Z7510 u24 24) u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),Z5078,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5657 u96 96),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3017,(R Z6542 u98 98),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3427,(R Z6843 u98 98),(R u1 Z41 1)⟩,⟨Z998,Z4556,(R Z7709 u104 104),Z998⟩,⟨Z1815,(R Z5262 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2511 113),(R (R Z5787 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3649,Z7042,(R Z269 u8 8)⟩,⟨(R Z1195 u88 88),(R (R Z4723 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1996,(R Z5395 u103 103),Z1996,Z1996⟩,⟨(R Z2675 u124 124),Z6004,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z506 u76 76),Z3878,Z7274,(R Z506 u76 76)⟩,⟨Z1392,(R (R Z5003 u76 76) u96 96),Z1392,Z1392⟩,⟨Z2210,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2210,Z2210⟩,⟨(R Z2836 u103 103),(R (R Z6354 u24 24) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z745 u16 16),Z4239,(R (R Z7571 u24 24) u88 88),(R Z745 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2321 109),(R Z5682 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3050 u124 124),Z6588,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3465,Z6866,(R u1 Z92 1)⟩,⟨Z1031,(R Z4592 u103 103),(R (R Z7746 u98 98) u104 104),Z1031⟩,⟨Z1832,(R Z5291 u103 103),Z1832,Z1832⟩,⟨(R u49 Z2527 49),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z315,Z3708,(R (R Z7114 u24 24) u88 88),Z315⟩,⟨(R u93 Z1299 93),(R (R (R Z4918 u60 60) u76 76) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2054 u8 8),Z5449,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2742,Z6066,Z2742,Z2742⟩⟩,⟨⟨Z551,(R (R Z4079 u76 76) u96 96),Z7344,Z551⟩,⟨Z1413,(R (R Z5021 u76 76) u103 103),Z1413,Z1413⟩,⟨Z2231,Z5593,Z2231,Z2231⟩,⟨(R (R Z2887 u104 104) u128 128),Z6440,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4343,(R (R Z7636 u24 24) u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),Z5155,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2338 45),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3208 u128 128),Z6694,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,Z6948,(R u65 Z130 65)⟩,⟨Z1095,(R (R (R Z4638 u60 60) u103 103) u124 124),(R Z7800 u104 104),Z1095⟩,⟨(R (R Z1870 u98 98) u104 104),Z5323,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u49 Z2579 49),Z5849,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z340,Z3739,Z7202,Z340⟩,⟨Z1341,(R (R (R Z4949 u60 60) u76 76) u124 124),Z1341,Z1341⟩,⟨Z2136,(R (R (R Z5485 u60 60) u103 103) u124 124),Z2136,Z2136⟩,⟨Z2774,Z6152,Z2774,Z2774⟩⟩,⟨⟨Z574,(R (R (R Z4112 u60 60) u76 76) u124 124),(R Z7371 u104 104),Z574⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5052 u76 76),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2251,(R Z5626 u103 103),Z2251,Z2251⟩,⟨(R Z2968 u60 60),(R (R Z6476 u24 24) u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z926,Z4419,(R (R Z7655 u24 24) u88 88),Z926⟩,⟨(R (R Z1627 u16 16) u24 24),Z5188,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2385 45),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3274 64),Z6768,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3352,(R (R Z6826 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z980,(R Z4534 u96 96),(R Z7692 u98 98),Z980⟩,⟨Z1786,(R (R Z5244 u60 60) u124 124),Z1786,Z1786⟩,⟨(R u80 Z2468 80),Z5757,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u1 Z206 1),Z3619,Z6986,(R u1 Z206 1)⟩,⟨Z1167,(R (R Z4683 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1960,(R Z5374 u103 103),Z1960,Z1960⟩,⟨(R Z2649 u60 60),Z5886,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z471,Z3830,Z7243,Z471⟩,⟨Z1368,(R Z4982 u76 76),Z1368,Z1368⟩,⟨(R Z2183 u98 98),(R Z5535 u96 96),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2805,(R (R Z6248 u24 24) u88 88),Z2805,Z2805⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4180 u60 60) u124 124),(R Z7522 u98 98),(R Z693 u16 16)⟩,⟨(R u93 Z1494 93),Z5087,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2302 45),(R Z5661 u96 96),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3023 u60 60),(R Z6548 u98 98),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3436,Z6849,(R u1 Z45 1)⟩,⟨Z1005,Z4563,Z7719,Z1005⟩,⟨Z1820,(R Z5266 u96 96),Z1820,Z1820⟩,⟨(R u113 Z2515 113),(R Z5794 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3674,(R (R Z7083 u24 24) u88 88),(R u72 Z277 72)⟩,⟨(R Z1199 u88 88),(R (R Z4728 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2003,(R (R Z5409 u60 60) u124 124),Z2003,Z2003⟩,⟨(R Z2679 u124 124),Z6020,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z511 u76 76),Z3884,(R (R Z7320 u24 24) u88 88),(R Z511 u76 76)⟩,⟨Z1400,(R (R Z5007 u76 76) u96 96),Z1400,Z1400⟩,⟨Z2214,Z5572,Z2214,Z2214⟩,⟨Z2840,(R (R Z6404 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z750,(R (R Z4244 u60 60) u124 124),(R (R Z7575 u24 24) u88 88),Z750⟩,⟨(R u29 Z1510 29),(R Z5138 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2325 109),Z5693,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6606 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3493,Z6892,(R u1 Z102 1)⟩,⟨(R Z1038 u88 88),Z4600,(R Z7754 u98 98),(R Z1038 u88 88)⟩,⟨Z1836,Z5299,Z1836,Z1836⟩,⟨(R u49 Z2531 49),(R Z5827 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z319,Z3718,Z7122,Z319⟩,⟨Z1310,(R Z4923 u76 76),Z1310,Z1310⟩,⟨(R u45 Z2084 45),(R Z5459 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2751,Z6080,Z2751,Z2751⟩⟩,⟨⟨Z557,(R Z4087 u76 76),Z7349,Z557⟩,⟨Z1418,(R (R (R Z5026 u60 60) u76 76) u124 124),Z1418,Z1418⟩,⟨Z2235,(R Z5602 u96 96),Z2235,Z2235⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R Z6452 u24 24) u88 88),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4360 u60 60) u124 124),(R (R Z7640 u24 24) u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5162 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2358 109),(R Z5721 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3237,(R Z6740 u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z155,Z3566,Z6957,Z155⟩,⟨(R Z1117 u24 24),(R Z4644 u103 103),(R Z7806 u104 104),(R Z1117 u24 24)⟩,⟨(R u109 Z1906 109),Z5335,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2589 49),(R (R Z5857 u60 60) u124 124),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3759,Z7213,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1345,(R (R Z4955 u76 76) u96 96),Z1345,Z1345⟩,⟨Z2146,(R (R Z5496 u60 60) u124 124),Z2146,Z2146⟩,⟨Z2778,Z6184,Z2778,Z2778⟩⟩,⟨⟨Z581,Z4123,(R (R Z7489 u24 24) u88 88),Z581⟩,⟨(R u29 Z1470 29),Z5057,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2260,Z5636,Z2260,Z2260⟩,⟨Z2989,(R (R Z6484 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z931,Z4442,(R (R (R Z7662 u24 24) u88 88) u104 104),Z931⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5194,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2395 45),(R Z5739 u96 96),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3284 64),Z6772,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37731 ok37731)
